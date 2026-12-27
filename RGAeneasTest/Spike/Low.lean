import Aeneas

/-!
# Spike: a machine-neutral level

Where the backends meet, below MIR: what is left of a machine once a backend's own ways are lifted
away (flags, an operand stack, a decoder). Locals hold words; memory is bytes, at the addresses
that are mapped; a function is blocks, each ending in a return, a branch, or a call that does not
return. Each backend proves its code refines a program here (`Spike/X86.lean`,
`Spike/Wasm.lean`); the link from here up is proved once.

Addresses are 64 bits. A backend with narrower ones zero-extends them, so the bytes from an
address never wrap past the top: as in wasm, where an access past the end of memory traps. An
access to a byte that is not mapped is `fail .undef`, abort; so is a call to a symbol not known
to panic. A call to one that is panics with its kind (`panicOf`).
-/

open Aeneas Aeneas.Std Result

namespace RGAeneasTest.Spike.Low

/-- An address. -/
abbrev Addr := BitVec 64

/-- Memory: the bytes at the addresses that are mapped. -/
abbrev PMem := Addr → Option (BitVec 8)

/-- Four bytes from `a`, little-endian, if all are mapped. -/
def read32 (m : PMem) (a : Addr) : Option (BitVec 32) :=
  match m a, m (a + 1), m (a + 2), m (a + 3) with
  | some b₀, some b₁, some b₂, some b₃ => some (b₃ ++ b₂ ++ b₁ ++ b₀)
  | _, _, _, _ => none

/-- Writing four bytes from `a`, little-endian, if all are mapped. -/
def write32 (m : PMem) (a : Addr) (v : BitVec 32) : Option PMem :=
  match read32 m a with
  | some _ => some fun x =>
    if (x - a).toNat < 4 then some (v.extractLsb' (8 * (x - a).toNat) 8) else m x
  | none => none

/-- Reading what was written. -/
theorem read32_write32_same {m m' : PMem} {a : Addr} {v : BitVec 32}
    (h : write32 m a v = some m') : read32 m' a = some v := by
  simp only [write32] at h
  split at h
  · obtain rfl := Option.some.inj h
    simp only [read32, add_sub_cancel_left, BitVec.sub_self, BitVec.ofNat_eq_ofNat,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Nat.reduceLT, ↓reduceIte,
      Nat.zero_mod, mul_zero, Option.some.injEq]
    bv_decide
  · cases h

/-- The four bytes from `b` lie outside the four from `a`. -/
def Apart (a b : Addr) : Prop :=
  4 ≤ (b - a).toNat ∧ 4 ≤ (b + 1 - a).toNat ∧ 4 ≤ (b + 2 - a).toNat ∧ 4 ≤ (b + 3 - a).toNat

/-- Writing four bytes leaves four apart from them. -/
theorem read32_write32_apart {m m' : PMem} {a b : Addr} (hab : Apart a b) {v : BitVec 32}
    (h : write32 m a v = some m') : read32 m' b = read32 m b := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := hab
  simp only [write32] at h
  split at h
  · obtain rfl := Option.some.inj h
    simp only [read32, Nat.not_lt.mpr h₀, Nat.not_lt.mpr h₁, Nat.not_lt.mpr h₂,
      Nat.not_lt.mpr h₃, ite_false]
  · cases h

/-- The symbols known to panic, and how: by their path, the hash of the build dropped. -/
def panicOf : String → Option Error
  | "core::panicking::panic_const::panic_const_add_overflow" => some .integerOverflow
  | _ => none

/-- A word: what a local holds. -/
abbrev Word := BitVec 64

/-- An expression over the locals. -/
inductive Expr where
  | loc (i : ℕ)
  | const (v : Word)
  /-- Addition of the low 32 bits, zero-extended. -/
  | add32 (a b : Expr)

/-- An expression's value. -/
def Expr.eval (l : ℕ → Word) : Expr → Word
  | .loc i => l i
  | .const v => v
  | .add32 a b => ((a.eval l).setWidth 32 + (b.eval l).setWidth 32).setWidth 64

/-- A condition: equality of the low 32 bits. -/
inductive Cond where
  | eq32 (a b : Expr)

/-- A condition's value. -/
def Cond.eval (l : ℕ → Word) : Cond → Bool
  | .eq32 a b => (a.eval l).setWidth 32 == (b.eval l).setWidth 32

/-- A statement. -/
inductive Stmt where
  | set (d : ℕ) (e : Expr)
  /-- Load four bytes, zero-extended, into a local. -/
  | load32 (d : ℕ) (a : Expr)
  /-- Store the low four bytes of a value. -/
  | store32 (a v : Expr)

/-- A terminator. -/
inductive Term where
  | ret
  | br (c : Cond) (t f : ℕ)
  /-- A call that does not return. -/
  | call (sym : String)

/-- A basic block. -/
structure Block where
  stmts : List Stmt
  term : Term

/-- A function body: its blocks, the first the entry. -/
abbrev Body := List Block

/-- A state: the function's locals, and memory. -/
structure State where
  locals : ℕ → Word
  mem : PMem

/-- One statement. -/
def stmt (s : State) : Stmt → Result State
  | .set d e => ok { s with locals := Function.update s.locals d (e.eval s.locals) }
  | .load32 d a => match read32 s.mem (a.eval s.locals) with
    | some v => ok { s with locals := Function.update s.locals d (v.setWidth 64) }
    | none => fail .undef
  | .store32 a v => match write32 s.mem (a.eval s.locals) ((v.eval s.locals).setWidth 32) with
    | some m => ok { s with mem := m }
    | none => fail .undef

/-- A block's statements. -/
def stmts (s : State) : List Stmt → Result State
  | [] => ok s
  | st :: sts => do
    let s ← stmt s st
    stmts s sts

/-- Run from block `b` until it returns, for at most `n` blocks; past them, running forever. -/
def run (body : Body) : ℕ → ℕ → State → Result State
  | 0, _, _ => div
  | n + 1, b, s => match body[b]? with
    | none => fail .undef
    | some blk => do
      let s ← stmts s blk.stmts
      match blk.term with
      | .ret => ok s
      | .br c t f => run body n (if c.eval s.locals then t else f) s
      | .call sym => match panicOf sym with
        | some e => fail e
        | none => fail .undef

end RGAeneasTest.Spike.Low
