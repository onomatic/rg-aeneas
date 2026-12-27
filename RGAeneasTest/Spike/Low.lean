import Aeneas

/-!
# Spike: a machine-neutral level

Where the backends meet, below MIR: what is left of a machine once a backend's own ways are lifted
away (flags, an operand stack, a decoder), shaped as seL4's GraphLang is. A function has parameter
and result variables and a graph of nodes at addresses: a simultaneous assignment of variables, a
load, a store, a two-way branch, or a call with argument and result variables. Each node continues
to another node, to the function's return (`ret`), or to undefined behaviour (`err`). Variables
hold words; memory is bytes, at the addresses that are mapped, and is shared rather than passed:
a call does not take it as an argument.

Each backend proves its code refines a graph here (`Spike/X86.lean`, `Spike/Wasm.lean`), and MIR
is lowered to one (`Spike/Lower.lean`): the two meet in this language.

Addresses are 64 bits. A backend with narrower ones zero-extends them, so the bytes from an
address never wrap past the top: as in wasm, where an access past the end of memory traps. An
access to a byte that is not mapped is `fail .undef`, abort, as is `err`; so is a call to a symbol
neither in the program nor known to panic. A call to one that is panics with its kind
(`panicOf`).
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

/-- A word: what a variable holds. -/
abbrev Word := BitVec 64

/-- An expression over the variables. -/
inductive Expr where
  | var (i : ℕ)
  | const (v : Word)
  /-- Addition of the low 32 bits, zero-extended. -/
  | add32 (a b : Expr)
  /-- Whether that addition overflows: `1` or `0`. -/
  | carry32 (a b : Expr)
  /-- Whether the low 32 bits are equal: `1` or `0`. -/
  | eq32 (a b : Expr)

/-- An expression's value. -/
def Expr.eval (l : ℕ → Word) : Expr → Word
  | .var i => l i
  | .const v => v
  | .add32 a b => ((a.eval l).setWidth 32 + (b.eval l).setWidth 32).setWidth 64
  | .carry32 a b =>
    if 2 ^ 32 ≤ ((a.eval l).setWidth 32).toNat + ((b.eval l).setWidth 32).toNat then 1 else 0
  | .eq32 a b => if (a.eval l).setWidth 32 = (b.eval l).setWidth 32 then 1 else 0

/-- Where a node continues. -/
inductive Target where
  | node (n : ℕ)
  | ret
  | err

/-- A node. -/
inductive Node where
  /-- Set the variables, all at once, to the expressions' values. -/
  | basic (asg : List (ℕ × Expr)) (next : Target)
  /-- Load four bytes, zero-extended, into a variable. -/
  | load32 (d : ℕ) (a : Expr) (next : Target)
  /-- Store the low four bytes of a value. -/
  | store32 (a v : Expr) (next : Target)
  /-- Continue to `t` where `c` is not zero, to `f` where it is. -/
  | cond (c : Expr) (t f : Target)
  /-- Call `fn` with the arguments' values, setting `rets` to its results. -/
  | call (fn : String) (args : List Expr) (rets : List ℕ) (next : Target)

/-- A function: its parameter and result variables, and its nodes. -/
structure Fn where
  params : List ℕ
  rets : List ℕ
  nodes : ℕ → Option Node
  entry : ℕ

/-- A function's nodes, from a list. -/
def nodesOf (l : List Node) : ℕ → Option Node := fun n => l[n]?

/-- A program: its functions, by name. -/
abbrev Prog := String → Option Fn

/-- A state: the function's variables, and memory. -/
structure State where
  vars : ℕ → Word
  mem : PMem

/-- Setting variables to values, the first of a variable's settings winning. -/
def setVars (l : ℕ → Word) : List (ℕ × Word) → ℕ → Word
  | [] => l
  | (i, w) :: rest => Function.update (setVars l rest) i w

/-- One node that is not a call. -/
def step (nd : Node) (s : State) : Result (Target × State) :=
  match nd with
  | .basic asg t =>
    ok (t, { s with vars := setVars s.vars (asg.map fun x => (x.1, x.2.eval s.vars)) })
  | .load32 d a t => match read32 s.mem (a.eval s.vars) with
    | some v => ok (t, { s with vars := Function.update s.vars d (v.setWidth 64) })
    | none => fail .undef
  | .store32 a v t => match write32 s.mem (a.eval s.vars) ((v.eval s.vars).setWidth 32) with
    | some m => ok (t, { s with mem := m })
    | none => fail .undef
  | .cond c t f => ok (if c.eval s.vars ≠ 0 then t else f, s)
  | .call .. => fail .undef

/-- Run a function from a target until it returns, for at most `n` nodes in a row; past them,
running forever. -/
def run (P : Prog) : ℕ → Fn → Target → State → Result State
  | _, _, .ret, s => ok s
  | _, _, .err, _ => fail .undef
  | 0, _, .node _, _ => div
  | n + 1, f, .node i, s => match f.nodes i with
    | none => fail .undef
    | some (.call g args rets t) => match P g with
      | some fg => do
        let s' ← run P n fg (.node fg.entry)
          ⟨setVars (fun _ => 0) (fg.params.zip (args.map (·.eval s.vars))), s.mem⟩
        run P n f t ⟨setVars s.vars (rets.zip (fg.rets.map s'.vars)), s'.mem⟩
      | none => match panicOf g with
        | some e => fail e
        | none => fail .undef
    | some nd => do
      let r ← step nd s
      run P n f r.1 r.2

end RGAeneasTest.Spike.Low
