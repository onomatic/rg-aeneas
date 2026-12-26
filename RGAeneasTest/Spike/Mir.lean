import RGAeneasHeap.Mem

/-!
# Spike: a MIR-like model

The middle of the chain binary ≤ MIR ≤ heap model ≤ Aeneas: a deep embedding of MIR as Charon
prints it before its own passes (`--print-original-ullbc`), with its meaning ours, not Rust's.
Memory is the heap model's (`RGAeneas.Heap.Mem`); locals are kept apart, as MIR's are, and may
hold pairs, which a checked addition returns.

What the model does not define is `fail .undef`, undefined behaviour, read as abort: a local or
cell read before it is written, a dereference of what is not a pointer, a write to a cell that
is not live. It defines more than Rust does where that costs nothing: a local may be written
whatever its storage, and a move leaves its source as it was. A failed `assert` panics with its
own kind, as Rust's does; that is not undefined behaviour.

Only what `safe1::incr` needs: places that are a local, the cell a local points to, or a field
of a local; copies, moves and constants; checked addition of `u32`s; `assert` and `return`.
-/

open Aeneas Aeneas.Std Result RGAeneas.Heap

namespace RGAeneasTest.Spike.Mir

/-- A local's value: a value of the heap model, or a pair. -/
inductive MVal where
  | val (v : Val)
  | pair (a b : MVal)

/-- A place: local `i`, the cell local `i` points to, or field `k` of local `i`. -/
inductive Place where
  | loc (i : ℕ)
  | deref (i : ℕ)
  | field (i k : ℕ)

/-- An operand. -/
inductive Operand where
  | copy (p : Place)
  | move (p : Place)
  | constU32 (n : U32)
  | constUnit

/-- An rvalue. -/
inductive Rvalue where
  | use (o : Operand)
  | checkedAdd (a b : Operand)

/-- A statement. -/
inductive Stmt where
  | storageLive (i : ℕ)
  | storageDead (i : ℕ)
  | assign (p : Place) (r : Rvalue)

/-- A terminator: `assert(o == false)`, panicking with `e` otherwise; `return`. -/
inductive Term where
  | assertFalse (o : Operand) (e : Error) (target : ℕ)
  | ret

/-- A basic block. -/
structure Block where
  stmts : List Stmt
  term : Term

/-- A function body: its blocks, the first the entry. -/
abbrev Body := List Block

/-- A state: memory, and the function's locals. -/
structure MState where
  mem : Mem
  locals : ℕ → Option MVal

/-- Reading a place. -/
def read (s : MState) : Place → Result MVal
  | .loc i => match s.locals i with
    | some v => ok v
    | none => fail .undef
  | .deref i => match s.locals i with
    | some (.val (.ptr p)) => match s.mem p with
      | some v => ok (.val v)
      | none => fail .undef
    | _ => fail .undef
  | .field i k => match s.locals i, k with
    | some (.pair a _), 0 => ok a
    | some (.pair _ b), 1 => ok b
    | _, _ => fail .undef

/-- Writing a place. -/
def write (s : MState) (p : Place) (v : MVal) : Result MState :=
  match p, v with
  | .loc i, v => ok { s with locals := Function.update s.locals i (some v) }
  | .deref i, .val w => match s.locals i with
    | some (.val (.ptr q)) => match s.mem q with
      | some _ => ok { s with mem := Function.update s.mem q (some w) }
      | none => fail .undef
    | _ => fail .undef
  | _, _ => fail .undef

/-- An operand's value. -/
def operand (s : MState) : Operand → Result MVal
  | .copy p | .move p => read s p
  | .constU32 n => ok (.val (.u32 n))
  | .constUnit => ok (.val .unit)

/-- Checked addition of `u32`s: the sum, wrapping, and whether it overflowed. -/
def checkedAdd : MVal → MVal → Result MVal
  | .val (.u32 a), .val (.u32 b) =>
    ok (.pair (.val (.u32 ⟨a.bv + b.bv⟩)) (.val (.bool (decide (2 ^ 32 ≤ a.val + b.val)))))
  | _, _ => fail .undef

/-- An rvalue's value. -/
def rvalue (s : MState) : Rvalue → Result MVal
  | .use o => operand s o
  | .checkedAdd a b => do
    let x ← operand s a
    let y ← operand s b
    checkedAdd x y

/-- One statement. -/
def stmt (s : MState) : Stmt → Result MState
  | .storageLive _ => ok s
  | .storageDead i => ok { s with locals := Function.update s.locals i none }
  | .assign p r => do
    let v ← rvalue s r
    write s p v

/-- A block's statements. -/
def stmts (s : MState) : List Stmt → Result MState
  | [] => ok s
  | st :: sts => do
    let s ← stmt s st
    stmts s sts

/-- Run from block `b` until `return`, for at most `n` blocks; past them, running forever. -/
def run (body : Body) : ℕ → ℕ → MState → Result MState
  | 0, _, _ => div
  | n + 1, b, s => match body[b]? with
    | none => fail .undef
    | some blk => do
      let s ← stmts s blk.stmts
      match blk.term with
      | .ret => ok s
      | .assertFalse o e t => do
        let c ← operand s o
        match c with
        | MVal.val (.bool false) => run body n t s
        | MVal.val (.bool true) => fail e
        | _ => fail .undef

end RGAeneasTest.Spike.Mir
