import RGAeneasTest.Spike.Low

/-!
# Spike: a fragment of wasm

A second backend at the bottom of the chain: the instructions `rustc -C opt-level=2` emits for
`safe1::incr` on `wasm32-unknown-unknown`, and no more. Values are `i32`s, on an operand stack and
in locals; memory is the neutral level's (`Low.PMem`), its bytes those below the memory's size, at
addresses that are `i32`s zero-extended (`addr`), so that four bytes from the end are not mapped
and an access there traps, as wasm's does. Loads and stores are at offset `0`. Control is
structured: a `block` is left by a branch to it, outward by its depth, or by `return`.

A trap (`unreachable`, an access past the end of memory) is `fail .undef`, abort, as is anything
not modelled. A call to an imported function known to panic panics with that panic's kind, its
name being the symbol's path, the hash of the build dropped (`Low.panicOf`).
-/

open Aeneas Aeneas.Std Result

namespace RGAeneasTest.Spike.Wasm

open Low (Addr PMem read32 write32 panicOf)

/-- The instructions used. -/
inductive Instr where
  | localGet (i : ℕ)
  | localTee (i : ℕ)
  | i32Const (c : BitVec 32)
  | i32Eq
  | i32Add
  | i32Load
  | i32Store
  | brIf (l : ℕ)
  | ret
  | block (body : List Instr)
  | call (f : ℕ)
  | unreachable

/-- A state: the operand stack, the function's locals, and memory. -/
structure State where
  stack : List (BitVec 32)
  locals : ℕ → BitVec 32
  mem : PMem

/-- How a sequence of instructions ends: falling through, branching out `l` blocks further, or
returning. -/
inductive Out where
  | next (s : State)
  | br (l : ℕ) (s : State)
  | ret (s : State)

/-- An `i32` as an address. -/
def addr (v : BitVec 32) : Addr := v.setWidth 64

/-- One instruction that is not control, the imported functions named by `imports`. -/
def step (imports : ℕ → Option String) (i : Instr) (s : State) : Result State :=
  match i, s.stack with
  | .localGet i, st => ok { s with stack := s.locals i :: st }
  | .localTee i, v :: _ => ok { s with locals := Function.update s.locals i v }
  | .i32Const c, st => ok { s with stack := c :: st }
  | .i32Eq, b :: a :: st => ok { s with stack := (if a = b then 1 else 0) :: st }
  | .i32Add, b :: a :: st => ok { s with stack := (a + b) :: st }
  | .i32Load, a :: st => match read32 s.mem (addr a) with
    | some v => ok { s with stack := v :: st }
    | none => fail .undef
  | .i32Store, v :: a :: st => match write32 s.mem (addr a) v with
    | some m => ok { s with stack := st, mem := m }
    | none => fail .undef
  | .call f, _ => match imports f with
    | some sym => match panicOf sym with
      | some e => fail e
      | none => fail .undef
    | none => fail .undef
  | _, _ => fail .undef

/-- Run a sequence of instructions, for at most `n` in a row; past them, running forever. -/
def exec (imports : ℕ → Option String) : ℕ → List Instr → State → Result Out
  | 0, _, _ => div
  | _ + 1, [], s => ok (.next s)
  | n + 1, .block body :: is, s => do
    let o ← exec imports n body s
    match o with
    | .next s' => exec imports n is s'
    | .br 0 s' => exec imports n is s'
    | .br (l + 1) s' => ok (.br l s')
    | .ret s' => ok (.ret s')
  | n + 1, .brIf l :: is, s => match s.stack with
    | c :: st => if c = 0 then exec imports n is { s with stack := st }
      else ok (.br l { s with stack := st })
    | [] => fail .undef
  | _ + 1, .ret :: _, s => ok (.ret s)
  | n + 1, i :: is, s => do
    let s' ← step imports i s
    exec imports n is s'

/-- Run a function's body, itself a block, until it returns. -/
def callFn (imports : ℕ → Option String) (body : List Instr) (n : ℕ) (s : State) :
    Result State := do
  let o ← exec imports n body s
  match o with
  | .next s' => ok s'
  | .br 0 s' => ok s'
  | .ret s' => ok s'
  | .br (_ + 1) _ => fail .undef

end RGAeneasTest.Spike.Wasm
