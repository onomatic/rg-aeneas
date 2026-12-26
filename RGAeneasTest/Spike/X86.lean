import Aeneas

/-!
# Spike: a fragment of x86-64

The bottom of the chain binary ≤ MIR ≤ heap model ≤ Aeneas, for one function: the instructions
`rustc -C opt-level=2` emits for `safe1::incr`, and no more. Memory is bytes; a register holds 64
bits, a 32-bit write clearing the upper half; of the flags only `ZF` is kept, as only `je` reads
one. Code is a list of instructions at offsets, transcribed from `objdump -dr`: the disassembler
is trusted here, a decoder would not be.

A function runs from its entry until `ret`, which returns; a call through a relocation to a
symbol known to panic panics, with that panic's kind (`panicOf`); anything else (an instruction
not at an offset, a call to an unknown symbol) is `fail .undef`. On the binary's side that is the
cautious reading: what the model does not know, nothing above it may rely on, since a refinement
asks a step that does not fail of the concrete side wherever the abstract one does not.
-/

open Aeneas Aeneas.Std Result

namespace RGAeneasTest.Spike.X86

/-- An address. -/
abbrev Addr := BitVec 64

/-- The registers used. -/
inductive Reg where
  | rax | rcx | rdi | rsi | rsp
deriving DecidableEq

/-- Memory: a byte at each address. -/
abbrev Bytes := Addr → BitVec 8

/-- A machine state: registers, the zero flag, memory, and the instruction pointer, as an offset
into the function's code. -/
structure MState where
  reg : Reg → BitVec 64
  zf : Bool
  mem : Bytes
  rip : Addr

/-- Four bytes from `a`, little-endian. -/
def read32 (m : Bytes) (a : Addr) : BitVec 32 := m (a + 3) ++ m (a + 2) ++ m (a + 1) ++ m a

/-- Writing four bytes from `a`, little-endian. -/
def write32 (m : Bytes) (a : Addr) (v : BitVec 32) : Bytes := fun x =>
  if (x - a).toNat < 4 then v.extractLsb' (8 * (x - a).toNat) 8 else m x

/-- Reading what was written. -/
theorem read32_write32_same (m : Bytes) (a : Addr) (v : BitVec 32) :
    read32 (write32 m a v) a = v := by
  simp only [read32, write32, add_sub_cancel_left, BitVec.sub_self, BitVec.ofNat_eq_ofNat,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Nat.reduceLT, ↓reduceIte,
    Nat.zero_mod, mul_zero]
  bv_decide

/-- The four bytes from `b` lie outside the four from `a`. -/
def Apart (a b : Addr) : Prop :=
  4 ≤ (b - a).toNat ∧ 4 ≤ (b + 1 - a).toNat ∧ 4 ≤ (b + 2 - a).toNat ∧ 4 ≤ (b + 3 - a).toNat

/-- Writing four bytes leaves four apart from them. -/
theorem read32_write32_apart {m : Bytes} {a b : Addr} (h : Apart a b) (v : BitVec 32) :
    read32 (write32 m a v) b = read32 m b := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  simp only [read32, write32, Nat.not_lt.mpr h0, Nat.not_lt.mpr h1, Nat.not_lt.mpr h2,
    Nat.not_lt.mpr h3, ite_false]

/-- Writing eight bytes from `a`, little-endian. -/
def write64 (m : Bytes) (a : Addr) (v : BitVec 64) : Bytes := fun x =>
  if (x - a).toNat < 8 then v.extractLsb' (8 * (x - a).toNat) 8 else m x

/-- The addresses symbols are relocated to, unknown here. -/
opaque symAddr : String → Addr

/-- The instructions used, with relocations resolved to symbols. -/
inductive Instr where
  /-- `mov r32, dword ptr [src]` -/
  | load32 (dst src : Reg)
  /-- `mov dword ptr [dst], r32` -/
  | store32 (dst src : Reg)
  /-- `cmp r32, imm32` -/
  | cmpImm32 (r : Reg) (imm : BitVec 32)
  /-- `je target` -/
  | je (target : Addr)
  /-- `inc r32` -/
  | inc32 (r : Reg)
  /-- `ret` -/
  | ret
  /-- `push r64` -/
  | push (r : Reg)
  /-- `lea r64, [rip + sym]` -/
  | leaSym (r : Reg) (sym : String)
  /-- `call qword ptr [rip + sym@GOTPCREL]` -/
  | callSym (sym : String)

/-- A function's code: instructions at offsets, with their lengths. -/
abbrev Code := List (Addr × Addr × Instr)

/-- The instruction at an offset, and its length. -/
def fetch (code : Code) (pc : Addr) : Option (Addr × Instr) :=
  (code.find? (·.1 == pc)).map (·.2)

/-- The symbols known to panic, and how. -/
def panicOf : String → Option Error
  | "_ZN4core9panicking11panic_const24panic_const_add_overflow17h64bf461031f028e0E" =>
      some .integerOverflow
  | _ => none

/-- Whether an instruction continues, or the function returns. -/
inductive Next where
  | cont (s : MState)
  | exit (s : MState)

/-- The low 32 bits of a register. -/
def MState.r32 (s : MState) (r : Reg) : BitVec 32 := (s.reg r).setWidth 32

/-- Setting a register. -/
def MState.set (s : MState) (r : Reg) (v : BitVec 64) : MState :=
  { s with reg := Function.update s.reg r v }

/-- One instruction, of length `len`. -/
def exec (i : Instr) (len : Addr) (s : MState) : Result Next :=
  let s₁ := { s with rip := s.rip + len }
  match i with
  | .load32 d a => ok (.cont (s₁.set d ((read32 s.mem (s.reg a)).setWidth 64)))
  | .store32 d a => ok (.cont { s₁ with mem := write32 s.mem (s.reg d) (s.r32 a) })
  | .cmpImm32 r imm => ok (.cont { s₁ with zf := decide (s.r32 r = imm) })
  | .je t => ok (.cont (if s.zf then { s with rip := t } else s₁))
  | .inc32 r => ok (.cont (s₁.set r ((s.r32 r + 1).setWidth 64)))
  | .ret => ok (.exit s₁)
  | .push r =>
    let sp := s.reg .rsp - 8
    ok (.cont { s₁.set .rsp sp with mem := write64 s.mem sp (s.reg r) })
  | .leaSym r sym => ok (.cont (s₁.set r (symAddr sym)))
  | .callSym sym => match panicOf sym with
    | some e => fail e
    | none => fail .undef

/-- Run from the current instruction until the function returns, for at most `n` instructions;
past them, running forever. -/
def run (code : Code) : ℕ → MState → Result MState
  | 0, _ => div
  | n + 1, s => match fetch code s.rip with
    | none => fail .undef
    | some (len, i) => do
      let nx ← exec i len s
      match nx with
      | .cont s' => run code n s'
      | .exit s' => ok s'

end RGAeneasTest.Spike.X86
