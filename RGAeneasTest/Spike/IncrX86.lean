import RGAeneasTest.Spike.X86
import RGAeneasTest.Spike.Incr

/-!
# Spike: `safe1::incr` on x86-64

The x86-64 build (`incrCode`), from `objdump -dr -M intel`:
```
0:  mov eax, dword ptr [rdi]
2:  cmp eax, 0xffffffff
5:  je  c
7:  inc eax
9:  mov dword ptr [rdi], eax
b:  ret
c:  push rax
d:  lea rdi, [rip + .Lanon…]            ; the panic's location
14: call qword ptr [rip + panic_const_add_overflow@GOTPCREL]
```
lifted to the neutral level's `incrLow`: the two commute with seeing memory as the neutral level
does (`callBin_low`), outcomes included, and the rest of the chain is `Incr.low_chain`.
-/

open Aeneas Aeneas.Std Result
open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Presheaf RGAeneas RGAeneas.Heap
open RGAeneasTest.Heap.Safe1 (incrA)
open RGAeneasTest.Spike.Incr

namespace RGAeneasTest.Spike.IncrX86

open X86

/-- The binary's code. -/
def incrCode : Code :=
  [(0x0, 2, .load32 .rax .rdi),
   (0x2, 3, .cmpImm32 .rax 0xffffffff#32),
   (0x5, 2, .je 0xc),
   (0x7, 2, .inc32 .rax),
   (0x9, 2, .store32 .rdi .rax),
   (0xb, 1, .ret),
   (0xc, 1, .push .rax),
   (0xd, 7, .leaSym .rdi ".data.rel.ro..Lanon.249c29ba9567fa201376343a6c916bb4.1"),
   (0x14, 6, .callSym "core::panicking::panic_const::panic_const_add_overflow")]

/-- A call of the binary on the address `a`: in `rdi`, from the entry. -/
def callBin (a : Low.Addr) (s : MState) : Result (Unit × MState) := do
  let s' ← run incrCode 16 { s.set .rdi a with rip := 0 }
  ok ((), s')

/-- **The binary lifts to the neutral level**: the same outcome, memory seen as mapped
throughout. -/
theorem callBin_low (a : Low.Addr) (s : MState) :
    (do let r ← callBin a s; ok ((), r.2.pmem)) = callLow a s.pmem := by
  rcases callLow_cases a s.pmem with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨v, h, hv, m', hw, h'⟩ <;>
    rw [h'] <;> rw [read32_pmem] at h
  · cases h
  · obtain h := Option.some.inj h
    simp [callBin, run, fetch, incrCode, exec, MState.set, MState.r32, Low.panicOf, h]
  · obtain rfl := Option.some.inj h
    rw [write32_pmem, Option.some_inj] at hw
    subst hw
    simp [callBin, run, fetch, incrCode, exec, MState.set, MState.r32, hv]
    rfl

variable {K : Type → Type} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K]

/-- **The binary refines the neutral level's program**, coupled by seeing memory as it does. -/
theorem bin_refines (a : Low.Addr) :
    CoupledRef {y : MState × Low.PMem | y.2 = y.1.pmem}
      ((ofRust (callBin a) : Comp (K MState) Unit).run : K MState)
      ((ofRust (callLow a)) : Comp (K Low.PMem) Unit).run :=
  coupledRef_of_proj (callBin_low a)

/-- **The x86-64 binary refines Aeneas's `incr`**: the backend's link, then the shared chain. -/
theorem incr_chain {S : Finset Ptr} {addr : Ptr → Low.Addr} {p : Ptr} (hp : p.IsCell)
    (hpS : p ∈ S) (hS : ∀ q ∈ S, ∀ r ∈ S, r ≠ q → Low.Apart (addr q) (addr r)) :
    CoupledRef (SetRel.comp {y : MState × Low.PMem | y.2 = y.1.pmem} (LowCpl S addr p))
      ((ofRust (callBin (addr p)) : Comp (K MState) Unit).run : K MState)
      ((ofRust incrA : Comp (K U32) Unit).run) :=
  (bin_refines (addr p)).trans (low_chain hp hpS hS)

/-- The coupling is the expected one: a machine state is coupled to Aeneas's value `v` where the
four bytes at `p`'s address hold it. -/
theorem mem_incr_coupling {S : Finset Ptr} {addr : Ptr → Low.Addr} {p : Ptr} (hpS : p ∈ S)
    (hS : ∀ q ∈ S, q.IsCell) {c : MState} {v : U32} (hv : read32 c.mem (addr p) = v.bv) :
    (c, v) ∈ SetRel.comp {y : MState × Low.PMem | y.2 = y.1.pmem} (LowCpl S addr p) :=
  SetRel.prodMk_mem_comp (b := c.pmem) rfl (mem_lowCpl hpS hS (by rw [read32_pmem, hv]))

end RGAeneasTest.Spike.IncrX86
