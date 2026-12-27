import RGAeneasTest.Spike.Wasm
import RGAeneasTest.Spike.Incr

/-!
# Spike: `safe1::incr` on wasm32

The wasm32 build (`incrWasm`), by `rustc --target wasm32-unknown-unknown --emit obj` with the same
flags as the x86-64 build, from `wasm-tools print`:
```
(func (param i32) (local i32)
  block
    local.get 0  i32.load  local.tee 1  i32.const -1  i32.eq  br_if 0
    local.get 0  local.get 1  i32.const 1  i32.add  i32.store  return
  end
  i32.const 56  call $core::panicking::panic_const::panic_const_add_overflow  unreachable)
```
lifted to the neutral level's `incrLow`, the same program the x86-64 build lifts to: the two
commute with taking memory (`callWasm_low`), outcomes included, and the rest of the chain is
`Incr.low_chain`. A cell whose bytes lie past the end of memory is not live above.
-/

open Aeneas Aeneas.Std Result
open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Presheaf RGAeneas RGAeneas.Heap
open RGAeneasTest.Heap.Safe1 (incrA)
open RGAeneasTest.Spike.Incr

namespace RGAeneasTest.Spike.IncrWasm

open Wasm

/-- The function's body. -/
def incrWasm : List Instr :=
  [.block [.localGet 0, .i32Load, .localTee 1, .i32Const 0xffffffff#32, .i32Eq, .brIf 0,
      .localGet 0, .localGet 1, .i32Const 1#32, .i32Add, .i32Store, .ret],
   .i32Const 56#32, .call 0, .unreachable]

/-- The imported functions, by their paths. -/
def incrImports : ℕ → Option String
  | 0 => some "core::panicking::panic_const::panic_const_add_overflow"
  | _ => none

/-- A call of the function on the address `a`: in local 0, local 1 zero. -/
def callWasm (a : BitVec 32) (s : State) : Result (Unit × State) := do
  let s' ← Wasm.callFn incrImports incrWasm 16
    { stack := [], locals := fun i => if i = 0 then a else 0, mem := s.mem }
  ok ((), s')

/-- **The function lifts to the neutral level**: the same outcome, on the same memory. -/
theorem callWasm_low (a : BitVec 32) (s : State) :
    (do let r ← callWasm a s; ok ((), r.2.mem)) = callLow (addr a) s.mem := by
  rcases callLow_cases (addr a) s.mem with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨v, h, hv, m', hw, h'⟩ <;>
    rw [h']
  · simp [callWasm, Wasm.callFn, Wasm.exec, Wasm.step, incrWasm, h]
  · simp [callWasm, Wasm.callFn, Wasm.exec, Wasm.step, incrWasm, incrImports, Low.panicOf, h]
  · have hw' : Low.write32 s.mem (addr a) (v + 1#32) = some m' := hw
    simp [callWasm, Wasm.callFn, Wasm.exec, Wasm.step, incrWasm, h, hv, hw']

variable {K : Type → Type} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K]

/-- **The function refines the neutral level's program**, coupled by taking memory. -/
theorem wasm_refines (a : BitVec 32) :
    CoupledRef {y : State × Low.PMem | y.2 = y.1.mem}
      ((ofRust (callWasm a) : Comp (K State) Unit).run : K State)
      ((ofRust (callLow (addr a))) : Comp (K Low.PMem) Unit).run :=
  coupledRef_of_proj (callWasm_low a)

/-- **The wasm32 function refines Aeneas's `incr`**: the backend's link, then the shared chain,
cells at `i32` addresses. -/
theorem incr_chain {S : Finset Ptr} {waddr : Ptr → BitVec 32} {p : Ptr} (hp : p.IsCell)
    (hpS : p ∈ S)
    (hS : ∀ q ∈ S, ∀ r ∈ S, r ≠ q → Low.Apart (addr (waddr q)) (addr (waddr r))) :
    CoupledRef (SetRel.comp {y : State × Low.PMem | y.2 = y.1.mem}
        (LowCpl S (addr ∘ waddr) p))
      ((ofRust (callWasm (waddr p)) : Comp (K State) Unit).run : K State)
      ((ofRust incrA : Comp (K U32) Unit).run) :=
  (wasm_refines (waddr p)).trans (low_chain (addr := addr ∘ waddr) hp hpS hS)

/-- The coupling is the expected one: a state is coupled to Aeneas's value `v` where the four
bytes at `p`'s address are mapped and hold it. -/
theorem mem_incr_coupling {S : Finset Ptr} {waddr : Ptr → BitVec 32} {p : Ptr} (hpS : p ∈ S)
    (hS : ∀ q ∈ S, q.IsCell) {s : State} {v : U32}
    (hv : Low.read32 s.mem (addr (waddr p)) = some v.bv) :
    (s, v) ∈ SetRel.comp {y : State × Low.PMem | y.2 = y.1.mem} (LowCpl S (addr ∘ waddr) p) :=
  SetRel.prodMk_mem_comp (b := s.mem) rfl (mem_lowCpl (addr := addr ∘ waddr) hpS hS hv)

end RGAeneasTest.Spike.IncrWasm
