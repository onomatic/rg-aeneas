import RGAeneasTest.Heap.Safe1.Heap
import RGAeneasTest.Heap.Safe1.Aeneas
import RGAeneasHeap.Refine
import RGAeneasTest.Heap.Unsafe1.Heap

/-!
# The heap model of safe Rust refines Aeneas's translation

`safe1::incr(x: &mut u32)` translated twice: by `llbc2lean.py` from Charon's output, a function on
memory reading and writing the cell `x` points to (`safe1.heap.incr`), and by Aeneas, a function on
the value (`safe1.incr`). Under the coupling that the cell holds Aeneas's value, a call of the
one refines the other (`incr_refines`), step against step: both panic on overflow, and otherwise
the cell ends holding what Aeneas returns.
-/

open Aeneas Aeneas.Std Result
open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Presheaf RGAeneas RGAeneas.Heap

namespace RGAeneasTest.Heap.Safe1

/-- A call of the heap `incr` on the cell `p`: the caller passes `p` in local 1. -/
def callIncr (p : Ptr) (m : Mem) : Result (Unit × Mem) := do
  let m := m.live (loc 1)
  let m ← m.write (loc 1) (.ptr p)
  let m ← safe1.heap.incr 0 m
  ok ((), m)

/-- Aeneas's `incr`, as a step on the value. -/
def incrA (x : U32) : Result (Unit × U32) := do
  let y ← safe1.incr x
  ok ((), y)

/-- The coupling: the cell `p` holds Aeneas's value, and local 1 is free for the call. -/
def IncrCpl (p : Ptr) : Set (Mem × U32) := {x | x.1 p = some (.u32 x.2) ∧ x.1 (loc 1) = none}

/-- Where Aeneas's addition returns, a call returns, the cell holding the sum and local 1 free. -/
theorem callIncr_ok {p : Ptr} (hp : ∀ k, p ≠ loc k) {m : Mem} {a y : U32}
    (hm : m p = some (.u32 a)) (hr : a + 1#u32 = ok y) :
    ∃ m', callIncr p m = ok ((), m') ∧ m' p = some (.u32 y) ∧ m' (loc 1) = none := by
  have hp' := fun k => (hp k).symm
  simp [callIncr, safe1.heap.incr, Mem.read, Mem.write, Mem.live, Mem.dead, Val.toPtr, Val.addPanic,
    Function.update_apply, hm, hp, hp', hr]

/-- Where it panics, a call panics. -/
theorem callIncr_fail {p : Ptr} (hp : ∀ k, p ≠ loc k) {m : Mem} {a : U32} {e : Error}
    (hm : m p = some (.u32 a)) (hr : a + 1#u32 = fail e) : callIncr p m = fail e := by
  have hp' := fun k => (hp k).symm
  simp [callIncr, safe1.heap.incr, Mem.read, Mem.write, Mem.live, Mem.dead, Val.toPtr, Val.addPanic,
    Function.update_apply, hm, hp, hp', hr]

variable {K : Type → Type} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K]

/-- **A call of the heap `incr` refines Aeneas's `incr`**, under the coupling that the cell holds
Aeneas's value. -/
theorem incr_refines (p : Ptr) (hp : ∀ k, p ≠ loc k) :
    CoupledRef (IncrCpl p) ((ofRust (callIncr p) : Comp (K Mem) Unit).run : K Mem)
      ((ofRust incrA : Comp (K U32) Unit).run) := by
  refine ofRust_coupledRef ?_ ?_ ?_ ?_
  · -- The value is the cell's.
    rintro c a a' ⟨ha, -⟩ ⟨ha', -⟩
    rw [ha] at ha'
    exact Val.u32.inj (Option.some.inj ha')
  · -- The heap code fails only where Aeneas's does.
    rintro ⟨c, a⟩ ⟨hc, -⟩ hA
    cases hr : a + 1#u32 with
    | ret y =>
      obtain ⟨m', hm', -⟩ := callIncr_ok hp hc hr
      exact Or.inl ⟨_, hm'⟩
    | vis e k =>
      exfalso
      obtain ⟨e', hr⟩ := eq_fail_of_vis hr
      rcases hA with ⟨y, hy⟩ | hy <;> simp [divSet, incrA, safe1.incr, hr] at hy
    | div => exact absurd hr (add_ne_div _ _)
  · -- It never runs forever.
    rintro ⟨c, a⟩ ⟨hc, -⟩ (hd : callIncr p c = Result.div)
    exfalso
    cases hr : a + 1#u32 with
    | ret y =>
      obtain ⟨m', hm', -⟩ := callIncr_ok hp hc hr
      rw [hm'] at hd
      simp at hd
    | vis e k =>
      obtain ⟨e', hr⟩ := eq_fail_of_vis hr
      rw [callIncr_fail hp hc hr] at hd
      simp at hd
    | div => exact absurd hr (add_ne_div _ _)
  · -- Where it returns, Aeneas's code returns the cell's new value.
    rintro c c' a a' h ⟨hc, -⟩ ⟨hc', -⟩
    cases hr : a + 1#u32 with
    | ret y =>
      obtain ⟨m', hm', hp', -⟩ := callIncr_ok hp hc hr
      rw [hm'] at h
      obtain rfl := (Prod.mk.inj (Result.ok_injective h)).2
      simp only at hc'
      rw [hp'] at hc'
      obtain rfl := Val.u32.inj (Option.some.inj hc')
      simp [incrA, safe1.incr, hr]
    | vis e k =>
      obtain ⟨e', hr⟩ := eq_fail_of_vis hr
      rw [callIncr_fail hp hc hr] at h
      simp at h
    | div => exact absurd hr (add_ne_div _ _)

/-! ### Swapping, safe and unsafe, against Aeneas's swap -/

/-- A call of the heap `swap`, safe Rust, on the cells `pa` and `pb`. -/
def callSwap (pa pb : Ptr) (m : Mem) : Result (Unit × Mem) := do
  let m := m.live (loc 1)
  let m ← m.write (loc 1) (.ptr pa)
  let m := m.live (loc 2)
  let m ← m.write (loc 2) (.ptr pb)
  let m ← safe1.heap.swap 0 m
  ok ((), m)

/-- A call of the heap `swap_raw`, unsafe Rust through raw pointers, on the same cells. -/
def callSwapRaw (pa pb : Ptr) (m : Mem) : Result (Unit × Mem) := do
  let m := m.live (loc 1)
  let m ← m.write (loc 1) (.ptr pa)
  let m := m.live (loc 2)
  let m ← m.write (loc 2) (.ptr pb)
  let m ← unsafe1.heap.swap_raw 0 m
  ok ((), m)

/-- Aeneas's `swap` of the safe code, as a step on the pair of values. -/
def swapA (ab : U32 × U32) : Result (Unit × (U32 × U32)) := do
  let r ← safe1.swap ab.1 ab.2
  ok ((), r)

/-- The coupling: the cells hold Aeneas's pair, and the argument locals are free. -/
def SwapCpl (pa pb : Ptr) : Set (Mem × (U32 × U32)) :=
  {x | x.1 pa = some (.u32 x.2.1) ∧ x.1 pb = some (.u32 x.2.2) ∧ x.1 (loc 1) = none ∧
    x.1 (loc 2) = none}

theorem swapCpl_functional (pa pb : Ptr) :
    ∀ c a a', (c, a) ∈ SwapCpl pa pb → (c, a') ∈ SwapCpl pa pb → a = a' := by
  rintro c ⟨a, b⟩ ⟨a', b'⟩ ⟨ha, hb, -⟩ ⟨ha', hb', -⟩
  simp only at ha hb ha' hb'
  rw [ha] at ha'
  rw [hb] at hb'
  rw [Val.u32.inj (Option.some.inj ha'), Val.u32.inj (Option.some.inj hb')]

section Calls

variable {pa pb : Ptr} (hpa : ∀ k, pa ≠ loc k) (hpb : ∀ k, pb ≠ loc k) (hab : pa ≠ pb)
include hpa hpb hab

theorem callSwap_ok {m : Mem} {a b : U32} (ha : m pa = some (.u32 a))
    (hb : m pb = some (.u32 b)) :
    ∃ m', callSwap pa pb m = ok ((), m') ∧ m' pa = some (.u32 b) ∧ m' pb = some (.u32 a) ∧
      m' (loc 1) = none ∧ m' (loc 2) = none := by
  have hpa' := fun k => (hpa k).symm
  have hpb' := fun k => (hpb k).symm
  simp [callSwap, safe1.heap.swap, Mem.read, Mem.write, Mem.live, Mem.dead, Val.toPtr,
    Function.update_apply, ha, hb, hab, Ne.symm hab, hpa, hpb, hpa', hpb']

theorem callSwapRaw_ok {m : Mem} {a b : U32} (ha : m pa = some (.u32 a))
    (hb : m pb = some (.u32 b)) :
    ∃ m', callSwapRaw pa pb m = ok ((), m') ∧ m' pa = some (.u32 b) ∧ m' pb = some (.u32 a) ∧
      m' (loc 1) = none ∧ m' (loc 2) = none := by
  have hpa' := fun k => (hpa k).symm
  have hpb' := fun k => (hpb k).symm
  simp [callSwapRaw, unsafe1.heap.swap_raw, Mem.read, Mem.write, Mem.live, Mem.dead, Val.toPtr,
    Function.update_apply, ha, hb, hab, Ne.symm hab, hpa, hpb, hpa', hpb']

end Calls

/-- Calls that swap the cells refine Aeneas's `swap`. -/
theorem swapping_refines {pa pb : Ptr} {g : Mem → Result (Unit × Mem)}
    (hg : ∀ m a b, m pa = some (.u32 a) → m pb = some (.u32 b) →
      ∃ m', g m = ok ((), m') ∧ m' pa = some (.u32 b) ∧ m' pb = some (.u32 a) ∧
        m' (loc 1) = none ∧ m' (loc 2) = none) :
    CoupledRef (SwapCpl pa pb) ((ofRust g : Comp (K Mem) Unit).run : K Mem)
      ((ofRust swapA : Comp (K (U32 × U32)) Unit).run) := by
  refine ofRust_coupledRef (swapCpl_functional pa pb) ?_ ?_ ?_
  · rintro ⟨c, a, b⟩ ⟨ha, hb, -⟩ -
    obtain ⟨m', hm', -⟩ := hg c a b ha hb
    exact Or.inl ⟨_, hm'⟩
  · rintro ⟨c, a, b⟩ ⟨ha, hb, -⟩ (hd : g c = Result.div)
    obtain ⟨m', hm', -⟩ := hg c a b ha hb
    rw [hm'] at hd
    simp at hd
  · rintro c c' ⟨a, b⟩ ⟨a', b'⟩ h ⟨ha, hb, -⟩ ⟨ha', hb', -⟩
    obtain ⟨m', hm', hpa', hpb', -⟩ := hg c a b ha hb
    rw [hm'] at h
    obtain rfl := (Prod.mk.inj (Result.ok_injective h)).2
    simp only at ha' hb'
    rw [hpa'] at ha'
    rw [hpb'] at hb'
    rw [← Val.u32.inj (Option.some.inj ha'), ← Val.u32.inj (Option.some.inj hb')]
    simp [swapA, safe1.swap]

/-- **The safe heap `swap` refines Aeneas's `swap`.** -/
theorem swap_refines (pa pb : Ptr) (hpa : ∀ k, pa ≠ loc k) (hpb : ∀ k, pb ≠ loc k)
    (hab : pa ≠ pb) :
    CoupledRef (SwapCpl pa pb) ((ofRust (callSwap pa pb) : Comp (K Mem) Unit).run : K Mem)
      ((ofRust swapA : Comp (K (U32 × U32)) Unit).run) :=
  swapping_refines fun _ _ _ ha hb => callSwap_ok hpa hpb hab ha hb

/-- **The unsafe `swap_raw` refines Aeneas's `swap` of the safe code**: Aeneas's translation of
the safe code as a specification of the unsafe one. -/
theorem swapRaw_refines (pa pb : Ptr) (hpa : ∀ k, pa ≠ loc k) (hpb : ∀ k, pb ≠ loc k)
    (hab : pa ≠ pb) :
    CoupledRef (SwapCpl pa pb) ((ofRust (callSwapRaw pa pb) : Comp (K Mem) Unit).run : K Mem)
      ((ofRust swapA : Comp (K (U32 × U32)) Unit).run) :=
  swapping_refines fun _ _ _ ha hb => callSwapRaw_ok hpa hpb hab ha hb

/-- **Mixing, compositionally**: the unsafe swap, then the safe one, refines Aeneas's swap twice,
each refinement proved on its own. -/
theorem swapRaw_then_swap_refines (pa pb : Ptr) (hpa : ∀ k, pa ≠ loc k)
    (hpb : ∀ k, pb ≠ loc k) (hab : pa ≠ pb) :
    CoupledRef (SwapCpl pa pb)
      (((ofRust (callSwapRaw pa pb) : Comp (K Mem) Unit).run ⨾
        (ofRust (callSwap pa pb) : Comp (K Mem) Unit).run : K Mem))
      ((ofRust swapA : Comp (K (U32 × U32)) Unit).run ⨾
        (ofRust swapA : Comp (K (U32 × U32)) Unit).run) :=
  (swapRaw_refines pa pb hpa hpb hab).seq (swap_refines pa pb hpa hpb hab)

end RGAeneasTest.Heap.Safe1
