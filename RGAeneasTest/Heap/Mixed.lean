import RGAeneasTest.Heap.Mixed.Heap
import RGAeneasTest.Heap.Safe1.Aeneas
import RGAeneasTest.Heap.Safe1

/-!
# A safe function calling an unsafe one, refined against a functional specification

```rust
pub unsafe fn swap_raw(a: *mut u32, b: *mut u32) { let t = *a; *a = *b; *b = t; }
pub fn swap_incr(a: &mut u32, b: &mut u32) { unsafe { swap_raw(a, b) }; *a = *a + 1; }
```

Aeneas's output for this crate (`rust/mixed`, made as in `rust/README.md`) has `sorry` for both
bodies; its messages name the raw-pointer dereference and `&raw mut`. So the functional
specification is written by hand
(`swapIncrSpec`), in the shape of Aeneas's translation, with Aeneas's translation of the safe
`swap` (`safe1.swap`) standing for `swap_raw`.

`tools/llbc2lean.py` translates both, the call passing its arguments in the frame below the
caller's. The callee is proved once, at any frame (`swap_raw_eq`), and its lemma rewrites the call
in the caller's proof (`callSwapIncr_ok`). A call of the caller then refines the specification
(`swapIncr_refines`), under the coupling that the cells hold the specification's values and no
frame is live.
-/

open Aeneas Aeneas.Std Result
open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Presheaf RGAeneas RGAeneas.Heap

namespace RGAeneasTest.Heap.Mixed

/-- A cell outside every frame. -/
def Cell (p : Ptr) : Prop := ∀ k f, p ≠ loc k f

/-! ### The callee, at any frame -/

/-- **`swap_raw`, called at frame `f` with pointers to two cells, swaps them**, leaving the unit
result in its local 0 and its other locals dead. -/
theorem swap_raw_eq (f : ℕ) {m : Mem} {pa pb : Ptr} (hpa : Cell pa) (hpb : Cell pb)
    (hab : pa ≠ pb) {a b : U32} (ha : m pa = some (.u32 a)) (hb : m pb = some (.u32 b))
    (h1 : m (loc 1 f) = some (.ptr pa)) (h2 : m (loc 2 f) = some (.ptr pb)) :
    mixed.heap.swap_raw f m = ok (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update m pa (some (.u32 b)))
        pb (some (.u32 a))) (loc 0 f) (some .unit)) (loc 1 f) none) (loc 2 f) none) (loc 3 f) none)
        (loc 4 f) none) (loc 5 f) none) := by
  have hpa' := fun k g => (hpa k g).symm
  have hpb' := fun k g => (hpb k g).symm
  simp only [Cell] at hpa hpb
  simp only [mixed.heap.swap_raw, Mem.write, Mem.live, Function.update_self, Function.update_idem,
    Mem.read, ne_eq, loc_inj, OfNat.one_ne_ofNat, and_true, not_false_eq_true,
    Function.update_of_ne, Val.toPtr, Function.update_apply, Nat.reduceEqDiff, Mem.dead,
    OfNat.zero_ne_ofNat, bind_ok, one_ne_zero, h1, OfNat.ofNat_ne_zero, h2, hpa, ↓reduceIte, ha,
    hpa', hpb, Ne.symm hab, hb, hpb', ok.injEq]
  funext p
  simp only [Function.update_apply]
  split_ifs <;> simp_all

/-! ### The caller, from the callee's lemma -/

/-- A call of `swap_incr` on the cells `pa` and `pb`, from the outermost frame. -/
def callSwapIncr (pa pb : Ptr) (m : Mem) : Result (Unit × Mem) := do
  let m := m.live (loc 1)
  let m ← m.write (loc 1) (.ptr pa)
  let m := m.live (loc 2)
  let m ← m.write (loc 2) (.ptr pb)
  let m ← mixed.heap.swap_incr 0 m
  let m := m.dead (loc 0)
  ok ((), m)

section Calls

variable {pa pb : Ptr} (hpa : Cell pa) (hpb : Cell pb) (hab : pa ≠ pb) {m : Mem} {a b : U32}
  (ha : m pa = some (.u32 a)) (hb : m pb = some (.u32 b)) (hfree : ∀ k f, m (loc k f) = none)
include hpa hpb hab ha hb hfree

/-- Where Aeneas's addition returns, a call returns, the first cell holding the second's value
plus one, the second the first's, and no frame live. -/
theorem callSwapIncr_ok {y : U32} (hr : b + 1#u32 = ok y) :
    ∃ m', callSwapIncr pa pb m = ok ((), m') ∧ m' pa = some (.u32 y) ∧ m' pb = some (.u32 a) ∧
      ∀ k f, m' (loc k f) = none := by
  have hpa' := fun k g => (hpa k g).symm
  have hpb' := fun k g => (hpb k g).symm
  simp only [Cell] at hpa hpb
  simp only [callSwapIncr, Mem.write, Mem.live, Function.update_self, Function.update_idem,
    mixed.heap.swap_incr, ne_eq, loc_inj, OfNat.zero_ne_ofNat, and_true, not_false_eq_true,
    Function.update_of_ne, Mem.read, OfNat.one_ne_ofNat, Val.toPtr, Nat.reduceEqDiff, zero_add,
    Mem.dead, OfNat.ofNat_ne_zero, zero_ne_one, and_self, Function.update_apply, Val.addPanic,
    bind_ok, Nat.succ_ne_self, OfNat.ofNat_ne_one, one_ne_zero, Std.bind_assoc, hpa, ha, hpb, hb,
    swap_raw_eq (a := a) (b := b) _ hpa hpb hab, and_false, hpb', hpa', ↓reduceIte, hab, hr,
    ok.injEq, Prod.mk.injEq, true_and, exists_eq_left', Ne.symm hab, hfree, ite_eq_left_iff,
    not_and]
  intro k f
  rcases f with _ | _ | f <;> rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp

omit hfree in
/-- Where it panics, a call panics. -/
theorem callSwapIncr_fail {e : Error} (hr : b + 1#u32 = fail e) :
    callSwapIncr pa pb m = fail e := by
  have hpa' := fun k g => (hpa k g).symm
  have hpb' := fun k g => (hpb k g).symm
  simp only [Cell] at hpa hpb
  simp [callSwapIncr, mixed.heap.swap_incr, Mem.read, Mem.write, Mem.live, Mem.dead, Val.toPtr,
    Val.addPanic, Function.update_apply, ha, hb, hab, hpa, hpb, hpa', hpb', hr,
    swap_raw_eq (a := a) (b := b) _ hpa hpb hab]

end Calls

/-! ### Against the functional specification -/

/-- `swap_incr` in the shape of Aeneas's translation, with `safe1.swap` for `swap_raw`. -/
def swapIncrSpec (a b : U32) : Result (U32 × U32) := do
  let (a, b) ← safe1.swap a b
  let a ← a + 1#u32
  ok (a, b)

/-- The specification as a step on the pair of values. -/
def swapIncrA (ab : U32 × U32) : Result (Unit × (U32 × U32)) := do
  let r ← swapIncrSpec ab.1 ab.2
  ok ((), r)

/-- The coupling: the cells hold the specification's pair, and no frame is live. -/
def Cpl (pa pb : Ptr) : Set (Mem × (U32 × U32)) :=
  {x | x.1 pa = some (.u32 x.2.1) ∧ x.1 pb = some (.u32 x.2.2) ∧ ∀ k f, x.1 (loc k f) = none}

variable {K : Type → Type} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K]

/-- **A call of the safe `swap_incr`, through the unsafe `swap_raw`, refines the functional
specification.** -/
theorem swapIncr_refines (pa pb : Ptr) (hpa : Cell pa) (hpb : Cell pb) (hab : pa ≠ pb) :
    CoupledRef (Cpl pa pb) ((ofRust (callSwapIncr pa pb) : Comp (K Mem) Unit).run : K Mem)
      ((ofRust swapIncrA : Comp (K (U32 × U32)) Unit).run) := by
  refine ofRust_coupledRef ?_ ?_ ?_ ?_
  · -- The pair is the cells'.
    rintro c ⟨a, b⟩ ⟨a', b'⟩ ⟨ha, hb, -⟩ ⟨ha', hb', -⟩
    simp only at ha hb ha' hb'
    rw [ha] at ha'
    rw [hb] at hb'
    rw [Val.u32.inj (Option.some.inj ha'), Val.u32.inj (Option.some.inj hb')]
  · -- The heap code fails only where the specification does.
    rintro ⟨c, a, b⟩ ⟨ha, hb, hfree⟩ hA
    cases hr : b + 1#u32 with
    | ret y =>
      obtain ⟨m', hm', -⟩ := callSwapIncr_ok hpa hpb hab ha hb hfree hr
      exact Or.inl ⟨_, hm'⟩
    | vis e k =>
      exfalso
      obtain ⟨e', hr⟩ := eq_fail_of_vis hr
      rcases hA with ⟨y, hy⟩ | hy <;>
        simp [divSet, swapIncrA, swapIncrSpec, safe1.swap, hr] at hy
    | div => exact absurd hr (add_ne_div _ _)
  · -- It never runs forever.
    rintro ⟨c, a, b⟩ ⟨ha, hb, hfree⟩ (hd : callSwapIncr pa pb c = Result.div)
    exfalso
    cases hr : b + 1#u32 with
    | ret y =>
      obtain ⟨m', hm', -⟩ := callSwapIncr_ok hpa hpb hab ha hb hfree hr
      rw [hm'] at hd
      simp at hd
    | vis e k =>
      obtain ⟨e', hr⟩ := eq_fail_of_vis hr
      rw [callSwapIncr_fail hpa hpb hab ha hb hr] at hd
      simp at hd
    | div => exact absurd hr (add_ne_div _ _)
  · -- Where it returns, the specification returns the cells' new values.
    rintro c c' ⟨a, b⟩ ⟨a', b'⟩ h ⟨ha, hb, hfree⟩ ⟨ha', hb', -⟩
    cases hr : b + 1#u32 with
    | ret y =>
      obtain ⟨m', hm', hpa', hpb', -⟩ := callSwapIncr_ok hpa hpb hab ha hb hfree hr
      rw [hm'] at h
      obtain rfl := (Prod.mk.inj (Result.ok_injective h)).2
      simp only at ha' hb'
      rw [hpa'] at ha'
      rw [hpb'] at hb'
      rw [← Val.u32.inj (Option.some.inj ha'), ← Val.u32.inj (Option.some.inj hb')]
      simp [swapIncrA, swapIncrSpec, safe1.swap, hr]
    | vis e k =>
      obtain ⟨e', hr⟩ := eq_fail_of_vis hr
      rw [callSwapIncr_fail hpa hpb hab ha hb hr] at h
      simp at h
    | div => exact absurd hr (add_ne_div _ _)

end RGAeneasTest.Heap.Mixed
