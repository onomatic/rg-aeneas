import RGAeneasTest.Heap.Mixed
import RGAeneasHeap.Split

/-!
# The safe caller split at its call into the unsafe callee

`llbc2lean.py` also translates `swap_incr` as a program of steps (`mixed.heap.swap_incr_prog`): its
code up to the call, the call, its code after, each one atomic step. Between steps the function's
frame is not in memory: a step saves it (`Mem.frame`, `Mem.clear`) and the next restores it
(`Mem.restore`), passing it as a value. So no other thread's step can touch it, and the coupling
can say that no frame is live at every point between steps, as it must, holding there throughout.

The program refines the specification in two steps, Aeneas's `swap` then adding one
(`swapIncr_split_refines`): the code up to the call refines doing nothing, the call refines
`swap` from the callee's lemma (`call_ok`, from `Mixed.swap_raw_eq`), the code after
refines adding one.
-/

open Aeneas Aeneas.Std Result
open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Presheaf RGAeneas RGAeneas.Heap

namespace RGAeneasTest.Heap.MixedSplit

open Safe1 (swapA)

/-! ### The steps -/

/-- The caller's frame: pointers to the cells in its locals 1 and 2. -/
def args0 (pa pb : Ptr) : Frame := fun k =>
  if k = 1 then some (.ptr pa) else if k = 2 then some (.ptr pb) else none

/-- Up to the call, the function only fills its frame, which it keeps, passing the pointers. -/
theorem seg0_eq (pa pb : Ptr) (m : Mem) :
    ∃ F : Frame, mixed.heap.swap_incr_seg0 0 (args0 pa pb) m =
        ok ((F, [.ptr pa, .ptr pb]), m.clear 0) ∧
      F 0 = some .unit ∧ F 1 = some (.ptr pa) ∧ F 3 = some .unit ∧ F 7 = some .unit := by
  simp [mixed.heap.swap_incr_seg0, Mem.read, Mem.write, Mem.live, Val.toPtr, args0]

/-- **The call, at any frame, from the callee's lemma** (`swap_raw_eq`): it swaps the cells,
leaving no frame. -/
theorem call_ok (f : ℕ) {pa pb : Ptr} (hpa : pa.IsCell) (hpb : pb.IsCell) (hab : pa ≠ pb)
    {m : Mem} {a b : U32} (ha : m pa = some (.u32 a)) (hb : m pb = some (.u32 b))
    (hfree : ∀ k f, m (loc k f) = none) :
    ∃ m', callFn mixed.heap.swap_raw f [.ptr pa, .ptr pb] m = ok (.unit, m') ∧
      m' pa = some (.u32 b) ∧ m' pb = some (.u32 a) ∧ ∀ k f, m' (loc k f) = none := by
  have hpa' := fun k g => (hpa k g).symm
  have hpb' := fun k g => (hpb k g).symm
  simp only [Ptr.IsCell] at hpa hpb
  simp only [callFn, passArgs, Mem.write, Mem.live, Function.update_self, Function.update_idem,
    Nat.reduceAdd, Std.bind_pure, bind_ok, Mem.read, Mem.dead, ne_eq, hpa, not_false_eq_true,
    Function.update_of_ne, ha, hpb, hb, loc_inj, OfNat.one_ne_ofNat, and_true,
    Mixed.swap_raw_eq (a := a) (b := b) f hpa hpb hab, OfNat.zero_ne_ofNat, zero_ne_one, ok.injEq,
    Prod.mk.injEq, true_and, exists_eq_left', hab, Function.update_apply, hpb', hpa', hfree,
    ite_eq_left_iff, not_and]
  intro k g
  by_cases hg : g = f <;> simp_all

section Seg1

variable {pa pb : Ptr} (hpa : pa.IsCell) (hab : pa ≠ pb) {F : Frame}
  (hF0 : F 0 = some .unit) (hF1 : F 1 = some (.ptr pa)) (hF3 : F 3 = some .unit)
  (hF7 : F 7 = some .unit) {m : Mem} {x y : U32} (hx : m pa = some (.u32 x))
  (hy : m pb = some (.u32 y)) (hfree : ∀ k f, m (loc k f) = none)
include hpa hab hF0 hF1 hF3 hF7 hx hy hfree

/-- **After the call**, where the addition returns, the first cell holds its value plus one, and
the frame is gone. -/
theorem seg1_ok {z : U32} (hr : x + 1#u32 = ok z) :
    ∃ s' m', mixed.heap.swap_incr_seg1 0 F .unit m = ok (s', m') ∧ m' pa = some (.u32 z) ∧
      m' pb = some (.u32 y) ∧ ∀ k f, m' (loc k f) = none := by
  have hpa' := fun k g => (hpa k g).symm
  have hpa2 : ∀ k f, pa ≠ loc k f := hpa
  simp [hpa2, mixed.heap.swap_incr_seg1, Mem.read, Mem.write, Mem.live, Mem.dead, Val.toPtr,
    Val.addPanic,
    Function.update_apply, Mem.restore_cell hpa, clear_update_cell hpa,
    clear_of_free fun k => hfree k 0, hF0, hF1, hF3, hF7, hx, hy, hfree, Ne.symm hab, hpa', hr]

omit hab hy hfree in
/-- Where it panics, so does this step. -/
theorem seg1_fail {e : Error} (hr : x + 1#u32 = fail e) :
    mixed.heap.swap_incr_seg1 0 F .unit m = fail e := by
  have hpa' := fun k g => (hpa k g).symm
  have hpa2 : ∀ k f, pa ≠ loc k f := hpa
  simp [hpa2, mixed.heap.swap_incr_seg1, Mem.read, Mem.write, Mem.live, Mem.dead, Val.toPtr,
    Val.addPanic,
    Function.update_apply, Mem.restore_cell hpa, hF0, hF1, hF3, hF7, hx, hpa', hr]

end Seg1

/-! ### The program against the specification in two steps -/

/-- The specification's second step: adding one to the first value. -/
def incrA (ab : U32 × U32) : Result (Unit × (U32 × U32)) := do
  let a ← ab.1 + 1#u32
  ok ((), (a, ab.2))

variable {K : Type → Type} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K]

/-- A call of `swap_incr` on the cells `pa` and `pb`, as a program of steps: its code up to the
call, the call, its code after. -/
noncomputable def prog (pa pb : Ptr) : Comp (K Mem) Unit := do
  let _ ← mixed.heap.swap_incr_prog 0 (args0 pa pb)
  pure ()

theorem cpl_functional (pa pb : Ptr) :
    ∀ c a a', (c, a) ∈ Mixed.Cpl pa pb → (c, a') ∈ Mixed.Cpl pa pb → a = a' := by
  rintro c ⟨a, b⟩ ⟨a', b'⟩ ⟨ha, hb, -⟩ ⟨ha', hb', -⟩
  simp only at ha hb ha' hb'
  rw [ha] at ha'
  rw [hb] at hb'
  rw [Val.u32.inj (Option.some.inj ha'), Val.u32.inj (Option.some.inj hb')]

/-- **`swap_incr` split at its call refines the specification in two steps**: the code up to the
call does nothing the specification sees, the call refines Aeneas's `swap` (from the callee's
lemma), and the code after refines adding one. -/
theorem swapIncr_split_refines (pa pb : Ptr) (hpa : pa.IsCell) (hpb : pb.IsCell) (hab : pa ≠ pb) :
    CoupledRef (Mixed.Cpl pa pb) ((prog pa pb : Comp (K Mem) Unit).run : K Mem)
      ((ofRust swapA : Comp (K (U32 × U32)) Unit).run ⨾
        (ofRust incrA : Comp (K (U32 × U32)) Unit).run) := by
  have hR := cpl_functional pa pb
  rw [prog, Comp.run_bind_pure, mixed.heap.swap_incr_prog, run_ofRust_unit', run_ofRust_unit']
  refine (CoupledRef.iSup_const fun x => ?_).mono (run_bind_le _ _) le_rfl
  refine stepRuns_seq_idle_coupledRef hR ?_ ?_ ?_ (idle_seq_stepRuns_seq _ _ _).le
  · -- The code up to the call returns.
    rintro ⟨c, a⟩ -
    obtain ⟨F, hF, -⟩ := seg0_eq pa pb c
    exact ⟨_, hF⟩
  · -- It leaves memory as it was.
    rintro c c' a a' h hc hc'
    obtain ⟨F, hF, -⟩ := seg0_eq pa pb c
    rw [hF, clear_of_free fun k => hc.2.2 k 0] at h
    obtain rfl := (Prod.mk.inj (Result.ok_injective h)).2
    exact hR c a a' hc hc'
  rintro ⟨c, c', -, -, h⟩
  obtain ⟨F, hF, hF0, hF1, hF3, hF7⟩ := seg0_eq pa pb c
  rw [hF] at h
  obtain rfl := (Prod.mk.inj (Result.ok_injective h)).1
  dsimp only
  refine (CoupledRef.iSup_const fun r => ?_).mono (run_bind_le _ _) le_rfl
  refine stepRuns_seq_coupledRef hR (b' := ()) ?_ ?_ ?_ ?_
  · -- The call never fails,
    rintro ⟨c, a, b⟩ ⟨ha, hb, hfree⟩ -
    obtain ⟨m', hm', -⟩ := call_ok _ hpa hpb hab ha hb hfree
    exact Or.inl ⟨_, hm'⟩
  · -- never runs forever,
    rintro ⟨c, a, b⟩ ⟨ha, hb, hfree⟩ (hd : _ = Result.div)
    obtain ⟨m', hm', -⟩ := call_ok _ hpa hpb hab ha hb hfree
    rw [hm'] at hd
    simp at hd
  · -- and swaps, as Aeneas's `swap` does.
    rintro c c' ⟨a, b⟩ ⟨a', b'⟩ h ⟨ha, hb, hfree⟩ ⟨ha', hb', -⟩
    obtain ⟨m', hm', hpa', hpb', -⟩ := call_ok _ hpa hpb hab ha hb hfree
    rw [hm'] at h
    obtain rfl := (Prod.mk.inj (Result.ok_injective h)).2
    simp only at ha' hb'
    rw [hpa'] at ha'
    rw [hpb'] at hb'
    rw [← Val.u32.inj (Option.some.inj ha'), ← Val.u32.inj (Option.some.inj hb')]
    simp [swapA, safe1.swap]
  rintro ⟨c, c', ⟨a, b⟩, ⟨ha, hb, hfree⟩, h⟩
  obtain ⟨m', hm', -⟩ := call_ok _ hpa hpb hab ha hb hfree
  rw [hm'] at h
  obtain rfl := (Prod.mk.inj (Result.ok_injective h)).1
  rw [run_ofRust_eq_iSup]
  refine CoupledRef.iSup_const fun s' => stepRuns_coupledRef hR ?_ ?_ ?_
  · -- After the call, the code fails only where adding one does,
    rintro ⟨c, x, y⟩ ⟨hx, hy, hfree⟩ hA
    cases hr : x + 1#u32 with
    | ret z =>
      obtain ⟨s', m', hm', -⟩ := seg1_ok hpa hab hF0 hF1 hF3 hF7 hx hy hfree hr
      exact Or.inl ⟨_, hm'⟩
    | vis e k =>
      exfalso
      obtain ⟨e', hr⟩ := eq_fail_of_vis hr
      rcases hA with ⟨_, hz⟩ | hz <;> simp [divSet, incrA, hr] at hz
    | div => exact absurd hr (add_ne_div _ _)
  · -- never runs forever,
    rintro ⟨c, x, y⟩ ⟨hx, hy, hfree⟩ (hd : _ = Result.div)
    exfalso
    cases hr : x + 1#u32 with
    | ret z =>
      obtain ⟨s', m', hm', -⟩ := seg1_ok hpa hab hF0 hF1 hF3 hF7 hx hy hfree hr
      rw [hm'] at hd
      simp at hd
    | vis e k =>
      obtain ⟨e', hr⟩ := eq_fail_of_vis hr
      rw [seg1_fail hpa hF0 hF1 hF3 hF7 hx hr] at hd
      simp at hd
    | div => exact absurd hr (add_ne_div _ _)
  · -- and where it returns, it adds one to the first cell.
    rintro c c' ⟨x, y⟩ ⟨x', y'⟩ h ⟨hx, hy, hfree⟩ ⟨hx', hy', -⟩
    cases hr : x + 1#u32 with
    | ret z =>
      obtain ⟨s', m', hm', hpa', hpb', -⟩ := seg1_ok hpa hab hF0 hF1 hF3 hF7 hx hy hfree hr
      rw [hm'] at h
      obtain rfl := (Prod.mk.inj (Result.ok_injective h)).2
      simp only at hx' hy'
      rw [hpa'] at hx'
      rw [hpb'] at hy'
      rw [← Val.u32.inj (Option.some.inj hx'), ← Val.u32.inj (Option.some.inj hy')]
      simp [incrA, hr]
    | vis e k =>
      obtain ⟨e', hr⟩ := eq_fail_of_vis hr
      rw [seg1_fail hpa hF0 hF1 hF3 hF7 hx hr] at h
      simp at h
    | div => exact absurd hr (add_ne_div _ _)

end RGAeneasTest.Heap.MixedSplit
