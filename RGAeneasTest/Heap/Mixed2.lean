import RGAeneasTest.Heap.Mixed2.Heap
import RGAeneasTest.Heap.MixedSplit

/-!
# A mixed specification: unsafe code calling safe code

```rust
pub fn transfer(from: &mut u32, to: &mut u32) { *from = *from - 1; *to = *to + 1; }
pub unsafe fn transfer_twice(from: *mut u32, to: *mut u32) {
    transfer(&mut *from, &mut *to);
    transfer(&mut *from, &mut *to);
}
```

Aeneas translates `transfer` (`RGAeneasTest/Heap/Mixed2/Aeneas.lean`, its output unchanged) and not
`transfer_twice`. Nobody writes a specification of `transfer_twice`: `llbc2lean.py`, given
Aeneas's output, makes its mixed specification (`mixed2.heap.transfer_twice_spec`), its own code
between the calls and, for each call, Aeneas's `transfer` run on the cells its references point
to (`mixed2.heap.transfer_lift`).

* Linking: the heap translation of `transfer`, called on two distinct cells, is Aeneas's lifted
  (`callFn_transfer_eq`); so the program refines its mixed specification
  (`transfer_twice_refines_spec`), the two agreeing step by step. That the cells are distinct is
  the side condition `&mut` carries, here from the pointers passed in.
* Using it: the mixed specification refines two of Aeneas's transfers on the pair of values
  (`spec_refines_transfers`), proved from Aeneas's `transfer` and the code between the calls,
  without the heap translation of `transfer`.
* Chained, through equal states (`CoupledRef.diag_trans`): the program refines the two transfers
  (`transfer_twice_refines`).
-/

open Aeneas Aeneas.Std Result
open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Presheaf RGAeneas RGAeneas.Heap

namespace RGAeneasTest.Heap.Mixed2

open MixedSplit (args0)

/-! ### Linking: the heap `transfer` is Aeneas's, on distinct cells -/

theorem callFn_transfer_eq (f : ℕ) {pa pb : Ptr} (hpa : pa.IsCell) (hpb : pb.IsCell)
    (hab : pa ≠ pb) {m : Mem} {a b : U32} (ha : m pa = some (.u32 a)) (hb : m pb = some (.u32 b))
    (hfree : ∀ k, m (loc k f) = none) :
    callFn mixed2.heap.transfer f [.ptr pa, .ptr pb] m =
      mixed2.heap.transfer_lift [.ptr pa, .ptr pb] m := by
  have hpa' := fun k g => (hpa k g).symm
  have hpb' := fun k g => (hpb k g).symm
  have hpa2 : ∀ k g, pa ≠ loc k g := hpa
  have hpb2 : ∀ k g, pb ≠ loc k g := hpb
  cases h1 : a - 1#u32 with
  | ret x =>
    cases h2 : b + 1#u32 with
    | ret y =>
      simp only [callFn, passArgs, Mem.write, Mem.live, Function.update_self, Function.update_idem,
        Nat.reduceAdd, Std.bind_pure, bind_ok, mixed2.heap.transfer, ne_eq, loc_inj,
        OfNat.zero_ne_ofNat, and_true, not_false_eq_true, Function.update_of_ne, Mem.read,
        OfNat.one_ne_ofNat, Val.toPtr, Function.update_apply, Val.subPanic, Mem.dead,
        Nat.reduceEqDiff, Val.addPanic, Nat.succ_ne_self, one_ne_zero, OfNat.ofNat_ne_zero,
        Std.bind_assoc, zero_ne_one, hpa2, ↓reduceIte, ha, hpa', hpb2, Ne.symm hab, hb, hpb', h2,
        h1, mixed2.heap.transfer_lift, Val.toU32, mixed2.transfer, ok.injEq, Prod.mk.injEq,
        true_and]
      funext p
      simp only [Function.update_apply]
      split_ifs <;> simp_all
    | vis e k =>
      obtain ⟨e', h2⟩ := eq_fail_of_vis h2
      simp [callFn, passArgs, mixed2.heap.transfer, mixed2.heap.transfer_lift, mixed2.transfer,
        Mem.read,
        Mem.write, Mem.live, Mem.dead, Val.toPtr, Val.toU32, Val.subPanic, Val.addPanic,
        Function.update_apply, ha, hb, Ne.symm hab, hpa2, hpb2, hpa', hpb', h1, h2]
    | div => exact absurd h2 (add_ne_div _ _)
  | vis e k =>
    obtain ⟨e', h1⟩ := eq_fail_of_vis h1
    simp [callFn, passArgs, mixed2.heap.transfer, mixed2.heap.transfer_lift, mixed2.transfer,
      Mem.read,
      Mem.write, Mem.live, Mem.dead, Val.toPtr, Val.toU32, Val.subPanic, Val.addPanic,
      Function.update_apply, ha, hb, Ne.symm hab, hpa2, hpb2, hpa', hpb', h1]
  | div => exact absurd h1 (sub_ne_div _ _)

/-! ### The code between calls -/

section Segs

variable (pa pb : Ptr) (m : Mem)

theorem seg0_eq :
    ∃ F : Frame, mixed2.heap.transfer_twice_seg0 0 (args0 pa pb) m =
        ok ((F, [.ptr pa, .ptr pb]), m.clear 0) ∧
      F 0 = some .unit ∧ F 1 = some (.ptr pa) ∧ F 2 = some (.ptr pb) ∧ F 3 = some .unit := by
  simp [mixed2.heap.transfer_twice_seg0, Mem.read, Mem.write, Mem.live, Val.toPtr, args0]

variable {pa pb} {F : Frame} (r : Val)

theorem seg1_eq (hF0 : F 0 = some .unit) (hF1 : F 1 = some (.ptr pa))
    (hF2 : F 2 = some (.ptr pb)) (hF3 : F 3 = some .unit) :
    ∃ F' : Frame, mixed2.heap.transfer_twice_seg1 0 F r m =
        ok ((F', [.ptr pa, .ptr pb]), m.clear 0) ∧
      F' 0 = some .unit ∧ F' 8 = some .unit := by
  simp [mixed2.heap.transfer_twice_seg1, Mem.read, Mem.write, Mem.live, Mem.dead, Val.toPtr, hF0,
    hF1,
    hF2, hF3]

theorem seg2_eq (hF0 : F 0 = some .unit) (hF8 : F 8 = some .unit) :
    ∃ F' : Frame, mixed2.heap.transfer_twice_seg2 0 F r m = ok (F', m.clear 0) := by
  simp [mixed2.heap.transfer_twice_seg2, Mem.write, Mem.dead, hF0, hF8]

end Segs

/-! ### The program against its mixed specification -/

/-- Between steps: the cells hold `u32`s, and no frame is live. -/
def Live (pa pb : Ptr) : Set Mem :=
  {m | (∃ a : U32, m pa = some (.u32 a)) ∧ (∃ b : U32, m pb = some (.u32 b)) ∧
    ∀ k f, m (loc k f) = none}

variable {K : Type → Type} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K]

/-- **`transfer_twice`, unsafe code calling safe code, refines its mixed specification**: its
own code between the calls, Aeneas's `transfer` for the calls. -/
theorem transfer_twice_refines_spec (pa pb : Ptr) (hpa : pa.IsCell) (hpb : pb.IsCell)
    (hab : pa ≠ pb) :
    CoupledRef (diagOn (Live pa pb))
      ((mixed2.heap.transfer_twice_prog 0 (args0 pa pb) : Comp (K Mem) Frame).run : K Mem)
      ((mixed2.heap.transfer_twice_spec 0 (args0 pa pb) : Comp (K Mem) Frame).run) := by
  have hcall : ∀ c ∈ Live pa pb, callFn mixed2.heap.transfer (0 + 1) [.ptr pa, .ptr pb] c =
      mixed2.heap.transfer_lift [.ptr pa, .ptr pb] c :=
    fun c ⟨⟨a, ha⟩, ⟨b, hb⟩, hfree⟩ => callFn_transfer_eq _ hpa hpb hab ha hb fun k => hfree k _
  unfold mixed2.heap.transfer_twice_prog mixed2.heap.transfer_twice_spec
  refine bind_diag (fun _ _ => rfl) ?_
  rintro x ⟨c, -, c', h⟩
  obtain ⟨F, hF, hF0, hF1, hF2, hF3⟩ := seg0_eq pa pb c
  rw [hF] at h
  obtain rfl := (Prod.mk.inj (Result.ok_injective h)).1
  refine bind_diag hcall fun r _ => bind_diag (fun _ _ => rfl) ?_
  rintro x ⟨c, -, c', h⟩
  obtain ⟨F', hF', hF0', hF8'⟩ := seg1_eq c r hF0 hF1 hF2 hF3
  rw [hF'] at h
  obtain rfl := (Prod.mk.inj (Result.ok_injective h)).1
  exact bind_diag hcall fun r _ => ofRust_diag fun _ _ => rfl

/-! ### Using the mixed specification: two transfers on a pair -/

/-- Aeneas's `transfer`, as a step on the pair of values. -/
def transferA (ab : U32 × U32) : Result (Unit × (U32 × U32)) := do
  let r ← mixed2.transfer ab.1 ab.2
  ok ((), r)

/-- The lifted `transfer` on two cells is Aeneas's on their values. -/
theorem lift_eq {pa pb : Ptr} {m : Mem} {a b : U32} (ha : m pa = some (.u32 a))
    (hb : m pb = some (.u32 b)) :
    mixed2.heap.transfer_lift [.ptr pa, .ptr pb] m = (do
      let r ← mixed2.transfer a b
      ok (.unit,
        Function.update (Function.update m pa (some (.u32 r.1))) pb (some (.u32 r.2)))) := by
  rcases result_cases (mixed2.transfer a b) with ⟨r, h⟩ | ⟨e, h⟩ | h
  · by_cases hab : pb = pa
    · subst hab
      simp_all [mixed2.heap.transfer_lift, Mem.read, Mem.write, Val.toU32]
    · simp [mixed2.heap.transfer_lift, Mem.read, Mem.write, Val.toU32, ha, hb, h, hab]
  all_goals simp [mixed2.heap.transfer_lift, Mem.read, Val.toU32, ha, hb, h]

omit [Presheaf K] in
theorem stepRuns_seq_idle' {σ β : Type} (g : σ → Result (β × σ)) (b : β) :
    (stepRuns g b : K σ) ⨾ RGAlgebra.idle = stepRuns g b := by
  rw [stepRuns_seq, stepRuns, idle_seq_idle]

section Lift

variable {pa pb : Ptr} (hab : pa ≠ pb)

/-- The lifted `transfer` against Aeneas's on the pair: from coupled states it fails or runs
forever exactly where Aeneas's does, and where it returns, so does Aeneas's, to the cells'
values. -/
theorem lift_P : ∀ x ∈ Mixed.Cpl pa pb, x.2 ∈ okSet transferA ∪ divSet transferA →
    x.1 ∈ okSet (mixed2.heap.transfer_lift [.ptr pa, .ptr pb]) ∪
      divSet (mixed2.heap.transfer_lift [.ptr pa, .ptr pb]) := by
  rintro ⟨c, a, b⟩ ⟨ha, hb, -⟩ hA
  rcases result_cases (mixed2.transfer a b) with ⟨r, h⟩ | ⟨e, h⟩ | h
  · left
    simp [okSet, lift_eq ha hb, h]
  · rcases hA with ⟨_, hy⟩ | hy <;> simp [divSet, transferA, h] at hy
  · exact Or.inr (by simp [divSet, lift_eq ha hb, h])

theorem lift_D : ∀ x ∈ Mixed.Cpl pa pb,
    x.1 ∈ divSet (mixed2.heap.transfer_lift [.ptr pa, .ptr pb]) → x.2 ∈ divSet transferA := by
  rintro ⟨c, a, b⟩ ⟨ha, hb, -⟩ hd
  rcases result_cases (mixed2.transfer a b) with ⟨r, h⟩ | ⟨e, h⟩ | h <;>
    simp [divSet, lift_eq ha hb, transferA, h] at hd ⊢

include hab in
theorem lift_w (r : Val) : ∀ c c' (ab ab' : U32 × U32),
    mixed2.heap.transfer_lift [.ptr pa, .ptr pb] c = ok (r, c') → (c, ab) ∈ Mixed.Cpl pa pb →
      (c', ab') ∈ Mixed.Cpl pa pb → transferA ab = ok ((), ab') := by
  rintro c c' ⟨a, b⟩ ⟨a', b'⟩ h ⟨ha, hb, -⟩ ⟨ha', hb', -⟩
  simp only at ha hb ha' hb'
  obtain ⟨⟨x, y⟩, hr⟩ : ∃ r, mixed2.transfer a b = ok r := by
    rcases result_cases (mixed2.transfer a b) with ⟨r, hr⟩ | ⟨e, hr⟩ | hr
    · exact ⟨r, hr⟩
    all_goals
      rw [lift_eq ha hb, hr] at h
      simp at h
  rw [lift_eq ha hb, hr] at h
  simp only [bind_ok, ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  simp [hab] at ha' hb'
  simp [transferA, hr, ha', hb']

end Lift

/-- **The mixed specification refines two of Aeneas's transfers on the pair**: proved from the
specification alone, Aeneas's `transfer` and the code between the calls, with no look at the
heap translation of `transfer`. -/
theorem spec_refines_transfers (pa pb : Ptr) (hab : pa ≠ pb) :
    CoupledRef (Mixed.Cpl pa pb)
      ((mixed2.heap.transfer_twice_spec 0 (args0 pa pb) : Comp (K Mem) Frame).run : K Mem)
      ((ofRust transferA : Comp (K (U32 × U32)) Unit).run ⨾
        (ofRust transferA : Comp (K (U32 × U32)) Unit).run) := by
  have hR := MixedSplit.cpl_functional pa pb
  have hA : (stepRuns transferA () : K (U32 × U32)) ⨾ stepRuns transferA () =
      stepRuns transferA () ⨾ (stepRuns transferA () ⨾ RGAlgebra.idle) := by
    rw [stepRuns_seq_idle']
  rw [run_ofRust_unit', hA]
  unfold mixed2.heap.transfer_twice_spec
  -- The code up to the first call: nothing the specification sees.
  refine (CoupledRef.iSup_const fun x => ?_).mono (run_bind_le _ _) le_rfl
  refine stepRuns_seq_idle_coupledRef hR ?_ ?_ ?_ (idle_seq_stepRuns_seq _ _ _).le
  · rintro ⟨c, _⟩ -
    obtain ⟨F, hF, -⟩ := seg0_eq pa pb c
    exact ⟨_, hF⟩
  · rintro c c' a a' h hc hc'
    obtain ⟨F, hF, -⟩ := seg0_eq pa pb c
    rw [hF, clear_of_free fun k => hc.2.2 k 0] at h
    obtain rfl := (Prod.mk.inj (Result.ok_injective h)).2
    exact hR c a a' hc hc'
  rintro ⟨c, c', -, -, h⟩
  obtain ⟨F, hF, hF0, hF1, hF2, hF3⟩ := seg0_eq pa pb c
  rw [hF] at h
  obtain rfl := (Prod.mk.inj (Result.ok_injective h)).1
  -- The first call: Aeneas's `transfer`.
  refine (CoupledRef.iSup_const fun r => ?_).mono (run_bind_le _ _) le_rfl
  refine stepRuns_seq_coupledRef hR lift_P lift_D (lift_w hab r) fun _ => ?_
  -- The code between the calls: nothing the specification sees.
  refine (CoupledRef.iSup_const fun x => ?_).mono (run_bind_le _ _) le_rfl
  refine stepRuns_seq_idle_coupledRef hR ?_ ?_ ?_ (idle_seq_stepRuns_seq _ _ _).le
  · rintro ⟨c, _⟩ -
    obtain ⟨F', hF', -⟩ := seg1_eq c r hF0 hF1 hF2 hF3
    exact ⟨_, hF'⟩
  · rintro c c' a a' h hc hc'
    obtain ⟨F', hF', -⟩ := seg1_eq c r hF0 hF1 hF2 hF3
    rw [hF', clear_of_free fun k => hc.2.2 k 0] at h
    obtain rfl := (Prod.mk.inj (Result.ok_injective h)).2
    exact hR c a a' hc hc'
  rintro ⟨c, c', -, -, h⟩
  obtain ⟨F', hF', hF0', hF8'⟩ := seg1_eq c r hF0 hF1 hF2 hF3
  rw [hF'] at h
  obtain rfl := (Prod.mk.inj (Result.ok_injective h)).1
  -- The second call.
  refine (CoupledRef.iSup_const fun r => ?_).mono (run_bind_le _ _) le_rfl
  refine stepRuns_seq_coupledRef hR lift_P lift_D (lift_w hab r) fun _ => ?_
  -- The code after it: nothing the specification sees.
  rw [run_ofRust_eq_iSup]
  refine CoupledRef.iSup_const fun s' => ?_
  rw [← SeqAlgebra.seq_nil (stepRuns _ s')]
  refine stepRuns_seq_idle_coupledRef hR ?_ ?_
    (fun _ => CoupledRef.nil.mono le_rfl nil_le_idle) idle_seq_idle.le
  · rintro ⟨c, _⟩ -
    obtain ⟨F'', hF''⟩ := seg2_eq c r hF0' hF8'
    exact ⟨_, hF''⟩
  · rintro c c' a a' h hc hc'
    obtain ⟨F'', hF''⟩ := seg2_eq c r hF0' hF8'
    rw [hF'', clear_of_free fun k => hc.2.2 k 0] at h
    obtain rfl := (Prod.mk.inj (Result.ok_injective h)).2
    exact hR c a a' hc hc'

/-! ### Chained -/

/-- **The unsafe `transfer_twice`, as the heap translation runs it, refines two of Aeneas's
transfers on the pair of values**, through its mixed specification: the program agrees with the
specification step by step (`transfer_twice_refines_spec`), and the specification refines the
transfers (`spec_refines_transfers`). -/
theorem transfer_twice_refines (pa pb : Ptr) (hpa : pa.IsCell) (hpb : pb.IsCell)
    (hab : pa ≠ pb) :
    CoupledRef (Mixed.Cpl pa pb)
      ((mixed2.heap.transfer_twice_prog 0 (args0 pa pb) : Comp (K Mem) Frame).run : K Mem)
      ((ofRust transferA : Comp (K (U32 × U32)) Unit).run ⨾
        (ofRust transferA : Comp (K (U32 × U32)) Unit).run) :=
  CoupledRef.diag_trans (I := Live pa pb)
    (fun _ ⟨ha, hb, hfree⟩ => ⟨⟨_, ha⟩, ⟨_, hb⟩, hfree⟩)
    (transfer_twice_refines_spec pa pb hpa hpb hab) (spec_refines_transfers pa pb hab)

end RGAeneasTest.Heap.Mixed2
