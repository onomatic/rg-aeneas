import RGAeneasTest.Heap.Halves.Heap

/-!
# A case study: `split_at_mut`, and a loop over each half

```rust
pub fn split_at_mut(s: &mut [u32], mid: usize) -> (&mut [u32], &mut [u32]) {
    let len = s.len();
    let ptr = s.as_mut_ptr();
    assert!(mid <= len);
    unsafe { (slice::from_raw_parts_mut(ptr, mid),
              slice::from_raw_parts_mut(ptr.add(mid), len - mid)) }
}
pub fn incr_all(s: &mut [u32]) { /* a `while` loop adding one to each element, wrapping */ }
pub fn incr_halves(s: &mut [u32]) { /* `split_at_mut`, then `incr_all` on each half */ }
```

Translated one step per statement (`tools/llbc2lean.py --stmt`, `rust/halves`): slices as a first
cell and a length (`RGAeneas.Heap.Sl`), the loop as Lean's `repeat`. In Aeneas's output
(`RGAeneasTest/Heap/Halves/Aeneas.lean`, unchanged) the library functions `split_at_mut` calls are
`axiom`s, so the translator takes Aeneas's translation of `incr_all` only: in the mixed
specification of `incr_halves` (`halves.stmt.incr_halves_spec`), each call of `incr_all` is
Aeneas's `incr_all` as a contract owning the cells of the half it is given
(`RGAeneas.Heap.liftSl`), and `split_at_mut` is its own code.

* Aeneas's `incr_all` adds one to each element (`incr_all_spec`), by Aeneas's loop rule.
* `split_at_mut` returns the two halves, touching no memory (`split_at_mut_spec`).
* Linking: the heap loop of `incr_all` meets Aeneas's `incr_all` as a contract on any slice
  (`incr_all_refines`), so `incr_halves` refines its mixed specification
  (`incr_halves_refines_spec`).
* Using it: the mixed specification meets Aeneas's `incr_all` on the whole slice
  (`incr_halves_meets`), the halves owned in turn.
* Chained (`incr_halves_refines`): the unsafe split and the two loops, one step per statement,
  do what Aeneas's `incr_all` does to the whole slice, under others leaving it alone.
-/

open Aeneas Aeneas.Std Result
open RGAlgebra RGAeneas RGAeneas.Heap

namespace RGAeneasTest.Heap.Halves

variable {C : Type} [RelyGuaranteeAlgebra C] [Tests C (Set Mem)] [SyncSteps C Mem]

/-! ### Aeneas's `incr_all` -/

/-- Adding one, wrapping. -/
def inc (x : U32) : U32 := core.num.U32.wrapping_add x 1#u32

/-- Aeneas's loop from index `i`, the elements before it already incremented, increments the
rest. -/
theorem incr_all_loop_spec (s0 s : Slice U32) (i : Usize) (hl : s.length = s0.length)
    (hi : i.val ≤ s0.length)
    (hs : ∀ j, s.val[j]? = if j < i.val then s0.val[j]?.map inc else s0.val[j]?) :
    halves.incr_all_loop s i ⦃ r => r.val = s0.val.map inc ⦄ := by
  unfold halves.incr_all_loop
  apply loop.spec_decr_nat (fun p : Slice U32 × Usize => s0.length - p.2.val)
    (fun p => p.1.length = s0.length ∧ p.2.val ≤ s0.length ∧
      ∀ j, p.1.val[j]? = if j < p.2.val then s0.val[j]?.map inc else s0.val[j]?)
  · rintro ⟨s1, i1⟩ ⟨h1, h2, h3⟩
    simp only [halves.incr_all_loop.body]
    split
    · step*
      simp only at h1 h2 h3
      have hlt : i1.val < s0.length := by scalar_tac
      subst s1_post
      refine ⟨by simp [h1], by omega, fun j => ?_, by omega⟩
      rw [Slice.set_val_eq, List.getElem?_set, h3 j, i4_post]
      rcases lt_trichotomy j i1.val with hj | rfl | hj
      · simp [hj, hj.ne', Nat.lt_succ_of_lt hj]
      · have h := h3 i1.val
        simp only [lt_irrefl, ↓reduceIte] at h
        rw [List.getElem?_eq_getElem (by simpa [h1] using hlt),
          List.getElem?_eq_getElem hlt] at h
        simp [h1, hlt, i3_post, i2_post, inc, Option.some.inj h]
      · simp [hj.ne, Nat.not_lt_of_gt hj, show ¬ j < i1.val + 1 by omega]
    · simp only at h1 h2 h3
      have hle : s0.length ≤ i1.val := by scalar_tac
      simp only [WP.spec_ok]
      refine List.ext_getElem? fun j => ?_
      rw [h3 j, List.getElem?_map]
      split_ifs with hj
      · rfl
      · simp [List.getElem?_eq_none (show s0.length ≤ j by omega)]
  · exact ⟨hl, hi, hs⟩

/-- **Aeneas's `incr_all` adds one to each element, wrapping**, and always returns. -/
theorem incr_all_spec (s : Slice U32) : halves.incr_all s ⦃ r => r.val = s.val.map inc ⦄ := by
  unfold halves.incr_all
  exact incr_all_loop_spec s s 0#usize rfl (by simp) fun j => by simp

/-! ### `split_at_mut` -/

/-- **`split_at_mut` returns the two halves**: from where `mid ≤ s.len`, whatever others do, it
changes no cell, and returns the slice of the first `mid` elements and the slice of the rest. -/
theorem split_at_mut_spec (s : Sl) (mid : Usize) :
    (halves.stmt.split_at_mut_prog s mid : Comp C (Sl × Sl)) ≤
      Comp.contract (keeps []) (changesOnly []) {_m : Mem | mid.val ≤ s.len.val} fun r =>
        {_x : Mem × Mem | r.1 = Sl.mk s.ptr mid ∧ r.2.ptr = s.ptr.add mid ∧
          r.2.len.val = s.len.val - mid.val} := by
  unfold halves.stmt.split_at_mut_prog exec
  rg_vcgen
  case vc =>
    intro _ hle
    have h := UScalar.sub_equiv s.len mid
    rcases result_cases (s.len - mid) with ⟨z, hz⟩ | ⟨e, hz⟩ | hz <;> rw [hz] at h <;>
      simp at h
    · simp only [hz, hle, check_ok, check_ok', assertB, decide_true, ite_true, ok.injEq]
      grind
    · omega

/-! ### The loop of `incr_all` against Aeneas's -/

/-- The rest of the loop from index `i`: the cells from `i` on incremented, the others kept. -/
def LoopRest (s : Sl) (i : Usize) : Set (Mem × Mem) :=
  {x | ∀ j < s.len.val, (i.val ≤ j → ∀ v, x.1 (s.ptr.at j) = some (.u32 v) →
      x.2 (s.ptr.at j) = some (.u32 (inc v))) ∧ (j < i.val → x.2 (s.ptr.at j) = x.1 (s.ptr.at j))}

theorem usize_succ_ok {b : Usize} {n : ℕ} (h : b.val < n) (hn : n ≤ Usize.max) :
    ∃ c, b + 1#usize = ok c ∧ c.val = b.val + 1 :=
  RGAeneas.ok_of_spec (Usize.add_spec (by simp; omega))

/-- States at bound `k` from index `i`: `i` within the slice, `k` to go, its cells holding
`u32`s. -/
def AtBound (s : Sl) (k : ℕ) (i : Usize) : Set Mem :=
  {m | i.val ≤ s.len.val ∧ k = s.len.val - i.val ∧
    ∀ j < s.len.val, ∃ v, m (s.ptr.at j) = some (.u32 v)}

/-- **The heap translation of `incr_all`, one step per statement, meets Aeneas's `incr_all` as a
contract on the cells of the slice it is given**, for any slice: from where they hold `u32`s,
under others leaving them alone, it changes only them, ending as Aeneas's `incr_all` leaves
them. By `rg_vcgen`, the loop by the specification of its rest (`LoopRest`) and a bound on
what is left (`AtBound`). -/
theorem incr_all_refines (s : Sl) : (halves.stmt.incr_all_prog s : Comp C Unit) ≤
    owning s.cells (halves.stmt.incr_all_lift s) := by
  unfold halves.stmt.incr_all_prog owning exec
  rg_vcgen [((fun i _ => rgt (keeps s.cells) (changesOnly s.cells) (LoopRest s i)), ⟨AtBound s⟩)]
  case step =>
    simp only [mem_keeps_cells, check_ok, check_ok', Sl.index_ok, Set.mem_ofPred_eq, load32_ok,
      load32_ok', store32_ok, store32_ok', SetRel.mem_comp, AtBound, LoopRest,
      Set.mem_iUnion, decide_eq_true_eq, and_imp, forall_exists_index, forall_eq, exists_prop,
      changesOnly, Sl.mem_cells]
    intro m hb hk hm
    have hmax : s.len.val ≤ Usize.max := by scalar_tac
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · obtain ⟨v0, hv0⟩ := hm _ hlt
      refine ⟨fun _ _ => ⟨_, hlt, rfl⟩, ?_⟩
      intro a y1 hy1 _ ha y2 hy2
      subst ha
      refine ⟨fun y hy => ⟨v0, by rw [hy _ hlt, hy2 _ hlt, hy1 _ hlt, hv0]⟩, ?_⟩
      intro v y3 hy3 hv y4 hy4
      have hvv : v = v0 := by
        rw [hy3 _ hlt, hy2 _ hlt, hy1 _ hlt, hv0] at hv
        simpa using hv.symm
      subst hvv
      refine ⟨fun _ _ => ⟨_, hlt, rfl⟩, ?_⟩
      intro a y5 hy5 _ ha y6 hy6
      subst ha
      refine ⟨fun y hy => ⟨_, by rw [hy _ hlt, hy6 _ hlt, hy5 _ hlt, hy4 _ hlt, hy3 _ hlt,
        hy2 _ hlt, hy1 _ hlt, hv0]⟩, fun u => ⟨?_, ?_⟩⟩
      · intro y7 _ x x1 hx1 hx w hw hy8
        subst hx
        obtain ⟨c, hc, hcv⟩ := usize_succ_ok hlt hmax
        refine ⟨fun _ _ => ⟨c, hc⟩, ?_⟩
        intro c' y9 hy9 hc' y10 hy10
        rw [hc] at hc'
        obtain rfl := Result.ok_injective hc'
        have hcells : ∀ j < s.len.val, y10 (s.ptr.at j) =
            if j = b.val then some (.u32 (inc v)) else m (s.ptr.at j) := by
          intro j hj
          rw [hy10 _ hj, hy9 _ hj, hy8 _ hj, Function.update_apply]
          simp only [Ptr.at_inj, inc]
          split_ifs
          · rfl
          · rw [hx1 _ hj, hy6 _ hj, hy5 _ hj, hy4 _ hj, hy3 _ hj, hy2 _ hj, hy1 _ hj]
        refine ⟨⟨s.len.val - c.val, by omega, by omega, rfl, fun j hj => ?_⟩, ?_⟩
        · rw [hcells _ hj]
          split_ifs
          · exact ⟨_, rfl⟩
          · exact hm _ hj
        · intro y _ hrest j hj
          have hr := hrest j hj
          rw [hcells _ hj] at hr
          refine ⟨fun hbj v' hv' => ?_, fun hjb => ?_⟩
          · rcases Nat.lt_or_eq_of_le hbj with hbj | rfl
            · exact hr.1 (by omega) v' (by simpa [show j ≠ b.val by omega] using hv')
            · rw [hv0] at hv'
              obtain rfl : v = v' := by simpa using hv'
              simpa using hr.2 (by omega)
          · simpa [show j ≠ b.val by omega] using hr.2 (by omega)
      · intro y z _ hz w _ p hp
        subst hz
        exact Function.update_of_ne (fun e => hp ⟨_, hlt, e.symm⟩) _ _
    · intro j hj
      exact ⟨fun h => absurd (lt_of_lt_of_le hj (by omega)) (lt_irrefl _), fun _ => by simp⟩
  case vc =>
    intro m hm
    rw [halves.stmt.incr_all_lift, liftSl_ok'] at hm
    obtain ⟨a, b, hal, hah, hab, hbl⟩ := hm
    obtain ⟨b', hb', hbv⟩ := RGAeneas.ok_of_spec (incr_all_spec a)
    rw [hab] at hb'
    obtain rfl := Result.ok_injective hb'
    refine ⟨Set.mem_iUnion.mpr ⟨s.len.val, by simp, by simp, fun j hj => ⟨_, hah j (by omega)⟩⟩,
      fun y ⟨_, hrest⟩ => ?_⟩
    rw [halves.stmt.incr_all_lift, exists_liftSl_ok]
    refine ⟨a, b, hal, hah, hab, hbl, ?_⟩
    simp only [Sl.mem_cells]
    rintro _ ⟨j, hj, rfl⟩
    simp only [writeN_at, show j < (↑b : List U32).length by omega, ↓reduceDIte]
    have := (hrest j hj).1 (by simp) _ (hah j (by omega))
    simp only at this
    simp [this, hbv]


theorem keeps_anti {ps qs : List Ptr} (h : ∀ p ∈ ps, p ∈ qs) : keeps qs ⊆ keeps ps :=
  fun _ hx p hp => hx p (h p hp)

theorem changesOnly_mono {ps qs : List Ptr} (h : ∀ p ∈ ps, p ∈ qs) :
    changesOnly ps ⊆ changesOnly qs :=
  fun _ hx p hp => hx p fun h' => hp (h p h')

theorem relRTC_keeps_changesOnly {ps qs : List Ptr} {a b : Mem}
    (hx : (a, b) ∈ relRTC (keeps qs ∪ changesOnly ps)) {p : Ptr} (hq : p ∈ qs) (hp : p ∉ ps) :
    b p = a p := by
  change Relation.ReflTransGen _ a b at hx
  induction hx with
  | refl => rfl
  | tail _ hstep ih =>
    rcases hstep with h | h
    · exact (h p hq).trans ih
    · exact (h p hp).trans ih

/-! ### `incr_halves` -/

/-- A `u32` incremented, wrapping; another value kept. -/
def incVal : Val → Val
  | .u32 v => .u32 (inc v)
  | v => v

/-- Memory with the `u32`s in a slice's cells incremented. -/
noncomputable def incAt (m : Mem) (h : Sl) : Mem := by
  classical exact fun q => if q ∈ h.cells then (m q).map incVal else m q

/-- Writing back what Aeneas's `incr_all` returns increments the cells. -/
theorem writeN_incAt {h : Sl} {m : Mem} {a b : Slice U32} (hal : a.val.length = h.len.val)
    (hah : m.HoldsN h.ptr a.val) (hab : halves.incr_all a = ok b) :
    m.writeN h.ptr b.val = incAt m h := by
  obtain ⟨b', hb', hbv⟩ := RGAeneas.ok_of_spec (incr_all_spec a)
  rw [hab] at hb'
  obtain rfl := Result.ok_injective hb'
  funext q
  by_cases hq : q ∈ h.cells
  · obtain ⟨j, hj, rfl⟩ := Sl.mem_cells.mp hq
    simp only [writeN_at, incAt, hq, ↓reduceIte, hah j (by omega)]
    simp [hbv, incVal, show j < a.val.length by omega]
  · simp only [incAt, hq, ↓reduceIte]
    rw [writeN_of_ne]
    intro i hi e
    exact hq (Sl.mem_cells.mpr ⟨i, by simp [hbv] at hi; omega, e⟩)

/-- Aeneas's `incr_all` on a slice returns where its cells hold `u32`s. -/
theorem incr_all_lift_ok' {h : Sl} {m : Mem} :
    (∃ y, halves.stmt.incr_all_lift h m = ok y) ↔
      ∀ j < h.len.val, ∃ v, m (h.ptr.at j) = some (.u32 v) := by
  rw [halves.stmt.incr_all_lift, liftSl_ok']
  constructor
  · rintro ⟨a, b, hal, hah, -, -⟩ j hj
    exact ⟨_, hah j (by omega)⟩
  · intro hm
    choose f hf using hm
    let l := List.ofFn fun j : Fin h.len.val => f j j.2
    have hl : l.length ≤ Usize.max := by simp only [l, List.length_ofFn]; scalar_tac
    obtain ⟨b, hb, hbv⟩ := RGAeneas.ok_of_spec (incr_all_spec (Slice.from l hl))
    refine ⟨Slice.from l hl, b, by simp [l], fun j hj => ?_, hb, by simp [hbv]⟩
    simp only [Slice.from_val, l, List.getElem_ofFn]
    exact hf j (by simpa [l] using hj)

/-- Where it returns, it increments the cells. -/
theorem exists_incr_all_lift_ok {h : Sl} {m : Mem} {P : Mem → Prop} :
    (∃ m', halves.stmt.incr_all_lift h m = ok ((), m') ∧ P m') ↔
      (∀ j < h.len.val, ∃ v, m (h.ptr.at j) = some (.u32 v)) ∧ P (incAt m h) := by
  constructor
  · rintro ⟨m', hm', hP⟩
    rw [halves.stmt.incr_all_lift, liftSl_ok] at hm'
    obtain ⟨a, b, hal, hah, hab, -, rfl⟩ := hm'
    exact ⟨fun j hj => ⟨_, hah j (by omega)⟩, by rwa [← writeN_incAt hal hah hab]⟩
  · rintro ⟨hm, hP⟩
    obtain ⟨⟨⟨⟩, m'⟩, hm'⟩ := incr_all_lift_ok'.mpr hm
    refine ⟨m', hm', ?_⟩
    rw [halves.stmt.incr_all_lift, liftSl_ok] at hm'
    obtain ⟨a, b, hal, hah, hab, -, rfl⟩ := hm'
    rwa [writeN_incAt hal hah hab]

/-- **`incr_halves` refines its mixed specification**: each call of `incr_all` meets Aeneas's
`incr_all` as a contract (`incr_all_refines`), for any slice. -/
theorem incr_halves_refines_spec (s : Sl) :
    (halves.stmt.incr_halves_prog s : Comp C Unit) ≤ halves.stmt.incr_halves_spec s := by
  unfold halves.stmt.incr_halves_prog halves.stmt.incr_halves_spec
  exact Comp.bind_mono le_rfl fun _ => Comp.bind_mono le_rfl fun _ =>
    Comp.bind_mono (incr_all_refines _) fun _ => Comp.bind_mono (incr_all_refines _) fun _ => le_rfl

/-- **The mixed specification of `incr_halves` meets Aeneas's `incr_all` on the whole slice**:
`split_at_mut`'s own code gives two halves of the slice's cells, each call owns its half, and
what one call does not touch the other keeps. By `rg_vcgen`, whose contract leaves ask their
rely and guarantee to fit only for the halves the program computes. -/
theorem incr_halves_meets (s : Sl) :
    (halves.stmt.incr_halves_spec s : Comp C Unit) ≤
      owning s.cells (halves.stmt.incr_all_lift s) := by
  unfold halves.stmt.incr_halves_spec halves.stmt.split_at_mut_prog owning exec
  rg_vcgen
  case vc =>
    intro s1 hs1
    rw [incr_all_lift_ok'] at hs1
    obtain ⟨z, hz, hzv⟩ := UScalar.div_spec s.len (y := 2#usize) (by simp)
    have hzle : z.val ≤ s.len.val := by rw [hzv]; exact Nat.div_le_self _ _
    obtain ⟨n, hn, hnv, -⟩ := RGAeneas.ok_of_spec (Usize.sub_spec hzle)
    refine ⟨fun y _ => ⟨_, check_ok.mpr ⟨rfl, hz⟩⟩, ?_⟩
    intro a y hy y1 h1 y2 hy2
    obtain ⟨rfl, ha⟩ := check_ok.mp h1
    rw [hz] at ha
    obtain rfl := Result.ok_injective ha
    refine ⟨fun y3 _ => ⟨((), y3), check_ok.mpr ⟨rfl, by simp [assertB, hzle]⟩⟩, ?_⟩
    intro u y3 hy3 y4 h4 y5 hy5
    obtain ⟨rfl, -⟩ := check_ok.mp h4
    refine ⟨fun y6 _ => ⟨_, check_ok.mpr ⟨rfl, hn⟩⟩, ?_⟩
    intro c y6 hy6 y7 h7 y8 hy8
    obtain ⟨rfl, hc⟩ := check_ok.mp h7
    rw [hn] at hc
    obtain rfl := Result.ok_injective hc
    simp only [mem_keeps_cells] at hy hy2 hy3 hy5 hy6 hy8
    have hy8s : ∀ j < s.len.val, y8 (s.ptr.at j) = s1 (s.ptr.at j) := fun j hj => by
      rw [hy8 j hj, hy6 j hj, hy5 j hj, hy3 j hj, hy2 j hj, hy j hj]
    have hm1 : ∀ q, q ∈ (Sl.mk s.ptr z).cells ↔ ∃ j < z.val, s.ptr.at j = q := fun _ => Sl.mem_cells
    have hm2 : ∀ q, q ∈ (Sl.mk (s.ptr.add z) n).cells ↔
        ∃ j, z.val ≤ j ∧ j < s.len.val ∧ s.ptr.at j = q := fun q => by
      simp only [Sl.mem_cells, Ptr.add_eq_at, Ptr.at_at]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨z.val + i, by omega, by omega, rfl⟩
      · rintro ⟨j, hj, hj', rfl⟩
        exact ⟨j - z.val, by omega, by rw [Nat.add_sub_cancel' hj]⟩
    have hsub1 : ∀ p ∈ (Sl.mk s.ptr z).cells, p ∈ s.cells := fun p hp => by
      obtain ⟨j, hj, rfl⟩ := (hm1 p).mp hp
      exact Sl.mem_cells.mpr ⟨j, by omega, rfl⟩
    have hsub2 : ∀ p ∈ (Sl.mk (s.ptr.add z) n).cells, p ∈ s.cells := fun p hp => by
      obtain ⟨j, -, hj, rfl⟩ := (hm2 p).mp hp
      exact Sl.mem_cells.mpr ⟨j, hj, rfl⟩
    have hn1 : ∀ j, z.val ≤ j → s.ptr.at j ∉ (Sl.mk s.ptr z).cells := fun j hj h => by
      obtain ⟨i, hi, e⟩ := (hm1 _).mp h
      rw [Ptr.at_inj] at e
      omega
    have hn2 : ∀ j, j < z.val → s.ptr.at j ∉ (Sl.mk (s.ptr.add z) n).cells := fun j hj h => by
      obtain ⟨i, hi, -, e⟩ := (hm2 _).mp h
      rw [Ptr.at_inj] at e
      omega
    refine ⟨⟨⟨keeps_anti hsub1, changesOnly_mono hsub1⟩, incr_all_lift_ok'.mpr fun j hj => ?_⟩, ?_⟩
    · rw [hy8s j (by simp at hj; omega)]
      exact hs1 j (by simp at hj; omega)
    rintro ⟨⟩ y9 ⟨hrt1, hpost1⟩
    rw [exists_incr_all_lift_ok] at hpost1
    obtain ⟨-, hpost1⟩ := hpost1
    have hy9 : ∀ j, z.val ≤ j → j < s.len.val → y9 (s.ptr.at j) = s1 (s.ptr.at j) :=
      fun j hj hj' =>
      (relRTC_keeps_changesOnly hrt1 (Sl.mem_cells.mpr ⟨j, hj', rfl⟩) (hn1 j hj)).trans
        (hy8s j hj')
    refine ⟨⟨⟨keeps_anti hsub2, changesOnly_mono hsub2⟩, incr_all_lift_ok'.mpr fun i hi => ?_⟩, ?_⟩
    · simp only [Ptr.add_eq_at, Ptr.at_at] at hi ⊢
      rw [hy9 _ (by omega) (by omega)]
      exact hs1 _ (by omega)
    rintro ⟨⟩ y10 ⟨hrt2, hpost2⟩
    rw [exists_incr_all_lift_ok] at hpost2
    obtain ⟨-, hpost2⟩ := hpost2
    rw [exists_incr_all_lift_ok]
    refine ⟨hs1, fun p hp => ?_⟩
    obtain ⟨j, hj, rfl⟩ := Sl.mem_cells.mp hp
    simp only [incAt, hp, ↓reduceIte]
    by_cases hjz : j < z.val
    · have hp1 : s.ptr.at j ∈ (Sl.mk s.ptr z).cells := (hm1 _).mpr ⟨j, hjz, rfl⟩
      rw [relRTC_keeps_changesOnly hrt2 hp (hn2 j hjz), hpost1 _ hp1]
      simp only [incAt, hp1, ↓reduceIte, hy8s j hj]
    · have hp2 : s.ptr.at j ∈ (Sl.mk (s.ptr.add z) n).cells :=
        (hm2 _).mpr ⟨j, by omega, hj, rfl⟩
      rw [hpost2 _ hp2]
      simp only [incAt, hp2, ↓reduceIte, hy9 j (by omega) hj]

/-- **The unsafe `split_at_mut` and the two loops, one step per statement, do what Aeneas's
`incr_all` does to the whole slice**: from where its cells hold `u32`s, under others leaving them
alone, `incr_halves` changes only them, adding one to each. -/
theorem incr_halves_refines (s : Sl) :
    (halves.stmt.incr_halves_prog s : Comp C Unit) ≤
      owning s.cells (halves.stmt.incr_all_lift s) :=
  (incr_halves_refines_spec s).trans (incr_halves_meets s)

end RGAeneasTest.Heap.Halves
