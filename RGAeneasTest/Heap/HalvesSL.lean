import RGAeneasTest.Heap.Halves
import RGAeneasHeap.SL

/-!
# The case study again, by separation logic

`RGAeneasTest/Heap/Halves.lean` proves `incr_halves` by relies and guarantees on lists of cells:
that the second half's cells survive the first call is proved by hand there. Here the same
programs are proved with `RGAeneasHeap.SL`'s specifications, and `rg_vcgen` carries what a call
does not own as its frame.

* Aeneas's `incr_all`, as a contract on a slice's cells, takes the cells holding `xs` to them
  holding `xs.map inc` (`incr_all_owning_sl`), from Aeneas's specification.
* The heap loop of `incr_all` meets the same specification (`incr_all_sl`): `rg_vcgen` with an
  invariant by the rounds left, which holds the next cell apart from the others; what is left is
  joining the cell done to those before it.
* `split_at_mut` splits ownership: from a slice's cells, the two halves' (`split_at_mut_sl`).
* `incr_halves`, its mixed specification (`incr_halves_spec_sl`) and its heap translation
  (`incr_halves_sl`), from the specifications above: each call owns its half, beside the other
  as its frame. What is left is arithmetic, and putting the halves back together.

These are without interference (`⊢ₛ`), where `Halves.lean`'s allow others to change other cells.
-/

open Aeneas Aeneas.Std Result
open RGAlgebra SepAlg SepRG Optics PointedResource closedResource RGAeneas RGAeneas.Heap
open RGAeneasTest.Heap.Halves (inc incr_all_spec)

namespace RGAeneasTest.Heap.HalvesSL

variable {C : Type} [RelyGuaranteeAlgebra C] [Tests C (Set Mem)] [SyncSteps C Mem]

/-! ### The loop of `incr_all` -/

/-- The cells done grow by the one at `i`, incremented. -/
theorem seg_take_succ {p : Ptr} {xs : List U32} {i : ℕ} (h : i < xs.length) :
    seg p ((xs.take (i + 1)).map inc) =
      seg p ((xs.take i).map inc) * (cell (p.at i) ↦ₐ some (.u32 (inc xs[i]!))) := by
  rw [List.take_add_one, List.map_append, seg_append, List.getElem?_eq_getElem h,
    getElem!_pos xs i h]
  simp [Nat.min_eq_left h.le]

/-- **The heap loop of `incr_all` adds one to each cell of the slice**, with any frame: the
cells holding `xs` end holding `xs.map inc`. -/
@[rg_spec]
theorem incr_all_sl (s : Sl) (xs : List U32) :
    ∀ R, ⊢ₛ ⦃(⌜xs.length = s.len.val⌝ * seg s.ptr xs) * R⦄
      (halves.stmt.incr_all_prog s : Comp C Unit) ⦃seg s.ptr (xs.map inc) * R⦄ := by
  intro R
  unfold halves.stmt.incr_all_prog
  rg_vcgen [⟨fun k i => match k with
      | 0 => ⌜i.val = s.len.val ∧ xs.length = s.len.val⌝ * seg s.ptr (xs.map inc)
      | k + 1 => ⌜i.val + k + 1 = s.len.val ∧ xs.length = s.len.val⌝ *
          (seg s.ptr ((xs.take i.val).map inc) * (cell (s.ptr.at i.val) ↦ₐ some (.u32 xs[i.val]!)) *
            seg (s.ptr.at (i.val + 1)) (xs.drop (i.val + 1))),
    fun _ => seg s.ptr (xs.map inc)⟩]
  all_goals try first
    | exact ()
    | (exfalso; simp only [decide_eq_true_eq] at *; omega)
    | exact Nat.lt_succ_self _
    | exact (‹_ ∧ _›).2
    | exact usize_succ_ok (n := s.len.val) (by simp_all) (by scalar_tac)
  case hle.refine_1 => exact xs.length
  case hle.refine_2 =>
    rename_i hl
    have hR : R ≤ stableWand (Set.diagonal Mem) (fun _ : Usize => seg s.ptr (xs.map inc))
        fun _ => seg s.ptr (xs.map inc) * R :=
      le_stableWand (stableFrame_of_subset_diagonal subset_rfl) fun _ => le_rfl
    refine mul_le_mul' (le_of_eq ?_) hR
    cases xs with
    | nil =>
      simp only [List.length_nil, List.map_nil]
      exact (pureA_sep_of (by simp at hl ⊢; omega) _).symm
    | cons x rest =>
      simp only [seg_cons, List.length_cons, UScalar.ofNatCore_val_eq, zero_add, and_self,
        List.take_zero, List.map_nil, seg_nil, Ptr.at_zero, lt_add_iff_pos_left,
        Order.lt_add_one_iff, zero_le, getElem!_pos, List.getElem_cons_zero, emp_sep,
        List.drop_succ_cons, List.drop_zero]
      exact (pureA_sep_of (by simpa using hl) _).symm
  rename_i n hlt hn x w hx u c hc
  obtain ⟨hn, hl⟩ := hn
  obtain ⟨rfl, -⟩ := hx
  obtain ⟨c', hc', hcv⟩ := RGAeneas.ok_of_spec (Usize.add_spec (x := acc) (y := 1#usize)
    (by simp only [UScalar.ofNatCore_val_eq, Order.add_one_le_iff]; scalar_tac))
  rw [hc] at hc'
  obtain rfl := Result.ok_injective hc'
  simp only [UScalar.ofNatCore_val_eq] at hcv
  have hlt' : acc.val < xs.length := by omega
  cases n with
  | zero =>
    have hall : seg s.ptr (xs.map inc) = seg s.ptr ((xs.take (acc.val + 1)).map inc) := by
      rw [List.take_of_length_le (by omega)]
    dsimp only
    rw [pureA_sep_of ⟨by omega, hl⟩, hall, seg_take_succ hlt', List.drop_of_length_le (by omega),
      seg_nil, sep_emp]
    exact le_of_eq (by simp only [inc]; ac_rfl)
  | succ k =>
    dsimp only
    rw [pureA_sep_of ⟨by omega, hl⟩, hcv, seg_take_succ hlt', seg_drop (by omega)]
    exact le_of_eq (by simp only [inc]; ac_rfl)

/-! ### `split_at_mut` and `incr_halves` -/

/-- **`split_at_mut` splits ownership**: from a slice's cells holding `xs`, it returns the two
halves, the first `mid` cells holding the first `mid` values and the rest the rest. -/
@[rg_spec]
theorem split_at_mut_sl (s : Sl) (mid : Usize) (xs : List U32) :
    ∀ R, ⊢ₛ ⦃(⌜mid.val ≤ s.len.val ∧ xs.length = s.len.val⌝ * seg s.ptr xs) * R⦄
      (halves.stmt.split_at_mut_prog s mid : Comp C (Sl × Sl))
      ⦃r, (⨆ n : Usize, ⌜r = (Sl.mk s.ptr mid, Sl.mk (s.ptr.add mid) n)⌝ *
        ⌜n.val = s.len.val - mid.val⌝ *
        (seg s.ptr (xs.take mid.val) * seg (s.ptr.add mid) (xs.drop mid.val))) * R⦄ := by
  intro R
  unfold halves.stmt.split_at_mut_prog
  rg_vcgen
  all_goals first
    | exact ()
    | rfl
    | exact ⟨(), by simp_all [assertB]⟩
    | exact let ⟨n, hn, _⟩ := RGAeneas.ok_of_spec (Usize.sub_spec (by simp_all)); ⟨n, hn⟩
    | (have h' := ‹s.len - mid = ok _›
       obtain ⟨n, hn, hnv, -⟩ := RGAeneas.ok_of_spec (Usize.sub_spec (x := s.len) (y := mid)
          (by simp_all))
       rw [hn] at h'
       obtain rfl := Result.ok_injective h'
       exact hnv)
    | (apply le_of_eq
       conv_lhs => rw [← List.take_append_drop mid.val xs, seg_append]
       rw [List.length_take_of_le (by omega)])

/-- Halving a length. -/
theorem div2_val {n b : Usize} (h : n / 2#usize = ok b) : b.val = n.val / 2 := by
  obtain ⟨z, hz, hzv⟩ := UScalar.div_spec n (y := 2#usize) (by simp)
  rw [hz] at h
  obtain rfl := Result.ok_injective h
  simpa using hzv

/-- The halves, incremented, are the whole incremented. -/
theorem seg_halves (p : Ptr) (xs : List U32) (m : ℕ) (h : m ≤ xs.length) :
    seg (p.at m) ((xs.drop m).map inc) * seg p ((xs.take m).map inc) ≤ seg p (xs.map inc) := by
  conv_rhs => rw [← List.take_append_drop m xs, List.map_append, seg_append]
  rw [List.length_map, List.length_take_of_le h, mul_comm]

/-- What `incr_halves` leaves: the arithmetic of the halves, and putting them back together. -/
macro "halves_vc" : tactic => `(tactic| all_goals first
  | exact ()
  | exact let ⟨z, hz, _⟩ := UScalar.div_spec _ (y := 2#usize) (by simp); ⟨z, hz⟩
  | (have hm := div2_val ‹_ / 2#usize = ok _›
     first
       | (constructor <;> omega)
       | (simp only [List.length_take, List.length_drop]; omega)
       | exact seg_halves _ _ _ (by omega)))

/-- **Aeneas's `incr_all` as a contract on a slice's cells** adds one to each, with any frame. -/
@[rg_spec]
theorem incr_all_owning_sl (h : Sl) (xs : List U32) :
    ∀ R, ⊢ₛ[Set.diagonal Mem, changesOnly h.cells] ⦃(⌜xs.length = h.len.val⌝ * seg h.ptr xs) * R⦄
      (owning h.cells (halves.stmt.incr_all_lift h) : Comp C Unit) ⦃seg h.ptr (xs.map inc) * R⦄ :=
  owning_liftSl_sl h xs (xs.map inc) (fun a ha => by
    obtain ⟨b, hb, hbv⟩ := RGAeneas.ok_of_spec (incr_all_spec a)
    exact ⟨b, hb, by rw [hbv, ha]⟩) (by simp)

/-- **The mixed specification of `incr_halves` adds one to each cell**, by the contracts on
the halves, each beside the other. -/
theorem incr_halves_spec_sl (s : Sl) (xs : List U32) :
    ∀ R, ⊢ₛ ⦃(⌜xs.length = s.len.val⌝ * seg s.ptr xs) * R⦄
      (halves.stmt.incr_halves_spec s : Comp C Unit) ⦃seg s.ptr (xs.map inc) * R⦄ := by
  intro R
  unfold halves.stmt.incr_halves_spec
  rg_vcgen
  halves_vc

/-- **`incr_halves`, one step per statement, adds one to each cell of the slice**, with any
frame: the unsafe split and the two loops, each loop owning its half. -/
theorem incr_halves_sl (s : Sl) (xs : List U32) :
    ∀ R, ⊢ₛ ⦃(⌜xs.length = s.len.val⌝ * seg s.ptr xs) * R⦄
      (halves.stmt.incr_halves_prog s : Comp C Unit) ⦃seg s.ptr (xs.map inc) * R⦄ := by
  intro R
  unfold halves.stmt.incr_halves_prog
  rg_vcgen
  halves_vc

end RGAeneasTest.Heap.HalvesSL
