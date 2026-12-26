import RGAeneasTest.Heap.HalvesSL

/-!
# The case study, stage 4: the two halves as two threads

`incr_halves` with its two calls of `incr_all` run in parallel (`incr_halves_par`), written on the
Lean side, since the threads are not in the Rust. Each thread owns its half, a slice of memory
(`RGAeneas.Heap.slL`), and relies only on the other leaving it alone.

* The heap loop of `incr_all` owns its segment (`incr_all_own_sl`): under others leaving the
  segment alone and keeping the frame, it changes only the segment, adding one to each cell. By
  `rg_vcgen`, as the loop without interference (`incr_all_sl`): each load and store relies on
  others fixing its cell and moves only that cell, which fit the segment's owner where the index
  is in bounds, and are shown there. Aeneas's translation, as a contract owning the segment,
  meets the same specification (`incr_all_contract_own`).
* Two loops on separate segments, in parallel (`incr_all_par_sl`), by `sep-rg`'s parallel rule:
  each thread's rely admits the other's guarantee, since their footprints are disjoint.
* `incr_halves_par` adds one to each cell of the slice (`incr_halves_par_sl`), by `rg_vcgen`:
  `split_at_mut` splits ownership, and the two threads take a half each.
-/

open Aeneas Aeneas.Std Result
open RGAlgebra SepAlg SepRG Optics PointedResource closedResource RGAeneas RGAeneas.Heap
open RGAeneasTest.Heap.Halves (inc incr_all_spec)
open RGAeneasTest.Heap.HalvesSL (div2_val seg_halves seg_take_succ)

namespace RGAeneasTest.Heap.HalvesPar

variable {C : Type} [RelyGuaranteeAlgebra C] [Tests C (Set Mem)] [SyncSteps C Mem]

/-- Aeneas's `incr_all`, as a contract owning a segment, under others leaving it alone. -/
theorem incr_all_contract_own (h : Sl) (xs : List U32) :
    ∀ R, ⊢ₛ[owning slL h.ptr h.len.val, R] ⦃(⌜xs.length = h.len.val⌝ * seg h.ptr xs) * R⦄
      (owning h.cells (halves.stmt.incr_all_lift h) : Comp C Unit)
      ⦃(⌜(xs.map inc).length = h.len.val⌝ * seg h.ptr (xs.map inc)) * R⦄ :=
  owning_liftSl_own h xs (xs.map inc) (fun a ha => by
    obtain ⟨b, hb, hbv⟩ := RGAeneas.ok_of_spec (incr_all_spec a)
    exact ⟨b, hb, by rw [hbv, ha]⟩) (by simp)

/-- **The heap loop of `incr_all`, owning its segment**: under others leaving the segment alone
and keeping the frame, it changes only the segment, adding one to each cell. As `incr_all_sl`,
with the loads and stores of cells in bounds fitting the segment's owner. -/
theorem incr_all_own_sl (s : Sl) (xs : List U32) :
    ∀ R, ⊢ₛ[owning slL s.ptr s.len.val, R] ⦃(⌜xs.length = s.len.val⌝ * seg s.ptr xs) * R⦄
      (halves.stmt.incr_all_prog s : Comp C Unit)
      ⦃(⌜(xs.map inc).length = s.len.val⌝ * seg s.ptr (xs.map inc)) * R⦄ := by
  intro R
  unfold halves.stmt.incr_all_prog
  rg_vcgen [⟨fun k i => match k with
      | 0 => ⌜i.val = s.len.val ∧ xs.length = s.len.val⌝ * seg s.ptr (xs.map inc)
      | k + 1 => ⌜i.val + k + 1 = s.len.val ∧ xs.length = s.len.val⌝ *
          (seg s.ptr ((xs.take i.val).map inc) * (cell (s.ptr.at i.val) ↦ₐ some (.u32 xs[i.val]!)) *
            seg (s.ptr.at (i.val + 1)) (xs.drop (i.val + 1))),
    fun _ => ⌜(xs.map inc).length = s.len.val⌝ * seg s.ptr (xs.map inc)⟩]
  all_goals try first
    | exact ()
    | (exfalso; simp only [decide_eq_true_eq] at *; omega)
    | (simp only [List.length_map]; omega)
    | exact Nat.lt_succ_self _
    | exact (‹_ ∧ _›).2
    | exact usize_succ_ok (n := s.len.val) (by simp_all) (by scalar_tac)
  case hle.refine_1 => exact xs.length
  case hle.refine_2 =>
    rename_i hl
    refine mul_le_mul' (le_of_eq ?_) (le_stableWand stableFrame_frameRely fun _ => le_rfl)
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

/-- `incr_all` on two slices at once, as two threads. -/
noncomputable def incrBoth (a b : Sl) : Comp C (Unit × Unit) :=
  Comp.par (halves.stmt.incr_all_prog a) (halves.stmt.incr_all_prog b)

/-- **Two loops in parallel, each owning its segment**: from two separate segments, with any frame,
running `incr_all` on both at once adds one to each cell of each. -/
@[rg_spec]
theorem incr_all_par_sl [InfiniteSync C Mem] (a b : Sl) (xa xb : List U32) :
    ∀ R, ⊢ₛ ⦃(⌜xa.length = a.len.val⌝ * seg a.ptr xa) *
        (⌜xb.length = b.len.val⌝ * seg b.ptr xb) * R⦄
      (incrBoth a b : Comp C (Unit × Unit))
      ⦃((⌜(xa.map inc).length = a.len.val⌝ * seg a.ptr (xa.map inc)) *
        (⌜(xb.map inc).length = b.len.val⌝ * seg b.ptr (xb.map inc))) * R⦄ := by
  intro R
  unfold incrBoth
  have h := rgTriple_par_sep (r := Set.diagonal Mem) (g := Set.univ)
    (incr_all_own_sl (C := C) a xa ⊤) (incr_all_own_sl (C := C) b xb ⊤)
    (footprint_seg _ _ _) (footprint_seg _ _ _)
    (fun _ => footprint_seg _ _ _) (fun _ => footprint_seg _ _ _) (fun _ => idem_seg _ _ _)
    (fun _ => idem_seg _ _ _) (movesWithin_lensMoves _ _) (movesWithin_lensMoves _ _)
    (fun hD => by
      rw [frameRely_top]
      exact Set.union_subset (fun x (hx : x.1 = x.2) => congrArg _ hx.symm)
        ((movesWithin_outside (movesWithin_lensMoves _ _) hD).trans
          (outside_basis_subset_lensFixed _)))
    (fun hD => by
      rw [frameRely_top]
      exact Set.union_subset (fun x (hx : x.1 = x.2) => congrArg _ hx.symm)
        ((movesWithin_outside' (movesWithin_lensMoves _ _) hD).trans
          (outside_basis_subset_lensFixed _)))
    (Set.subset_univ _) R
  rwa [frameRely_of_subset_diagonal subset_rfl] at h

/-- `incr_halves` with its two calls run as threads, written on the Lean side: the threads are not
in the Rust. -/
noncomputable def incr_halves_par (s : Sl) : Comp C Unit := do
  let mid ← exec (check (s.len / 2#usize))
  let hs ← halves.stmt.split_at_mut_prog s mid
  let _ ← incrBoth hs.1 hs.2
  pure ()

/-- **`incr_halves` with its halves as two threads adds one to each cell of the slice**, with any
frame: the unsafe split, then the two loops at once, each owning its half. -/
theorem incr_halves_par_sl [InfiniteSync C Mem] (s : Sl) (xs : List U32) :
    ∀ R, ⊢ₛ ⦃(⌜xs.length = s.len.val⌝ * seg s.ptr xs) * R⦄ (incr_halves_par s : Comp C Unit)
      ⦃seg s.ptr (xs.map inc) * R⦄ := by
  intro R
  unfold incr_halves_par
  rg_vcgen
  all_goals first
    | exact ()
    | exact let ⟨z, hz, _⟩ := UScalar.div_spec _ (y := 2#usize) (by simp); ⟨z, hz⟩
    | (have hm := div2_val ‹_ / 2#usize = ok _›
       first
         | (constructor <;> omega)
         | (simp only [List.length_take, List.length_drop]; omega)
         | exact (mul_comm _ _).le.trans
             (seg_halves _ _ _ (by omega)))

end RGAeneasTest.Heap.HalvesPar
