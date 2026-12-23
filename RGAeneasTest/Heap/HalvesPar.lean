import RGAeneasTest.Heap.HalvesSL

/-!
# The case study, stage 4: the two halves as two threads

`incr_halves` with its two calls of `incr_all` run in parallel (`incr_halves_par`), written on the
Lean side, since the threads are not in the Rust. Each thread owns its half, a slice of memory
(`RGAeneas.Heap.slL`), and relies only on the other leaving it alone.

* The heap loop of `incr_all` owns its segment (`incr_all_own_sl`): under others leaving the
  segment alone and keeping the frame, it changes only the segment, adding one to each cell. From
  the relational linking proof, `incr_all_refines`, which checks each store against the
  guarantee where the index is in bounds, and the contract's specification under that ownership.
* Two loops on separate segments, in parallel (`incr_all_par_sl`), by `sep-rg`'s parallel rule:
  each thread's rely admits the other's guarantee, since their footprints are disjoint.
* `incr_halves_par` adds one to each cell of the slice (`incr_halves_par_sl`), by `rg_vcgen`:
  `split_at_mut` splits ownership, and the two threads take a half each.
-/

open Aeneas Aeneas.Std Result
open RGAlgebra SepAlg SepRG Optics PointedResource closedResource RGAeneas RGAeneas.Heap
open RGAeneasTest.Heap.Halves (inc incr_all_spec incr_all_refines)
open RGAeneasTest.Heap.HalvesSL (div2_val seg_halves)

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
and keeping the frame, it changes only the segment, adding one to each cell. From its refining
the contract (`incr_all_refines`). -/
theorem incr_all_own_sl (h : Sl) (xs : List U32) :
    ∀ R, ⊢ₛ[owning slL h.ptr h.len.val, R] ⦃(⌜xs.length = h.len.val⌝ * seg h.ptr xs) * R⦄
      (halves.stmt.incr_all_prog h : Comp C Unit)
      ⦃(⌜(xs.map inc).length = h.len.val⌝ * seg h.ptr (xs.map inc)) * R⦄ := fun R =>
  (Comp.seqL_mono_right _ (incr_all_refines h)).trans (incr_all_contract_own h xs R)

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
