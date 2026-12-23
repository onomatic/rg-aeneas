import RGAeneasTest.Heap.Unsafe1.Heap
import RGAeneas.Spec

/-!
# Specifications of translated unsafe functions

`rust/unsafe1`: `swap_raw` swaps two `u32`s through raw pointers, and `sum` adds up `n` of them
from a raw pointer, wrapping. `tools/llbc2lean.py` translates both from Charon's output into
functions on memory (`unsafe1.heap`). Their specifications are Aeneas's `WP.spec`s: `swap_raw`
swaps the cells (`swap_raw_spec`), and `sum` returns the sum of the values modulo `2³²`
(`sum_spec`), its loop by induction on the values left (`sum_loop0_spec`).
-/

open Aeneas Aeneas.Std Result RGAeneas.Heap

namespace RGAeneasTest.Heap.Unsafe1

open unsafe1.heap

/-- **Swapping through raw pointers**: from two distinct heap cells holding `x` and `y`, pointed
to by the arguments, `swap_raw` ends with them holding `y` and `x`. -/
theorem swap_raw_spec (m : Mem) (pa pb : Ptr) (hpa : ∀ k, pa ≠ loc k) (hpb : ∀ k, pb ≠ loc k)
    (hab : pa ≠ pb) (x y : U32)
    (h1 : m (loc 1) = some (.ptr pa)) (h2 : m (loc 2) = some (.ptr pb))
    (ha : m pa = some (.u32 x)) (hb : m pb = some (.u32 y)) :
    swap_raw 0 m ⦃ m' => m' pa = some (.u32 y) ∧ m' pb = some (.u32 x) ⦄ := by
  have hpa' := fun k => (hpa k).symm
  have hpb' := fun k => (hpb k).symm
  simp [swap_raw, Mem.read, Mem.write, Mem.live, Mem.dead, Val.toPtr, Function.update_apply, h1, h2,
    ha, hb, hab, Ne.symm hab, hpa, hpb, hpa', hpb']

/-- The loop of `sum`: from index `i`, with the partial sum `s`, it adds the values from `i` to
`n`, wrapping. -/
theorem sum_loop0_spec (a : ℕ) (n : Usize) (v : ℕ → U32) :
    ∀ k (m : Mem) (s i : _), n.val - i.val = k → i.val ≤ n.val →
      m (loc 1) = some (.ptr ⟨.blk a, 0⟩) → m (loc 2) = some (.usize n) →
      m (loc 3) = some (.u32 s) → m (loc 4) = some (.usize i) → (m (loc 14)).isSome →
      (m (loc 0)).isSome → (∀ j < n.val, m ⟨.blk a, j⟩ = some (.u32 (v j))) →
      sum_loop0 0 m ⦃ m' => (m' (loc 0)).isSome ∧ ∃ r : U32, m' (loc 3) = some (.u32 r) ∧
        r.val = (s.val + ∑ j ∈ Finset.Ico i.val n.val, (v j).val) % U32.size ⦄ := by
  intro k
  induction k with
  | zero =>
    intro m s i hk hin h1 h2 h3 h4 h14 h0 hv
    have hi : i.val = n.val := by omega
    rw [sum_loop0]
    simp [Mem.read, Mem.write, Mem.live, Mem.dead, Val.lt, Val.toBool, Function.update_apply,
      h1, h2, h3, h4, hi, h0]
  | succ k ih =>
    intro m s i hk hin h1 h2 h3 h4 h14 h0 hv
    have hlt : i.val < n.val := by omega
    obtain ⟨i1, hi1, hi1v⟩ :=
      RGAeneas.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    obtain ⟨x14, h14'⟩ := Option.isSome_iff_exists.mp h14
    have hi1v' : i1.val = i.val + 1 := by simpa using hi1v
    have hvi := hv i.val hlt
    rw [sum_loop0]
    simp only [Mem.read, Mem.live, ne_eq, loc_inj, Nat.reduceEqDiff, and_true, not_false_eq_true,
      Function.update_of_ne, h4, Mem.write, Function.update_self, Function.update_idem, Val.lt,
      Val.toBool, Mem.dead, OfNat.one_ne_ofNat, Val.ptrAdd, Val.toPtr, Function.update_apply,
      Val.u32WrappingAdd, Val.addPanic, bind_ok, h2, h3, h1, Nat.succ_ne_self, h14', hi1, zero_add,
      blk_ne_loc, ↓reduceIte, hvi, hlt, decide_true]
    refine WP.spec_mono (ih _ (core.num.U32.wrapping_add s (v i.val)) i1 (by omega) (by omega)
      ?_ ?_ ?_ ?_ ?_ (by simp [h0]) ?_) ?_
    · simp [h1]
    · simp [h2]
    · simp
    · simp
    · simp
    · intro j hj
      simp [hv j hj]
    · rintro m' ⟨h0', r, hr, hrv⟩
      refine ⟨h0', r, hr, ?_⟩
      rw [hrv, Finset.sum_eq_sum_Ico_succ_bot hlt, core.num.U32.wrapping_add_val_eq, hi1v',
        U32.size_eq, UScalar.size_U32_eq]
      omega

/-- **Summing through a raw pointer**: with the argument `p` pointing at `n` consecutive cells
holding `v 0, …, v (n - 1)`, `sum` returns their sum, wrapping. -/
theorem sum_spec (a : ℕ) (n : Usize) (v : ℕ → U32) (m : Mem)
    (h1 : m (loc 1) = some (.ptr ⟨.blk a, 0⟩)) (h2 : m (loc 2) = some (.usize n))
    (hv : ∀ j < n.val, m ⟨.blk a, j⟩ = some (.u32 (v j))) :
    sum 0 m ⦃ m' => ∃ r : U32, m' (loc 0) = some (.u32 r) ∧
      r.val = (∑ j ∈ Finset.range n.val, (v j).val) % U32.size ⦄ := by
  unfold sum
  simp only [Mem.write, Mem.live, Function.update_self, Function.update_idem, Mem.read, Mem.dead,
    ne_eq, loc_inj, Nat.reduceEqDiff, and_true, not_false_eq_true, Function.update_of_ne,
    OfNat.zero_ne_ofNat, bind_ok]
  refine WP.spec_bind (sum_loop0_spec a n v n.val _ 0#u32 0#usize (by simp) (by simp)
    (by simp [h1]) (by simp [h2]) (by simp)
    (by simp) (by simp) (by simp) fun j hj => by simp [hv j hj]) ?_
  rintro m' ⟨h0', r, hr, hrv⟩
  obtain ⟨x0, hx0⟩ := Option.isSome_iff_exists.mp h0'
  simp [hr, hx0]
  simpa using hrv

end RGAeneasTest.Heap.Unsafe1
