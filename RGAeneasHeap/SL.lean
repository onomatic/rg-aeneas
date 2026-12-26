import RGAeneasHeap.Stmt
import RGAeneas.SL

/-!
# One step per statement, by separation logic

The statements of `RGAeneasHeap.Stmt` with their separation-logic specifications, so that
`rg_vcgen` proves programs translated one step per statement by the frame rule: what a step does
not own, it keeps, and nobody says so.

A cell is a lens on memory (`cell p`), and a statement touching memory is Aeneas-style code on
its cell (`load32_eq`, `store32_eq`), so `RGAeneas.ofRustAt_sl` gives its small axiom
(`load32_sl`, `store32_sl`); arithmetic that may panic touches nothing (`check_sl`), and
indexing a slice returns the cell's address (`index_sl`). A segment of cells holding `u32`s is
the separating conjunction of their points-to (`seg`), split and joined along the list
(`seg_append`). Aeneas's code on a slice, as a contract owning its cells, has the specification
its own does on their values, framed (`owning_liftSl_sl`).

The statements' specifications rely on the environment keeping their own cells. A segment is
also a slice of memory, one lens (`seg_eq_slice`), so a thread can own it: Aeneas's code on a
slice has its specification under others leaving the segment alone too (`owning_liftSl_own`),
and threads on separate segments compose by `sep-rg`'s parallel rule (`footprint_seg`,
`idem_seg`). A thread owning a segment loads and stores its cells by their own specifications,
which fit the owner where the cell is in bounds (`slL_fixes_cell`, `cell_moves_slL`,
`local_seg`), shown where the call is made.
-/

open Aeneas Aeneas.Std Result
open RGAlgebra SepAlg SepRG Optics PointedResource closedResource RGAeneas

namespace RGAeneas.Heap

variable {C : Type} [RelyGuaranteeAlgebra C] [Tests C (Set Mem)] [SyncSteps C Mem]

/-- The whole memory. -/
abbrev mem : LawfulLens Mem Mem := idLens Mem

/-- The cell at `p`. -/
abbrev cell (p : Ptr) : LawfulLens Mem (Option Val) := lensComp mem (funLens p)

@[simp] theorem cell_get (p : Ptr) (m : Mem) : (cell p).get m = m p := rfl

@[simp] theorem cell_set (p : Ptr) (m : Mem) (v : Option Val) :
    (cell p).set m v = Function.update m p v := rfl

/-- A statement that never runs forever is Aeneas-style code as a step. -/
theorem exec_eq_ofRust {β : Type} (f : Mem → Result (β × Mem)) (h : ∀ m, f m ≠ Result.div) :
    (exec f : Comp C β) = ofRust f := by
  have hd : divSet f = (⊥ : Set Mem) := by
    ext m
    simp [divSet, h m]
  unfold exec Comp.atomicRelAssert ofRust
  simp only [hd, test_bot, magic_seq, sup_bot_eq,
    show okSet f ∪ (⊥ : Set Mem) = okSet f from Set.union_empty _]
  rfl

/-- Reading a `u32`, as code on the cell. -/
def loadV (v : Option Val) : Result (U32 × Option Val) :=
  match v with
  | some (.u32 x) => ok (x, v)
  | _ => fail .undef

/-- Writing a `u32` into a live cell, as code on the cell. -/
def storeV (x : U32) (v : Option Val) : Result (Unit × Option Val) :=
  match v with
  | some _ => ok ((), some (.u32 x))
  | none => fail .undef

/-- `*p`, as code on the cell. -/
theorem load32_eq (p : Ptr) : load32 p = onLens (cell p) loadV := by
  funext m
  simp only [load32, onLens, Mem.read]
  simp only [cell_get, cell_set]
  rcases h : m p with _ | v
  · simp [loadV]
  · cases v <;> simp [loadV, Val.toU32, h]

/-- `*p = x`, as code on the cell. -/
theorem store32_eq (p : Ptr) (x : U32) : store32 p x = onLens (cell p) (storeV x) := by
  funext m
  simp only [store32, onLens, Mem.write]
  simp only [cell_get, cell_set]
  rcases m p with _ | v <;> simp [storeV]

theorem load32_ne_div (p : Ptr) (m : Mem) : load32 p m ≠ Result.div := by
  rw [load32_eq]
  unfold onLens loadV
  split <;> simp

theorem store32_ne_div (p : Ptr) (x : U32) (m : Mem) : store32 p x m ≠ Result.div := by
  rw [store32_eq]
  unfold onLens storeV
  split <;> simp

/-- **Reading a cell**: it holds `v`, and the value read is `v`. -/
@[rg_spec]
theorem load32_sl (p : Ptr) (v : U32) :
    ∀ R, ⊢ₛ[owning cell p, R] ⦃(cell p ↦ₐ some (.u32 v)) * R⦄ (exec (load32 p) : Comp C U32)
      ⦃x, (⨆ w, ⌜x = v ∧ w = some (.u32 v)⌝ * (cell p ↦ₐ w)) * R⦄ := by
  rw [exec_eq_ofRust _ (load32_ne_div p), load32_eq]
  exact ofRustAt_sl (C := C) (l := cell p) (f := loadV) (v := some (.u32 v))
    (Q := fun x w => x = v ∧ w = some (.u32 v)) (by simp [loadV])

/-- **Writing a live cell**: it then holds `x`. -/
@[rg_spec]
theorem store32_sl (p : Ptr) (w₀ : Val) (x : U32) :
    ∀ R, ⊢ₛ[owning cell p, R] ⦃(cell p ↦ₐ some w₀) * R⦄ (exec (store32 p x) : Comp C Unit)
      ⦃(⨆ w, ⌜w = some (.u32 x)⌝ * (cell p ↦ₐ w)) * R⦄ := by
  rw [exec_eq_ofRust _ (store32_ne_div p x), store32_eq]
  exact ofRustAt_sl (C := C) (l := cell p) (f := storeV x) (v := some w₀)
    (Q := fun _ w => w = some (.u32 x)) (by simp [storeV])

/-- **Arithmetic that may panic**: where it returns, the value returned; it touches nothing. -/
@[rg_spec]
theorem check_sl {β : Type} [Nonempty β] (r : Result β) :
    ∀ R, ⊢ₛ[frameRely Set.univ R, Set.diagonal Mem] ⦃⌜∃ b, r = ok b⌝ * R⦄
      (exec (check r) : Comp C β) ⦃b, ⌜r = ok b⌝ * R⦄ := by
  intro R
  by_cases hr : r = Result.div
  · subst hr
    refine Comp.RGTriple.of_empty.conseq (fun s hs => ?_) fun _ => subset_rfl
    obtain ⟨⟨b, hb⟩, -⟩ := mem_embed_pureA_sep hs
    simp at hb
  have hnd : ∀ m, check r m ≠ Result.div := fun m => by
    rcases result_cases r with ⟨c, rfl⟩ | ⟨e, rfl⟩ | rfl <;> simp_all [check]
  rw [exec_eq_ofRust _ hnd]
  refine ofRust_rgTriple subset_rfl (fun s b s' h => ?_)
    (stable_of_frame stableFrame_frameRely rfl (local_pureA _))
    (fun b => stable_of_frame stableFrame_frameRely rfl (local_pureA _)) fun s hs => ?_
  · obtain ⟨rfl, -⟩ := check_ok.mp h
    rfl
  · obtain ⟨⟨b, hb⟩, hs⟩ := mem_embed_pureA_sep hs
    rw [show check r s = ok (b, s) from check_ok.mpr ⟨rfl, hb⟩, WP.spec_ok]
    simpa only [pureA_sep_of hb] using hs

/-- **`&s[i]`**: within the slice, the address of its cell. -/
@[rg_spec]
theorem index_sl (s : Sl) (i : Usize) :
    ∀ R, ⊢ₛ[frameRely Set.univ R, Set.diagonal Mem] ⦃⌜i.val < s.len.val⌝ * R⦄
      (exec (check (s.index i)) : Comp C Ptr) ⦃p, ⌜p = s.ptr.at i.val⌝ * R⦄ := by
  intro R
  refine (check_sl (s.index i) R).conseq (fun x hx => ?_) fun p x hx => ?_
  · obtain ⟨h, hx⟩ := mem_embed_pureA_sep hx
    rwa [pureA_sep_of (Sl.index_ok'.mpr h)]
  · obtain ⟨h, hx⟩ := mem_embed_pureA_sep hx
    rwa [pureA_sep_of (Sl.index_ok.mp h).2]

/-- The cells from `p` hold the `u32`s `xs`. -/
noncomputable def seg : Ptr → List U32 → Assertion (closedResource Mem)
  | _, [] => emp
  | p, x :: xs => (cell p ↦ₐ some (.u32 x)) * seg (p.at 1) xs

@[simp] theorem seg_nil (p : Ptr) : seg p [] = emp := rfl

@[simp] theorem seg_cons (p : Ptr) (x : U32) (xs : List U32) :
    seg p (x :: xs) = (cell p ↦ₐ some (.u32 x)) * seg (p.at 1) xs := rfl

/-- A segment is its first part beside the rest. -/
theorem seg_append (p : Ptr) (a b : List U32) :
    seg p (a ++ b) = seg p a * seg (p.at a.length) b := by
  induction a generalizing p with
  | nil => simp [Ptr.at_zero]
  | cons x a ih =>
    simp only [List.cons_append, seg_cons, ih, Ptr.at_at, List.length_cons, mul_assoc]
    rw [Nat.add_comm]

/-- The cells from `p.at i` on: the one at `i`, then the rest. -/
theorem seg_drop {p : Ptr} {xs : List U32} {i : ℕ} (h : i < xs.length) :
    seg (p.at i) (xs.drop i) =
      (cell (p.at i) ↦ₐ some (.u32 xs[i]!)) * seg (p.at (i + 1)) (xs.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons h, seg_cons, Ptr.at_at, getElem!_pos xs i h]

/-- `i + 1` below a bound on `usize`s returns. -/
theorem usize_succ_ok {b : Usize} {n : ℕ} (h : b.val < n) (hn : n ≤ Usize.max) :
    ∃ c, b + 1#usize = ok c :=
  let ⟨c, hc, _⟩ := RGAeneas.ok_of_spec (Usize.add_spec (x := b) (y := 1#usize) (by simp; omega))
  ⟨c, hc⟩

/-! ### Segments and memory -/

/-- Where a segment holds, its cells hold the values. -/
theorem seg_holds {p : Ptr} {xs : List U32} {F : Assertion (closedResource Mem)} {s : Mem}
    (hs : s ∈ embed (seg p xs * F)) : s.HoldsN p xs := by
  induction xs generalizing p F with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    rw [seg_cons, mul_assoc] at hs
    have h0 : s p = some (.u32 x) := get_of_focus rfl hs
    rw [mul_left_comm] at hs
    have := ih hs
    rintro (_ | i) hi
    · simpa using h0
    · simpa [Ptr.at_at, Nat.add_comm] using this i (by simpa using hi)

/-- Writing new values into a segment's cells, and nothing else, keeps the frame. -/
theorem seg_write {p : Ptr} {xs ys : List U32} {F : Assertion (closedResource Mem)} {s y : Mem}
    (hs : s ∈ embed (seg p xs * F)) (hl : ys.length = xs.length) (hy : y.HoldsN p ys)
    (hout : ∀ q, (∀ i < xs.length, p.at i ≠ q) → y q = s q) : y ∈ embed (seg p ys * F) := by
  induction xs generalizing p ys F s with
  | nil =>
    cases ys with
    | nil =>
      have : y = s := funext fun q => hout q fun i hi => absurd hi (by simp)
      simpa [this] using hs
    | cons => simp at hl
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y0 ys =>
      rw [seg_cons, mul_assoc] at hs
      have hs1 := lensWrite_subset_slRel (cell p) (fun _ => some (.u32 y0)) (some (.u32 x))
        (show (s, (cell p).set s (some (.u32 y0))) ∈ lensWrite (cell p) _ from rfl) _ hs
      rw [mul_left_comm] at hs1
      rw [seg_cons, mul_assoc, mul_left_comm]
      refine ih hs1 (by simpa using hl) (fun i hi => ?_) fun q hq => ?_
      · have h1 := hy (i + 1) (by simpa using hi)
        rw [List.getElem_cons_succ] at h1
        simpa [Ptr.at_at, Nat.add_comm] using h1
      · by_cases hqp : q = p
        · subst hqp
          have h0 := hy 0 (by simp)
          rw [List.getElem_cons_zero] at h0
          simpa using h0
        · simp only [cell_set, Function.update_of_ne hqp]
          refine hout q fun i hi e => ?_
          rcases i with _ | i
          · exact hqp (by simpa using e.symm)
          · exact hq i (by simpa using hi) (by simpa [Ptr.at_at, Nat.add_comm] using e)

/-- Through steps changing only `ps`, a cell outside `ps` is kept. -/
theorem relRTC_changesOnly {ps : List Ptr} {a b : Mem}
    (hx : (a, b) ∈ relRTC (Set.diagonal Mem ∪ changesOnly ps)) {p : Ptr} (hp : p ∉ ps) :
    b p = a p := by
  change Relation.ReflTransGen _ a b at hx
  induction hx with
  | refl => rfl
  | tail _ hstep ih =>
    rcases hstep with h | h
    · rw [← ih]
      exact congrFun h.symm p
    · exact (h p hp).trans ih

/-- **Aeneas's code on a slice, as a contract owning its cells**: from the cells holding `xs`, with
any frame, it ends with them holding what Aeneas's code returns, `ys`, the frame kept. -/
theorem owning_liftSl_sl {f : Slice U32 → Result (Slice U32)} (h : Sl) (xs ys : List U32)
    (hf : ∀ a : Slice U32, a.val = xs → ∃ b, f a = ok b ∧ b.val = ys)
    (hl : ys.length = xs.length) :
    ∀ R, ⊢ₛ[Set.diagonal Mem, changesOnly h.cells] ⦃(⌜xs.length = h.len.val⌝ * seg h.ptr xs) * R⦄
      (owning h.cells (liftSl f h) : Comp C Unit) ⦃seg h.ptr ys * R⦄ := by
  intro R
  unfold owning
  rg_vcgen
  intro s hs₁
  obtain rfl := Set.mem_singleton_iff.mp hs₁
  rename_i hs
  obtain ⟨hlen, hs⟩ := mem_embed_pureA_sep (by rwa [mul_assoc] at hs)
  have hh := seg_holds hs
  obtain ⟨b, hb, hbv⟩ := hf (Slice.from xs (by have := h.len.hmax; scalar_tac)) (Slice.from_val _ _)
  have hok : liftSl f h s = ok ((), s.writeN h.ptr ys) :=
    liftSl_ok.mpr ⟨_, b, by simpa using hlen, by simpa using hh, hb, by simp [hbv, hl], by rw [hbv]⟩
  refine ⟨⟨_, hok⟩, fun _ y ⟨hrt, m, hm, hy⟩ => ?_⟩
  rw [hok] at hm
  obtain rfl := (Prod.mk.inj (Result.ok_injective hm)).2
  refine seg_write hs hl (fun i hi => ?_) fun q hq => ?_
  · rw [hy _ (Sl.mem_cells.mpr ⟨i, by omega, rfl⟩), writeN_at]
    simp only [hi, ↓reduceDIte]
  · exact (relRTC_changesOnly hrt fun hc => by
      obtain ⟨i, hi, e⟩ := Sl.mem_cells.mp hc
      exact hq i (by omega) e).trans rfl

/-! ### Owning a segment, under interference -/

/-- The cells of a segment of `n` from `p`. -/
def cellsF (p : Ptr) (n : ℕ) : Finset Ptr := (Finset.range n).image p.at

/-- The segment of `n` cells from `p`, as one lens: a slice of memory. -/
noncomputable abbrev slL (p : Ptr) (n : ℕ) :
    LawfulLens Mem (↥(cellsF p n : Set Ptr) → Option Val) :=
  lensComp mem (sliceLens (cellsF p n : Set Ptr))

/-- What the cells from `p` hold, holding `xs`. -/
def segVal (p : Ptr) (xs : List U32) (q : Ptr) : Option Val := some (.u32 xs[q.off - p.off]!)

/-- A segment is the separating conjunction of its cells. -/
theorem seg_eq_prod (p : Ptr) (xs : List U32) :
    seg p xs = ∏ i ∈ Finset.range xs.length, (cell (p.at i) ↦ₐ some (.u32 xs[i]!)) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rw [seg_cons, ih, List.length_cons, Finset.prod_range_succ', mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Ptr.at_at, Nat.add_comm]

/-- **A segment is a slice of memory**: one lens, which a thread can own. -/
theorem seg_eq_slice (p : Ptr) (xs : List U32) :
    seg p xs = (slL p xs.length ↦ₐ fun j => segVal p xs j) := by
  rw [seg_eq_prod, ← sep_cells_eq_slice mem (cellsF p xs.length) (segVal p xs), cellsF,
    Finset.prod_image fun i _ j _ e => Ptr.at_inj.mp e]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [segVal, Ptr.at]

/-- Through steps of others keeping a frame and the segment, and of changes to the segment, the
segment beside the frame holds some values. -/
theorem relRTC_slL {p : Ptr} {n : ℕ} {R : Assertion (closedResource Mem)} {s y : Mem}
    {w₀ : ↥(cellsF p n : Set Ptr) → Option Val}
    (hs : s ∈ embed ((slL p n ↦ₐ w₀) * R))
    {g : Set (Mem × Mem)} (hg : g ⊆ lensMoves (slL p n) AnyChange)
    (hx : (s, y) ∈ relRTC (frameRely (lensFixed (slL p n)) R ∪ g)) :
    ∃ w, y ∈ embed ((slL p n ↦ₐ w) * R) := by
  change Relation.ReflTransGen _ s y at hx
  induction hx with
  | refl => exact ⟨w₀, hs⟩
  | tail _ hstep ih =>
    obtain ⟨w, hw⟩ := ih
    rcases hstep with h | h
    · exact ⟨w, stable_of_frame stableFrame_frameRely rfl
        (local_pt fun x hx => frameRely_subset hx) _ h hw⟩
    · obtain ⟨b, -, hc⟩ := hg h
      simp only at hc
      subst hc
      exact ⟨b, lensWrite_subset_slRel (slL p n) (fun _ => b) w
        (show (_, (slL p n).set _ b) ∈ lensWrite (slL p n) _ from rfl) R hw⟩

/-- The cells of a segment. -/
theorem mem_cellsF {p : Ptr} {n : ℕ} {q : Ptr} :
    q ∈ (cellsF p n : Set Ptr) ↔ ∃ i < n, p.at i = q := by
  simp [cellsF]

/-- A slice's cells, as a list and as a segment's. -/
theorem mem_cells_iff (h : Sl) (q : Ptr) :
    q ∈ h.cells ↔ q ∈ (cellsF h.ptr h.len.val : Set Ptr) := by
  rw [Sl.mem_cells, mem_cellsF]

@[simp] theorem slL_get (p : Ptr) (n : ℕ) (m : Mem) (j : ↥(cellsF p n : Set Ptr)) :
    (slL p n).get m j = m j := rfl

/-- Setting a segment's cells. -/
theorem slL_set_apply (p : Ptr) (n : ℕ) (m : Mem) (v : ↥(cellsF p n : Set Ptr) → Option Val)
    (q : Ptr) : (slL p n).set m v q = @dite _ (q ∈ (cellsF p n : Set Ptr))
      (Classical.propDecidable _) (fun hq => v ⟨q, hq⟩) fun _ => m q :=
  rfl

/-- Others fixing the segment leave its cells alone. -/
theorem lensFixed_subset_keeps (h : Sl) : lensFixed (slL h.ptr h.len.val) ⊆ keeps h.cells :=
  fun _ hx q hq => congrFun hx ⟨q, (mem_cells_iff h q).mp hq⟩

/-- Changing only the segment's cells is a move of the segment. -/
theorem changesOnly_subset_lensMoves (h : Sl) :
    changesOnly h.cells ⊆ lensMoves (slL h.ptr h.len.val) AnyChange := by
  rintro ⟨s, t⟩ hx
  refine ⟨(slL h.ptr h.len.val).get t, trivial, funext fun q => ?_⟩
  change t q = _
  rw [slL_set_apply]
  split_ifs with hq
  · rfl
  · exact hx q fun hc => hq ((mem_cells_iff h q).mp hc)

/-- **Aeneas's code on a slice, as a contract, owning the segment**: as `owning_liftSl_sl`, under
others leaving the segment alone and keeping the frame (`⊢ₛ[owning …]`), so that threads on
separate segments compose. -/
theorem owning_liftSl_own {f : Slice U32 → Result (Slice U32)} (h : Sl) (xs ys : List U32)
    (hf : ∀ a : Slice U32, a.val = xs → ∃ b, f a = ok b ∧ b.val = ys)
    (hl : ys.length = xs.length) :
    ∀ R, ⊢ₛ[owning slL h.ptr h.len.val, R] ⦃(⌜xs.length = h.len.val⌝ * seg h.ptr xs) * R⦄
      (owning h.cells (liftSl f h) : Comp C Unit)
      ⦃(⌜ys.length = h.len.val⌝ * seg h.ptr ys) * R⦄ := by
  intro R
  unfold owning
  rg_vcgen
  intro s hs₁
  obtain rfl := Set.mem_singleton_iff.mp hs₁
  rename_i hs
  obtain ⟨hlen, hs⟩ := mem_embed_pureA_sep (by rwa [mul_assoc] at hs)
  have hh := seg_holds hs
  obtain ⟨b, hb, hbv⟩ := hf (Slice.from xs (by have := h.len.hmax; scalar_tac))
    (Slice.from_val _ _)
  have hok : liftSl f h s = ok ((), s.writeN h.ptr ys) :=
    liftSl_ok.mpr ⟨_, b, by simpa using hlen, by simpa using hh, hb, by simp [hbv, hl],
      by rw [hbv]⟩
  refine ⟨⟨⟨frameRely_subset.trans (lensFixed_subset_keeps h),
    changesOnly_subset_lensMoves h⟩, _, hok⟩, fun _ y ⟨hrt, m, hm, hy⟩ => ?_⟩
  rw [hok] at hm
  obtain rfl := (Prod.mk.inj (Result.ok_injective hm)).2
  have hys : ys.length = h.len.val := hl.trans hlen
  rw [seg_eq_slice, hlen] at hs
  obtain ⟨w, hw⟩ := relRTC_slL hs (changesOnly_subset_lensMoves h) hrt
  have hwv : w = fun j : ↥(cellsF h.ptr h.len.val : Set Ptr) => segVal h.ptr ys j := by
    rw [← get_of_focus rfl hw]
    funext ⟨q, hq⟩
    obtain ⟨i, hi, rfl⟩ := mem_cellsF.mp hq
    rw [slL_get, hy _ (Sl.mem_cells.mpr ⟨i, hi, rfl⟩), writeN_at]
    simp [segVal, Ptr.at, hys ▸ hi]
  rw [mul_assoc, pureA_sep_of hys, seg_eq_slice, hys, ← hwv]
  exact hw

/-- A segment owns the slice's footprint. -/
theorem footprint_seg (p : Ptr) (n : ℕ) (xs : List U32) :
    Footprint (LensRes.basis (slL p n)) (⌜xs.length = n⌝ * seg p xs) := by
  by_cases hφ : xs.length = n
  · rw [pureA_sep_of hφ, seg_eq_slice, hφ]
    exact footprint_pt _ _
  · have hb : (⌜xs.length = n⌝ : Assertion (closedResource Mem)) = ⊥ :=
      le_bot_iff.mp fun r hr => hφ ((pureA_apply _ r).mp hr).1
    rw [hb, sep_comm, sep_bot]
    intro x hx
    exact absurd hx (by simp)

/-- A segment is idempotent. -/
theorem idem_seg (p : Ptr) (n : ℕ) (xs : List U32) : Idem (⌜xs.length = n⌝ * seg p xs) := by
  rw [seg_eq_slice]
  exact idem_sep (idem_pureA _) (idem_pt _ _)

/-! ### A cell of an owned segment

A thread owning a segment works on its cells one at a time: a cell's specification relies on
others fixing the cell and guarantees moving it, which fit the segment's owner where the cell
is in bounds. `rg_vcgen` asks that where the call is made (`SepRG.wp_call_fam_guarded`), and
the rules below show it there, the bound by `omega`. -/

/-- Others fixing a segment fix each of its cells. -/
theorem slL_fixes_cell {r : Set (Mem × Mem)} {p : Ptr} {n i : ℕ} (hr : r ⊆ lensFixed (slL p n))
    (hi : i < n) : r ⊆ lensFixed (cell (p.at i)) :=
  fun _ hx => congrFun (hr hx) ⟨p.at i, mem_cellsF.mpr ⟨i, hi, rfl⟩⟩

/-- The same, cell by cell, as the rules for local parts ask it. -/
theorem slL_fixes_cell' {r : Set (Mem × Mem)} {p : Ptr} {n i : ℕ}
    (hr : r ⊆ lensFixed (slL p n)) (hi : i < n) :
    ∀ x ∈ r, (cell (p.at i)).get x.2 = (cell (p.at i)).get x.1 :=
  fun _ hx => slL_fixes_cell hr hi hx

/-- Moving a cell of a segment moves the segment. -/
theorem cell_moves_slL {p : Ptr} {n i : ℕ} (hi : i < n) :
    lensMoves (cell (p.at i)) AnyChange ⊆ lensMoves (slL p n) AnyChange := by
  rintro ⟨s, t⟩ ⟨b, -, hb⟩
  refine ⟨(slL p n).get t, trivial, funext fun q => ?_⟩
  simp only at hb ⊢
  rw [slL_set_apply]
  split_ifs with hq
  · rfl
  · rw [hb, cell_set,
      Function.update_of_ne fun e => hq (by subst e; exact mem_cellsF.mpr ⟨i, hi, rfl⟩)]

/-- What lies within a segment others fix, they leave alone. -/
theorem local_seg {r : Set (Mem × Mem)} {p : Ptr} {n : ℕ} (hr : r ⊆ lensFixed (slL p n)) :
    ∀ {a : ℕ} {ys : List U32}, a + ys.length ≤ n → Local r (seg (p.at a) ys)
  | _, [], _ => local_emp
  | a, y :: ys, h => by
    rw [seg_cons, Ptr.at_at]
    simp only [List.length_cons] at h
    exact local_sep (local_pt fun _ hx => slL_fixes_cell hr (by omega) hx)
      (local_seg hr (by omega))

/-- The same, from the segment's start. -/
theorem local_seg_start {r : Set (Mem × Mem)} {p : Ptr} {n : ℕ} (hr : r ⊆ lensFixed (slL p n))
    {ys : List U32} (h : ys.length ≤ n) : Local r (seg p ys) := by
  simpa using local_seg hr (a := 0) (by omega)

end RGAeneas.Heap

/-- The owner of a segment relies on others fixing a cell of it, in bounds. Matched
reducibly, so that it fails fast elsewhere. -/
macro_rules
  | `(tactic| sl_rely) => `(tactic| first
      | with_reducible exact RGAeneas.Heap.slL_fixes_cell SepRG.frameRely_subset (by omega)
      | with_reducible exact RGAeneas.Heap.slL_fixes_cell subset_rfl (by omega))

/-- The same, as `sl_fixes` asks it. -/
macro_rules
  | `(tactic| sl_fixes) => `(tactic| first
      | with_reducible exact RGAeneas.Heap.slL_fixes_cell' SepRG.frameRely_subset (by omega)
      | with_reducible exact RGAeneas.Heap.slL_fixes_cell' subset_rfl (by omega))

/-- Moving a cell of a segment, in bounds, keeps to its owner's guarantee. -/
macro_rules
  | `(tactic| rg_side) => `(tactic|
      with_reducible exact RGAeneas.Heap.cell_moves_slL (by omega))

/-- Part of a segment others fix, from a cell in bounds or from its start. -/
macro_rules
  | `(tactic| sl_local_atom) => `(tactic| first
      | with_reducible exact RGAeneas.Heap.local_seg SepRG.frameRely_subset (by
          simp only [List.length_map, List.length_take, List.length_drop]; omega)
      | with_reducible exact RGAeneas.Heap.local_seg_start SepRG.frameRely_subset (by
          simp only [List.length_map, List.length_take, List.length_drop]; omega))
