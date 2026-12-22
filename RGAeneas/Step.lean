import RGAlgebra
import RGAeneas.Spec

/-!
# Rust code translated by Aeneas, as an atomic step of a thread

A function Aeneas translates from Rust, on a state it owns, `f : σ → Result (α × σ)`, runs as one
atomic step of a thread (`RGAeneas.ofRust`): after the environment's steps it reads the state,
and where the code returns it steps to the state returned, with the value returned; where the
code runs forever it stutters forever; and where it fails (panics) it aborts. The read and the
step are one: no environment step comes between them.

Aeneas's specifications give the step's rely-guarantee triples: a total one (`spec`) its total
triple (`RGAeneas.ofRust_rgTriple`), a partial one (`dspec`) its partial triple
(`RGAeneas.ofRust_rgpTriple`), where running forever meets any postcondition. Each also asks that
the code's steps be in the guarantee, from any state.

## Main definitions

* `RGAeneas.ofRust f` : the code, as an atomic step.
* `RGAeneas.okSet`, `RGAeneas.divSet`, `RGAeneas.stepRel` : where it returns, where it runs
  forever, and its steps returning each value.

## Main results

* `RGAeneas.ofRust_rgTriple` : a total triple from Aeneas's `spec`.
* `RGAeneas.ofRust_rgpTriple` : a partial triple from Aeneas's `dspec`.
* `RGAeneas.run_ofRust` : code that always returns runs as the padded step of its graph.
-/

namespace RGAeneas

open Aeneas.Std Result
open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Comp
open scoped SetRel

variable {σ : Type} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set σ)] [SyncSteps C σ]
  {α : Type} {r g : Set (σ × σ)}

/-- The states where the code returns. -/
def okSet (f : σ → Result (α × σ)) : Set σ := {s | ∃ y, f s = ok y}

/-- The states where the code runs forever. -/
def divSet (f : σ → Result (α × σ)) : Set σ := {s | f s = Result.div}

/-- The code's steps returning `a`. -/
def stepRel (f : σ → Result (α × σ)) (a : α) : Set (σ × σ) := {x | f x.1 = ok (a, x.2)}

variable (σ) in
/-- Running forever, stuttering. -/
noncomputable def stutterForever : C := iter (atom (Set.diagonal σ) Set.univ) ⨾ ⊥

/-- **Rust code translated by Aeneas, as one atomic step**: where it returns, a step to the state
it returns, with its result; where it runs forever, stuttering forever; where it fails (panics),
abort. -/
noncomputable def ofRust (f : σ → Result (α × σ)) : Comp C α :=
  Comp.spec fun a => RGAlgebra.idle ⨾ (assert (okSet f ∪ divSet f) ⨾
    (π (stepRel f a) ⨾ RGAlgebra.idle ⊔ τ (divSet f) ⨾ stutterForever σ))

/-- **Code that always returns runs as the padded step of its graph**: it neither aborts nor runs
forever. So it is compared with other programs, a refinement say, as a padded step. -/
theorem run_ofRust (f : σ → Result (Unit × σ)) (h : ∀ s, ∃ y, f s = ok y) :
    (ofRust f : Comp C Unit).run = RGAlgebra.pstep (stepRel f ()) := by
  have hP : okSet f ∪ divSet f = Set.univ :=
    Set.eq_univ_of_forall fun s => Or.inl (h s)
  have hD : divSet f = (⊥ : Set σ) := by
    ext s
    simp only [Set.bot_eq_empty, Set.mem_empty_iff_false, iff_false]
    intro hd
    change f s = Result.div at hd
    obtain ⟨y, hy⟩ := h s
    rw [hd] at hy
    simp at hy
  have hQ : ∀ a : Unit, (RGAlgebra.idle ⨾ (assert (okSet f ∪ divSet f) ⨾
      (π (stepRel f a) ⨾ RGAlgebra.idle ⊔ τ (divSet f) ⨾ stutterForever σ)) : C) =
      RGAlgebra.pstep (stepRel f ()) := fun a => by
    rw [hP, hD, assert_univ, test_bot, magic_seq, sup_bot_eq, nil_seq, RGAlgebra.pstep,
      SeqAlgebra.seq_assoc]
  rw [Comp.run_unit, ofRust, Comp.spec_ret]
  simp only [hQ]
  exact sup_eq_left.mpr (iSup_le fun _ => seq_bot_le _)

/-- A step, then idling, is a padded step. -/
theorem step_seq_idle_le (w : Set (σ × σ)) :
    (π w ⨾ RGAlgebra.idle : C) ≤ RGAlgebra.pstep w := by
  calc (π w ⨾ RGAlgebra.idle : C) = nil ⨾ (π w ⨾ RGAlgebra.idle) := (nil_seq _).symm
    _ ≤ RGAlgebra.idle ⨾ (π w ⨾ RGAlgebra.idle) := seq_mono_left nil_le_idle _
    _ = RGAlgebra.pstep w := by rw [RGAlgebra.pstep, SeqAlgebra.seq_assoc]

/-- From `p`, stable under the rely, rely steps end in `p`. -/
theorem ends_in_of_stable {p : Set σ} (hp : Stable p r) :
    ∀ x ∈ ({x | x.2 = x.1 ∧ x.1 ∈ p} ○ r : Set (σ × σ)), x.2 ∈ p := by
  rintro ⟨a, b⟩ ⟨m, ⟨hm, ha⟩, hmb⟩
  change m = a at hm
  subst hm
  exact hp (m, b) hmb ha

/-- **A total triple from Aeneas's `spec`**: from `p`, stable under the rely, the code returns into
the postcondition, which the rely keeps; and every step the code takes is in the guarantee. -/
theorem ofRust_rgTriple [Nonempty α] [SetRel.IsRefl r] [SetRel.IsTrans r]
    {f : σ → Result (α × σ)} {p : Set σ} {q : α → Set σ} (hd : Set.diagonal σ ⊆ g)
    (hg : ∀ s a s', f s = ok (a, s') → (s, s') ∈ g) (hp : Stable p r) (hq : ∀ a, Stable (q a) r)
    (hf : ∀ s ∈ p, WP.spec (f s) fun y => y.2 ∈ q y.1) :
    RGTriple r g p (ofRust (C := C) f) q := by
  unfold RGTriple ofRust
  rw [seqL_spec]
  refine spec_mono fun a => ?_
  set E : Set (σ × σ) := {x | x.2 = x.1 ∧ x.1 ∈ p} ○ r
  have hE := ends_in_of_stable hp
  have hok : ∀ x ∈ E, x.2 ∈ okSet f := fun x hx =>
    let ⟨y, hy, _⟩ := ok_of_spec (hf _ (hE x hx)); ⟨y, hy⟩
  have h₁ : (τ p ⨾ RGAlgebra.idle ⨾ assert (okSet f ∪ divSet f) : C) ≤ rgt r g E :=
    (seq_mono_left ((seq_mono (test_le_rgt p r g) (idle_le_rgt_rely hd)).trans
      (rgt_seq _ _ _ _)) _).trans_eq (rgt_seq_assert fun x hx => Or.inl (hok x hx))
  calc (τ p ⨾ (RGAlgebra.idle ⨾ (assert (okSet f ∪ divSet f) ⨾
          (π (stepRel f a) ⨾ RGAlgebra.idle ⊔ τ (divSet f) ⨾ stutterForever σ))) : C)
      = (τ p ⨾ RGAlgebra.idle ⨾ assert (okSet f ∪ divSet f)) ⨾
          (π (stepRel f a) ⨾ RGAlgebra.idle ⊔ τ (divSet f) ⨾ stutterForever σ) := by
        simp only [SeqAlgebra.seq_assoc]
    _ ≤ rgt r g E ⨾ (π (stepRel f a) ⨾ RGAlgebra.idle ⊔ τ (divSet f) ⨾ stutterForever σ) :=
        seq_mono_left h₁ _
    _ = rgt r g E ⨾ (π (stepRel f a) ⨾ RGAlgebra.idle) ⊔
          rgt r g E ⨾ (τ (divSet f) ⨾ stutterForever σ) := seq_sup_right _ _ _
    _ ≤ _ := by
        refine sup_le ?_ ?_
        · -- The step, into the postcondition.
          refine (seq_mono_right _ ((step_seq_idle_le _).trans (pstep_le_rgt_rely
            (Set.union_subset hd fun x hx => hg x.1 a x.2 hx)))).trans
            ((rgt_seq _ _ _ _).trans (rgt_mono ?_))
          rintro ⟨s, s'⟩ ⟨m, hsm, ⟨n, ⟨k, hmk, hkn⟩, hns'⟩⟩
          have hk : k ∈ p := hp (m, k) hmk (hE (s, m) hsm)
          obtain ⟨y, hy, hqy⟩ := ok_of_spec (hf k hk)
          obtain rfl := Result.ok_injective (hkn.symm.trans hy)
          exact hq a (n, s') hns' hqy
        · -- Running forever cannot happen: the code returns.
          rw [← rgt_seq_test_eq hok, SeqAlgebra.seq_assoc, ← SeqAlgebra.seq_assoc (τ _),
            SeqTests.test_seq]
          have he : okSet f ⊓ divSet f = (⊥ : Set σ) := by
            ext s
            simp only [Set.inf_eq_inter, Set.mem_inter_iff, Set.bot_eq_empty,
              Set.mem_empty_iff_false, iff_false, not_and]
            rintro ⟨y, hy⟩ hd'
            change f s = Result.div at hd'
            rw [hd'] at hy
            simp at hy
          rw [he, test_bot, magic_seq]
          refine (seq_mono_right _ (bot_le : (⊥ : C) ≤ rgt r g ∅)).trans
            ((rgt_seq _ _ _ _).trans (rgt_mono ?_))
          rintro _ ⟨_, -, h⟩
          simp at h

/-- **A partial triple from Aeneas's `dspec`**: from `p`, stable under the rely, the code does not
fail, and where it returns it returns into the postcondition, which the rely keeps; where it runs
forever, nothing more is asked. Every step the code takes is in the guarantee. -/
theorem ofRust_rgpTriple [Nonempty α] [SetRel.IsRefl r] [SetRel.IsTrans r]
    {f : σ → Result (α × σ)} {p : Set σ} {q : α → Set σ} (hd : Set.diagonal σ ⊆ g)
    (hg : ∀ s a s', f s = ok (a, s') → (s, s') ∈ g) (hp : Stable p r) (hq : ∀ a, Stable (q a) r)
    (hf : ∀ s ∈ p, WP.dspec (f s) fun y => y.2 ∈ q y.1) :
    RGPTriple r g p (ofRust (C := C) f) q := by
  unfold RGPTriple STriple ofRust
  rw [seqL_spec]
  refine spec_mono fun a => ?_
  set E : Set (σ × σ) := {x | x.2 = x.1 ∧ x.1 ∈ p} ○ r
  have hE := ends_in_of_stable hp
  have hidle : (RGAlgebra.idle : C) ≤ rgp r g r := by
    simpa only [relRTC_union_diagonal] using idle_le_rgp (C := C) (r := r) hd
  have h₁ : (τ p ⨾ RGAlgebra.idle ⨾ assert (okSet f ∪ divSet f) : C) ≤ rgp r g E := by
    refine (seq_mono_left ((seq_mono (test_le_rgp p r g) hidle).trans (rgp_seq _ _)) _).trans_eq
      (rgp_seq_assert fun x hx => ?_)
    rcases ok_or_div_of_dspec (hf _ (hE x hx)) with ⟨y, hy, -⟩ | hy
    · exact Or.inl ⟨y, hy⟩
    · exact Or.inr hy
  calc (τ p ⨾ (RGAlgebra.idle ⨾ (assert (okSet f ∪ divSet f) ⨾
          (π (stepRel f a) ⨾ RGAlgebra.idle ⊔ τ (divSet f) ⨾ stutterForever σ))) : C)
      = (τ p ⨾ RGAlgebra.idle ⨾ assert (okSet f ∪ divSet f)) ⨾
          (π (stepRel f a) ⨾ RGAlgebra.idle ⊔ τ (divSet f) ⨾ stutterForever σ) := by
        simp only [SeqAlgebra.seq_assoc]
    _ ≤ rgp r g E ⨾ (π (stepRel f a) ⨾ RGAlgebra.idle ⊔ τ (divSet f) ⨾ stutterForever σ) :=
        seq_mono_left h₁ _
    _ = rgp r g E ⨾ (π (stepRel f a) ⨾ RGAlgebra.idle) ⊔
          rgp r g E ⨾ (τ (divSet f) ⨾ stutterForever σ) := seq_sup_right _ _ _
    _ ≤ _ := by
        refine sup_le ?_ ?_
        · -- The step, into the postcondition.
          have hs : (π (stepRel f a) : C) ≤ rgp r g (stepRel f a) :=
            le_conj ((step_mono fun x hx => hg x.1 a x.2 hx).trans
              ((le_sup_left : (π g : C) ≤ atom g r).trans (atom_le_rgSpec r g)))
              (step_le_pspec _)
          refine (seq_mono_right _ ((seq_mono hs hidle).trans (rgp_seq _ _))).trans
            ((rgp_seq _ _).trans (rgp_mono ?_))
          rintro ⟨s, s'⟩ ⟨m, hsm, ⟨n, hmn, hns'⟩⟩
          obtain ⟨y, hy, hqy⟩ | hy := ok_or_div_of_dspec (hf m (hE (s, m) hsm))
          · obtain rfl := Result.ok_injective (hmn.symm.trans hy)
            exact hq a (n, s') hns' hqy
          · change f m = ok (a, n) at hmn
            rw [hy] at hmn
            simp at hmn
        · -- Running forever, within the rely and guarantee.
          have hΩ : (stutterForever σ : C) ≤ rgSpec r g ⨾ ⊥ :=
            seq_mono_left ((guar_eq_iter _).symm.le.trans
              (rgSpec_mono (Set.subset_univ r) hd)) _
          calc rgp r g E ⨾ (τ (divSet f) ⨾ stutterForever σ)
              ≤ rgSpec r g ⨾ (rgSpec r g ⨾ ⊥) :=
                seq_mono (rgp_le_rgSpec _ _ _) ((test_seq_le _ _).trans hΩ)
            _ ≤ rgSpec r g ⨾ ⊥ := by
                rw [← SeqAlgebra.seq_assoc]; exact seq_mono_left (rgSpec_seq _ _) _
            _ ≤ _ := rgSpec_seq_bot_le_rgp _

end RGAeneas
