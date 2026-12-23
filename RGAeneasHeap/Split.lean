import RGAeneasHeap.Refine

/-!
# Refining programs whose steps pass values

A function split at its calls runs as steps passing its frame from one to the next as a value
(`tools/llbc2lean.py`'s `_prog`). The run of a step then a continuation is a choice over the value
the step returns (`run_bind_le`). A value no coupled state returns from has no coupled step, so
its continuation needs no refinement (`stepRuns_seq_coupledRef`, `stepRuns_seq_idle_coupledRef`).
-/

open Aeneas Aeneas.Std Result
open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Presheaf RGAeneas

namespace RGAeneas.Heap

variable {K : Type → Type} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K] {γ α β β' : Type}

/-- The runs of a step of `g` returning `b`. -/
noncomputable def stepRuns {σ β : Type} (g : σ → Result (β × σ)) (b : β) : K σ :=
  RGAlgebra.idle ⨾ (RGAlgebra.assert (okSet g ∪ divSet g) ⨾
    (π (stepRel g b) ⨾ RGAlgebra.idle ⊔ τ (divSet g) ⨾ stutterForever σ))

omit [Presheaf K] in
theorem ofRust_eq_spec {σ : Type} (g : σ → Result (β × σ)) :
    (ofRust g : Comp (K σ) β) = Comp.spec (stepRuns g) := rfl

omit [Presheaf K] in
theorem run_ofRust_unit' {σ : Type} (g : σ → Result (Unit × σ)) :
    (ofRust g : Comp (K σ) Unit).run = stepRuns g () :=
  run_ofRust_unit g

omit [Presheaf K] in
theorem run_ofRust_eq_iSup {σ : Type} (g : σ → Result (β × σ)) :
    (ofRust g : Comp (K σ) β).run = ⨆ b, stepRuns g b := by
  rw [ofRust_eq_spec, Comp.run_spec]

omit [Presheaf K] in
/-- A step, then a continuation: a choice over the value the step returns. -/
theorem run_bind_le {σ γ' : Type} (g : σ → Result (β × σ)) (k : β → Comp (K σ) γ') :
    ((ofRust g : Comp (K σ) β) >>= k).run ≤ ⨆ b, stepRuns g b ⨾ (k b).run := by
  rw [Comp.run_bind, Comp.toProg_apply, ofRust_eq_spec, Comp.spec_div]
  refine sup_le (iSup_le fun b => le_iSup_of_le b (seq_mono_right _ bot_le)) (iSup_le fun b => ?_)
  rw [Comp.spec_ret, seq_sup_left, seq_iSup_left]
  refine sup_le (le_iSup_of_le b le_rfl) (iSup_le fun b' => le_iSup_of_le b' ?_)
  rw [SeqAlgebra.seq_assoc, bot_seq']
  exact seq_mono_right _ bot_le

omit [Presheaf K] in
theorem le_run_bind {σ γ' : Type} (g : σ → Result (β × σ)) (k : β → Comp (K σ) γ') (b : β) :
    stepRuns g b ⨾ (k b).run ≤ ((ofRust g : Comp (K σ) β) >>= k).run := by
  rw [Comp.run_bind, Comp.toProg_apply, ofRust_eq_spec]
  exact le_sup_of_le_right
    (le_iSup_of_le b (seq_mono_left (by rw [Comp.spec_ret]; exact le_sup_left) _))

omit [Presheaf K] in
/-- A step then a continuation, the continuation after the step's idling. -/
theorem stepRuns_seq {σ : Type} (g : σ → Result (β × σ)) (b : β) (k : K σ) :
    stepRuns g b ⨾ k = RGAlgebra.idle ⨾ (RGAlgebra.assert (okSet g ∪ divSet g) ⨾
      (π (stepRel g b) ⨾ (RGAlgebra.idle ⨾ k) ⊔ τ (divSet g) ⨾ stutterForever σ)) := by
  rw [stepRuns, SeqAlgebra.seq_assoc, SeqAlgebra.seq_assoc, seq_sup_left, SeqAlgebra.seq_assoc,
    SeqAlgebra.seq_assoc, stutterForever, SeqAlgebra.seq_assoc, bot_seq']

omit [Presheaf K] in
/-- A step's runs start by idling. -/
theorem idle_seq_stepRuns_seq {σ : Type} (g : σ → Result (β × σ)) (b : β) (k : K σ) :
    RGAlgebra.idle ⨾ (stepRuns g b ⨾ k) = stepRuns g b ⨾ k := by
  simp only [stepRuns, SeqAlgebra.seq_assoc]
  rw [← SeqAlgebra.seq_assoc RGAlgebra.idle RGAlgebra.idle, idle_seq_idle]

/-- Anything refines everything. -/
theorem CoupledRef.top {R : Set (γ × α)} (c : K γ) : CoupledRef R c ⊤ := by
  unfold CoupledRef
  rw [pull_top]
  exact le_top

/-- A choice refines what each choice does. -/
theorem CoupledRef.iSup_const {R : Set (γ × α)} {ι : Type} [Nonempty ι] {c : ι → K γ} {a : K α}
    (h : ∀ i, CoupledRef R (c i) a) : CoupledRef R (⨆ i, c i) a := by
  simpa using CoupledRef.iSup (c := c) (a := fun _ => a) h

section Coupled

variable {R : Set (γ × α)} (hR : ∀ c a a', (c, a) ∈ R → (c, a') ∈ R → a = a')
include hR

/-- **A simulation between two steps gives coupled refinement**, for steps returning values: from
coupled states, `g` fails only where `f` does, runs forever only where `f` does, and where it
returns `b`, `f` returns `b'` to the coupled state. -/
theorem stepRuns_coupledRef {g : γ → Result (β × γ)} {f : α → Result (β' × α)} {b : β} {b' : β'}
    (hP : ∀ x ∈ R, x.2 ∈ okSet f ∪ divSet f → x.1 ∈ okSet g ∪ divSet g)
    (hD : ∀ x ∈ R, x.1 ∈ divSet g → x.2 ∈ divSet f)
    (hw : ∀ c c' a a', g c = ok (b, c') → (c, a) ∈ R → (c', a') ∈ R → f a = ok (b', a')) :
    CoupledRef R (stepRuns g b : K γ) (stepRuns f b') :=
  (CoupledRef.idle hR).seq ((CoupledRef.assert_le hP).seq (CoupledRef.sup
    ((CoupledRef.step fun c c' a a' h ha ha' => hw c c' a a' h ha ha').seq (CoupledRef.idle hR))
    ((CoupledRef.test hD).seq (stutterForever_coupledRef hR))))

/-- **A step, then a continuation**: as `stepRuns_coupledRef`, the continuations refining each
other where some coupled state returns `b`. -/
theorem stepRuns_seq_coupledRef {g : γ → Result (β × γ)} {f : α → Result (β' × α)} {b : β}
    {b' : β'} {k : K γ} {k' : K α}
    (hP : ∀ x ∈ R, x.2 ∈ okSet f ∪ divSet f → x.1 ∈ okSet g ∪ divSet g)
    (hD : ∀ x ∈ R, x.1 ∈ divSet g → x.2 ∈ divSet f)
    (hw : ∀ c c' a a', g c = ok (b, c') → (c, a) ∈ R → (c', a') ∈ R → f a = ok (b', a'))
    (hk : (∃ c c' a, (c, a) ∈ R ∧ g c = ok (b, c')) → CoupledRef R k k') :
    CoupledRef R (stepRuns g b ⨾ k) (stepRuns f b' ⨾ k') := by
  by_cases hb : ∃ c c' a, (c, a) ∈ R ∧ g c = ok (b, c')
  · exact (stepRuns_coupledRef hR hP hD hw).seq (hk hb)
  rw [stepRuns_seq, stepRuns_seq]
  refine (CoupledRef.idle hR).seq ((CoupledRef.assert_le hP).seq (CoupledRef.sup ?_
    ((CoupledRef.test hD).seq (stutterForever_coupledRef hR))))
  refine ((CoupledRef.step (w' := ∅) ?_).seq (CoupledRef.top _)).mono le_rfl ?_
  · exact fun c c' a _ h ha _ => hb ⟨c, c', a, ha, h⟩
  · rw [step_empty, bot_seq']
    exact bot_le

/-- **A step the specification does not see, then a continuation**: from coupled states, `g`
returns, leaving the abstract state alone, and where some coupled state returns `b`, the
continuation refines the specification, which absorbs idling. -/
theorem stepRuns_seq_idle_coupledRef {g : γ → Result (β × γ)} {b : β} {k : K γ} {a : K α}
    (hok : ∀ x ∈ R, x.1 ∈ okSet g)
    (hw : ∀ c c' a a', g c = ok (b, c') → (c, a) ∈ R → (c', a') ∈ R → a = a')
    (hk : (∃ c c' a, (c, a) ∈ R ∧ g c = ok (b, c')) → CoupledRef R k a)
    (ha : RGAlgebra.idle ⨾ a ≤ a) :
    CoupledRef R (stepRuns g b ⨾ k) a := by
  rw [stepRuns_seq]
  refine ((CoupledRef.idle hR).seq ((CoupledRef.assert fun x hx => Or.inl (hok x hx)).seq
    (CoupledRef.sup (a₁ := π (Set.diagonal α) ⨾ (RGAlgebra.idle ⨾ a)) ?_
      ((CoupledRef.test (q := ∅) ?_).seq (stutterForever_coupledRef hR))))).mono le_rfl ?_
  · by_cases hb : ∃ c c' a, (c, a) ∈ R ∧ g c = ok (b, c')
    · exact (CoupledRef.step fun c c' a a' h hc hc' => hw c c' a a' h hc hc').seq
        ((CoupledRef.idle hR).seq (hk hb))
    refine ((CoupledRef.step (w' := ∅) ?_).seq (CoupledRef.top _)).mono le_rfl ?_
    · exact fun c c' a _ h ha _ => hb ⟨c, c', a, ha, h⟩
    · rw [step_empty, bot_seq']
      exact bot_le
  · rintro x hx (hd : g x.1 = Result.div)
    obtain ⟨y, hy⟩ := hok x hx
    rw [hy] at hd
    simp at hd
  · rw [show (∅ : Set α) = ⊥ from rfl, test_bot, bot_seq', sup_bot_eq, nil_seq]
    calc RGAlgebra.idle ⨾ (π (Set.diagonal α) ⨾ (RGAlgebra.idle ⨾ a))
        ≤ RGAlgebra.idle ⨾ (RGAlgebra.idle ⨾ (RGAlgebra.idle ⨾ a)) :=
          seq_mono_right _ (seq_mono_left step_diagonal_le_idle _)
      _ ≤ a := by
          rw [← SeqAlgebra.seq_assoc, ← SeqAlgebra.seq_assoc, idle_seq_idle,
            SeqAlgebra.seq_assoc]
          exact (seq_mono_right _ ha).trans ha

end Coupled

/-! ### Programs that agree step by step -/

section Diag

variable {σ : Type} {I : Set σ}

/-- Equal states, in `I`. -/
def diagOn (I : Set σ) : Set (σ × σ) := {x | x.1 = x.2 ∧ x.1 ∈ I}

omit [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)] [∀ σ, SyncSteps (K σ) σ]
  [Presheaf K] in
theorem diagOn_functional : ∀ c a a', (c, a) ∈ diagOn I → (c, a') ∈ diagOn I → a = a' :=
  fun _ _ _ h h' => h.1.symm.trans h'.1

/-- Steps that agree on `I` refine each other. -/
theorem stepRuns_diag {g f : σ → Result (β × σ)} (hfg : ∀ c ∈ I, g c = f c) (b : β) :
    CoupledRef (diagOn I) (stepRuns g b : K σ) (stepRuns f b) := by
  refine stepRuns_coupledRef diagOn_functional ?_ ?_ ?_
  · rintro ⟨c, d⟩ ⟨hcd, hc⟩ h
    simp only at hcd hc h ⊢
    subst hcd
    simpa [okSet, divSet, hfg c hc] using h
  · rintro ⟨c, d⟩ ⟨hcd, hc⟩ h
    simp only at hcd hc h ⊢
    subst hcd
    simpa [divSet, hfg c hc] using h
  · rintro c c' a a' h ⟨hca, hc⟩ ⟨hca', -⟩
    simp only at hca hc hca'
    subst hca hca'
    rw [← hfg c hc, h]

/-- **Programs that agree step by step refine each other**: a step that agrees on `I`, then
continuations that do, for the values returned from `I`. -/
theorem bind_diag {γ' : Type} [Nonempty β] {g f : σ → Result (β × σ)}
    {k k' : β → Comp (K σ) γ'} (hfg : ∀ c ∈ I, g c = f c)
    (hk : ∀ b, (∃ c ∈ I, ∃ c', g c = ok (b, c')) → CoupledRef (diagOn I) (k b).run (k' b).run) :
    CoupledRef (diagOn I) ((ofRust g : Comp (K σ) β) >>= k).run
      ((ofRust f : Comp (K σ) β) >>= k').run := by
  refine (CoupledRef.iSup fun b => ?_).mono (run_bind_le _ _) (iSup_le fun b => le_run_bind _ _ b)
  refine (stepRuns_seq_coupledRef diagOn_functional ?_ ?_ ?_ fun ⟨c, c', a, ⟨_, hc⟩, h⟩ =>
    hk b ⟨c, hc, c', h⟩)
  · rintro ⟨c, d⟩ ⟨hcd, hc⟩ h
    simp only at hcd hc h ⊢
    subst hcd
    simpa [okSet, divSet, hfg c hc] using h
  · rintro ⟨c, d⟩ ⟨hcd, hc⟩ h
    simp only at hcd hc h ⊢
    subst hcd
    simpa [divSet, hfg c hc] using h
  · rintro c c' a a' h ⟨hca, hc⟩ ⟨hca', -⟩
    simp only at hca hc hca'
    subst hca hca'
    rw [← hfg c hc, h]

/-- The last step. -/
theorem ofRust_diag [Nonempty β] {g f : σ → Result (β × σ)} (hfg : ∀ c ∈ I, g c = f c) :
    CoupledRef (diagOn I) ((ofRust g : Comp (K σ) β).run) ((ofRust f : Comp (K σ) β).run) := by
  rw [run_ofRust_eq_iSup, run_ofRust_eq_iSup]
  exact CoupledRef.iSup (stepRuns_diag hfg)

/-- **Through equal states**: a program refining another on equal states in `I` refines what that
one does, under any coupling whose concrete states are in `I` (`CoupledRef.trans`). -/
theorem CoupledRef.diag_trans {α : Type} {R : Set (σ × α)} {c m : K σ} {a : K α}
    (hRI : ∀ x ∈ R, x.1 ∈ I) (h₁ : CoupledRef (diagOn I) c m) (h₂ : CoupledRef R m a) :
    CoupledRef R c a :=
  CoupledRef.anti (RGAlgebra.CoupledRef.trans h₁ h₂) fun x hx =>
    SetRel.prodMk_mem_comp (b := x.1) ⟨rfl, hRI x hx⟩ hx

end Diag

end RGAeneas.Heap
