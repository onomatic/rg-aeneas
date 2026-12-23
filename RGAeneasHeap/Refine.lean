import RGAeneas.Step

/-!
# Refinement between two translations of the same Rust

Two `Result` functions on different states, `g` (say a heap model of some Rust) and `f` (say
Aeneas's functional translation of it), related by a coupling: if from coupled states `g` fails
only where `f` does, runs forever only where `f` does, and where it returns, `f` returns to a
coupled state, then running `g` as a step refines running `f` (`ofRust_coupledRef`).
-/

open Aeneas Aeneas.Std Result
open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Presheaf RGAeneas

namespace RGAeneas.Heap

/-! ### What Aeneas's code can do -/

/-- Adding never runs forever. -/
theorem add_ne_div (x y : U32) : x + y ≠ Result.div := fun h => by
  have := UScalar.add_equiv x y
  rw [h] at this
  simp at this

/-- A `vis` node of Aeneas's `Result` is a failure. -/
theorem eq_fail_of_vis {β : Type} {r : Result β} {e : RustEffect.Input}
    {k : RustEffect.Output e → Result β} (hr : r = Result.vis e k) : ∃ e', r = fail e' := by
  cases e with
  | fail e' =>
    refine ⟨e', hr.trans ?_⟩
    rw [Result.fail_eq_vis]
    congr
    funext x
    exact x.elim

/-- Subtracting never runs forever. -/
theorem sub_ne_div (x y : U32) : x - y ≠ Result.div := fun h => by
  have := UScalar.sub_equiv x y
  rw [h] at this
  simp at this

/-- What Aeneas's code can do: return, fail, or run forever. -/
theorem result_cases {α : Type} (x : Result α) :
    (∃ r, x = ok r) ∨ (∃ e, x = fail e) ∨ x = Result.div := by
  cases x with
  | ret r => exact Or.inl ⟨r, rfl⟩
  | vis e k => exact Or.inr (Or.inl (eq_fail_of_vis rfl))
  | div => exact Or.inr (Or.inr rfl)

/-! ### One step against one step -/


variable {K : Type → Type} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K] {γ α : Type}

omit [Presheaf K] in
/-- The run of a step: idling, the check that the code does not fail, then its step or running
forever, then idling. -/
theorem run_ofRust_unit (g : γ → Result (Unit × γ)) :
    (ofRust g : Comp (K γ) Unit).run = RGAlgebra.idle ⨾ (RGAlgebra.assert (okSet g ∪ divSet g) ⨾
      (π (stepRel g ()) ⨾ RGAlgebra.idle ⊔ τ (divSet g) ⨾ stutterForever γ)) := by
  rw [Comp.run_unit, ofRust, Comp.spec_ret]
  exact sup_eq_left.mpr (iSup_le fun _ => seq_bot_le _)

/-- Stuttering forever refines stuttering forever, under a functional coupling. -/
theorem stutterForever_coupledRef {R : Set (γ × α)}
    (hR : ∀ c a a', (c, a) ∈ R → (c, a') ∈ R → a = a') :
    CoupledRef R (stutterForever γ : K γ) (stutterForever α) := by
  refine (CoupledRef.iter (CoupledRef.atom ?_ ?_)).seq CoupledRef.bot
  · rintro ⟨⟨c, a⟩, ⟨c', a'⟩⟩ ⟨hc, ha, ha'⟩
    change c = c' at hc
    subst hc
    exact hR c a a' ha ha'
  · exact fun _ _ => trivial

/-- **A simulation between two translations gives coupled refinement**: from coupled states, `g`
fails only where `f` does (`hP`), runs forever only where `f` does (`hD`), and where it returns,
`f` returns to the coupled state (`hw`). -/
theorem ofRust_coupledRef {R : Set (γ × α)} {g : γ → Result (Unit × γ)}
    {f : α → Result (Unit × α)} (hR : ∀ c a a', (c, a) ∈ R → (c, a') ∈ R → a = a')
    (hP : ∀ x ∈ R, x.2 ∈ okSet f ∪ divSet f → x.1 ∈ okSet g ∪ divSet g)
    (hD : ∀ x ∈ R, x.1 ∈ divSet g → x.2 ∈ divSet f)
    (hw : ∀ c c' a a', g c = ok ((), c') → (c, a) ∈ R → (c', a') ∈ R → f a = ok ((), a')) :
    CoupledRef R ((ofRust g : Comp (K γ) Unit).run : K γ) ((ofRust f : Comp (K α) Unit).run) := by
  rw [run_ofRust_unit, run_ofRust_unit]
  refine (CoupledRef.idle hR).seq ((CoupledRef.assert_le hP).seq (CoupledRef.sup
    ((CoupledRef.step fun c c' a a' h ha ha' => hw c c' a a' h ha ha').seq (CoupledRef.idle hR))
    ((CoupledRef.test hD).seq (stutterForever_coupledRef hR))))

end RGAeneas.Heap
