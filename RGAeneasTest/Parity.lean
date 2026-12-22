import RGAeneas
import RGAeneasTest.Parity.Generated
import Optics.Stdlib.Records
import Obs

/-!
# Data refinement between two Rust programs

`rust/parity/src/lib.rs` has an implementation and its specification, both in Rust. The
implementation, `Counter`, counts up (wrapping) and publishes whether its count is odd; the
specification, `Flag`, flips a bit and publishes it. `RGAeneasTest/Parity/Generated.lean` is
Aeneas's translation of both, unchanged (Charon 0.1.279, Aeneas 557eff83).

Clients see only the published bit (`out`). Whatever they can see of a thread ticking the counter
is something they could see of one flipping the flag (`counter_implements_flag`): data refinement,
the count hidden, the flag standing for its parity. Aeneas verifies each function, and cannot
relate two programs on different state types; here the coupling does: the flag's bit is the
count's parity, and both publish the same `out` (`Coupling`). Each tick refines a flip, step
against step (`RGAlgebra.CoupledRef.pstep`), from what Aeneas's specifications say each step does;
so do any number of ticks (`RGAlgebra.CoupledRef.iter`), and so do the blocks clients see
(`RGAlgebra.Implements.of_coupledRef`). Wrapping keeps the count's parity flipping: the largest
count is odd, and wraps to zero.
-/

namespace RGAeneasTest.Parity

open Aeneas Aeneas.Std Result
open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Presheaf Optics RGAeneas
open _root_.parity

/-! ### The published bit, as lenses -/

namespace CounterL

derive_lenses parity.Counter

end CounterL

namespace FlagL

derive_lenses parity.Flag

end FlagL

instance : Nonempty Counter := ⟨⟨0#u32, false⟩⟩

instance : Nonempty Flag := ⟨⟨false, false⟩⟩

/-! ### What each tick does, by Aeneas -/

/-- Ticking the counter counts up, wrapping, and publishes the count's parity. -/
theorem Counter.tick_spec (s : Counter) :
    s.tick ⦃ s' => s'.n.val = (s.n.val + 1) % U32.size ∧ (s'.out = true ↔ s'.n.val % 2 = 1) ⦄ := by
  unfold Counter.tick
  step*
  refine ⟨by simp_all, ?_⟩
  rw [← i1_post]
  constructor <;> intro h <;> scalar_tac

/-- A tick of the counter, as a thread's step. -/
def counterStep (s : Counter) : Result (Unit × Counter) := do
  let s' ← s.tick
  ok ((), s')

/-- A flip of the flag, as a thread's step. -/
def flagStep (s : Flag) : Result (Unit × Flag) := do
  let s' ← s.tick
  ok ((), s')

theorem counterStep_ok (s : Counter) : ∃ y, counterStep s = ok y := by
  obtain ⟨s', hs', -⟩ := ok_of_spec (Counter.tick_spec s)
  exact ⟨((), s'), by simp [counterStep, hs']⟩

theorem flagStep_ok (s : Flag) : ∃ y, flagStep s = ok y :=
  ⟨((), ⟨!s.bit, !s.bit⟩), by simp [flagStep, Flag.tick]⟩

/-- A tick of the counter: the count's parity flips, and is published. -/
theorem counterStep_parity {c c' : Counter} (h : counterStep c = ok ((), c')) :
    (c'.n.val % 2 = 1 ↔ ¬ c.n.val % 2 = 1) ∧ (c'.out = true ↔ c'.n.val % 2 = 1) := by
  obtain ⟨s', hs', hn, ho⟩ := ok_of_spec (Counter.tick_spec c)
  simp only [counterStep, hs', bind_ok] at h
  obtain rfl := (Prod.mk.inj (Result.ok_injective h)).2
  refine ⟨?_, ho⟩
  rw [hn, Nat.mod_mod_of_dvd _ (by rw [U32.size_eq]; decide)]
  omega

/-- A flip of the flag. -/
theorem flagStep_eq (a : Flag) : flagStep a = ok ((), ⟨!a.bit, !a.bit⟩) := by
  simp [flagStep, Flag.tick]

/-! ### The coupling, and a tick against a flip -/

/-- The coupling: the flag's bit is the count's parity, and both publish the same. -/
def Coupling : Set (Counter × Flag) :=
  {x | x.2.bit = decide (x.1.n.val % 2 = 1) ∧ x.2.out = x.1.out}

/-- The coupled runs, observed alike. -/
abbrev Obs : Set (Counter × Flag) := cplObs CounterL.outLens FlagL.outLens Coupling

/-- The flag is a function of the counter. -/
theorem obs_functional : ∀ c a a', (c, a) ∈ Obs → (c, a') ∈ Obs → a = a' := by
  rintro c ⟨b, o⟩ ⟨b', o'⟩ ⟨⟨hb, ho⟩, -⟩ ⟨⟨hb', ho'⟩, -⟩
  simp only at hb ho hb' ho'
  rw [hb, ho, hb', ho']

variable {K : Type → Type} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K]

/-- **A tick of the counter refines a flip of the flag**, under the coupling. -/
theorem tick_refines :
    ((ofRust counterStep : Comp (K Counter) Unit).run : K Counter) ≤[Obs]
      ((ofRust flagStep : Comp (K Flag) Unit).run : K Flag) := by
  rw [run_ofRust _ counterStep_ok, run_ofRust _ flagStep_ok]
  refine CoupledRef.pstep obs_functional fun c c' a a' hcc' hca hca' => ?_
  obtain ⟨hpar, hout⟩ := counterStep_parity hcc'
  obtain ⟨⟨hb, -⟩, -⟩ := hca
  obtain ⟨⟨hb', ho'⟩, -⟩ := hca'
  change flagStep a = ok ((), a')
  rw [flagStep_eq]
  simp only at hpar hout
  have h₁ : decide (c'.n.val % 2 = 1) = !decide (c.n.val % 2 = 1) := by
    by_cases hc : c.n.val % 2 = 1 <;> simp [hc, hpar]
  have h₂ : c'.out = decide (c'.n.val % 2 = 1) := by
    cases ho : c'.out <;> simp_all
  obtain ⟨b', o'⟩ := a'
  simp only at hb hb' ho'
  rw [hb, hb', ho', h₂, h₁]

/-! ### What clients see -/

variable [∀ σ, InfiniteSync (K σ) σ] [∀ σ, Subsystems (K σ) σ]

/-- **The counter implements the flag**: from a zero count and a clear flag, whatever clients see
of a thread ticking the counter, through the published bit, is something they could see of one
flipping the flag. -/
theorem counter_implements_flag :
    ⟪{s : Counter | s.n.val = 0 ∧ s.out = false} ▸
        (iter (ofRust counterStep : Comp (K Counter) Unit).run : K Counter)⟫ CounterL.outLens ≤
      ⟪{s : Flag | s.bit = false ∧ s.out = false} ▸
        (iter (ofRust flagStep : Comp (K Flag) Unit).run : K Flag)⟫ FlagL.outLens := by
  have hrun := run_ofRust (C := K Counter) _ counterStep_ok
  refine Implements.of_coupledRef CounterL.outLens FlagL.outLens Coupling
    (gD := Set.diagonal Counter ∪ stepRel counterStep ()) ?_ ?_ (AbortSplit.self _) ?_ bot_le
    ?_ (CoupledRef.iter tick_refines)
  · -- Clients writing the published bit keep the coupling.
    rintro c a u ⟨hb, -⟩ -
    exact ⟨hb, rfl⟩
  · -- From the start, a clear flag.
    rintro c ⟨hn, ho⟩
    refine ⟨⟨false, false⟩, ⟨rfl, rfl⟩, ⟨?_, ho.symm⟩, ?_⟩
    · simp [hn]
    · change c.out = false
      exact ho
  · -- The counter's steps are its ticks.
    rw [hrun]
    exact iter_pstep_le_guar subset_rfl
  · -- Every count is coupled to a flag.
    intro _ c' _ _
    exact ⟨⟨decide (c'.n.val % 2 = 1), c'.out⟩, ⟨rfl, rfl⟩, rfl⟩

/-- Over runs, the library's semantics. -/
example := @counter_implements_flag (fun σ => Obs.Cmd (Obs.Flagged.fails (Obs.Runs σ Obs.Agent)))
  _ _ _ _ _ _

end RGAeneasTest.Parity
