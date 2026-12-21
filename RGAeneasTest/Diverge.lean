import RGAeneas
import Obs

/-!
# Rust code that may run forever

`simple_diverge`, from Aeneas's tests (`Aeneas/Tactic/Step/Tests/DspecInduction.lean` in its
Lean library): it returns 10 from 0, and runs forever otherwise. Only its partial specification
holds, proved by Aeneas's fixpoint induction; it gives the step's partial triple, which running
forever meets.
-/

namespace RGAeneasTest.Diverge

open Aeneas Aeneas.Std Result
open RGAlgebra RGAeneas

/-- Returns 10 from 0; from anything else, runs forever. -/
def simpleDiverge (x : I32) : Result I32 := do
  if x = 0#i32
  then ok 10#i32
  else
    let i1 ← 1#i32 + 1#i32
    simpleDiverge i1
partial_fixpoint

theorem simpleDiverge_dspec (x : I32) : WP.dspec (simpleDiverge x) fun y => y = 10#i32 := by
  revert x
  dspec_induction simpleDiverge
  intros
  simp only
  split
  · simp [*]
  · step
    step
    simp [*]

/-- A thread's step: run `simpleDiverge` on the shared cell. -/
def divergeStep (s : I32) : Result (Unit × I32) := do
  let y ← simpleDiverge s
  ok ((), y)

/-- **Code that may run forever, as a step**: alone, from any state, if the step returns, the cell
holds 10. From a nonzero cell it runs forever, which a partial triple allows. -/
theorem divergeStep_rgp {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set I32)]
    [SyncSteps C I32] :
    Comp.RGPTriple (Set.diagonal I32) Set.univ Set.univ (ofRust (C := C) divergeStep)
      fun _ => {s | s = 10#i32} := by
  refine ofRust_rgpTriple (Set.subset_univ _) (fun _ _ _ _ => trivial)
    (fun _ _ _ => trivial) (fun _ x (hx : x.1 = x.2) h => ?_) fun s _ => ?_
  · rw [← hx]; exact h
  · unfold divergeStep
    exact WP.dspec_bind (simpleDiverge_dspec s) fun y hy => by simp [hy]

/-- Over runs, the library's semantics. -/
example : Comp.RGPTriple (Set.diagonal I32) Set.univ Set.univ
    (ofRust (C := Obs.Cmd (Obs.Flagged.fails (Obs.Runs I32 Obs.Agent))) divergeStep)
    fun _ => {s | s = 10#i32} :=
  divergeStep_rgp

end RGAeneasTest.Diverge
