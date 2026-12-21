import RGAeneas
import Obs

/-!
# Rust code on cells of a shared heap, by separation logic

Two functions from Aeneas's demo (`tests/src/demo.rs`), as Aeneas translates them: `incr`, adding
one, and `mul2_add1`, doubling and adding one, each failing on overflow. Their specifications are
Aeneas's, proved with its `step` tactic. Here they run on cells of a heap shared by threads: one
thread bumps cell 0, another doubles cell 1. Each owns its cell (`funLens i ↦ₐ v`); Aeneas's
specification gives its separation-logic specification (`RGAeneas.ofRustAt_sl`), and the two
compose by separating conjunction, with any frame for the rest of the heap: `rg_vcgen` applies
the parallel rule of separation logic. Nobody writes a rely or a guarantee.
-/

namespace RGAeneasTest.SLCells

open Aeneas Aeneas.Std Result
open RGAlgebra SepAlg SepRG Optics PointedResource closedResource RGAeneas

/-- `demo::incr`, as Aeneas translates it. -/
def incr (x : Std.U32) : Result Std.U32 := do
  x + 1#u32

/-- `demo::mul2_add1`, as Aeneas translates it. -/
def mul2_add1 (x : Std.U32) : Result Std.U32 := do
  let i ← x + x
  i + 1#u32

/-- Aeneas's specification of `incr`. -/
theorem incr_spec (x : U32) (h : x.val + 1 ≤ U32.max) : incr x ⦃ y => y.val = x.val + 1 ⦄ := by
  unfold incr
  step
  simp_all

/-- Aeneas's specification of `mul2_add1` (`tests/lean/Demo/Properties.lean`). -/
theorem mul2_add1_spec (x : U32) (h : 2 * x.val + 1 ≤ U32.max) :
    mul2_add1 x ⦃ y => y.val = 2 * x.val + (1 : Nat) ⦄ := by
  unfold mul2_add1
  step as ⟨i⟩
  step as ⟨i'⟩
  scalar_tac

/-- A function of a value, as a step on the cell holding it. -/
def onCell (f : U32 → Result U32) (x : U32) : Result (Unit × U32) := do
  let y ← f x
  ok ((), y)

/-- The shared state: a heap of cells. -/
abbrev Heap := ℕ → U32

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set Heap)] [SyncSteps C Heap]

/-- Bump cell `i`, running `incr`. -/
noncomputable def bumpCell (i : ℕ) : Comp C Unit := ofRustAt (funLens i) (onCell incr)

/-- Double cell `i` and add one, running `mul2_add1`. -/
noncomputable def doubleCell (i : ℕ) : Comp C Unit := ofRustAt (funLens i) (onCell mul2_add1)

/-- Bumping a cell holding 0 leaves it holding 1, whatever else the heap holds. -/
@[rg_spec]
theorem bumpCell_sl (i : ℕ) :
    ∀ R, Comp.RGTriple (frameRely (lensFixed (funLens i)) R) (lensMoves (funLens i) AnyChange)
      (embed ((funLens i ↦ₐ 0#u32) * R)) (bumpCell (C := C) i)
      fun _ => embed ((⨆ w : U32, ⌜w.val = 1⌝ * (funLens i ↦ₐ w)) * R) :=
  ofRustAt_sl (Q := fun _ (w : U32) => w.val = 1) (by
    unfold onCell
    step with incr_spec
    simp_all)

/-- Doubling a cell holding 3 and adding one leaves it holding 7, whatever else the heap holds. -/
@[rg_spec]
theorem doubleCell_sl (i : ℕ) :
    ∀ R, Comp.RGTriple (frameRely (lensFixed (funLens i)) R) (lensMoves (funLens i) AnyChange)
      (embed ((funLens i ↦ₐ 3#u32) * R)) (doubleCell (C := C) i)
      fun _ => embed ((⨆ w : U32, ⌜w.val = 7⌝ * (funLens i ↦ₐ w)) * R) :=
  ofRustAt_sl (Q := fun _ (w : U32) => w.val = 7) (by
    unfold onCell
    step with mul2_add1_spec
    simp_all)

variable [InfiniteSync C Heap]

/-- **Two threads on two cells of a shared heap**: from cell 0 holding 0 and cell 1 holding 3,
beside any frame, bumping cell 0 in parallel with doubling cell 1 ends with them holding 1 and 7,
the frame kept, and no thread panics. -/
theorem bump_and_double :
    ∀ R, Comp.RGTriple (Set.diagonal Heap) Set.univ
      (embed ((funLens 0 ↦ₐ 0#u32) * (funLens 1 ↦ₐ 3#u32) * R))
      (Comp.par (bumpCell (C := C) 0) (doubleCell 1))
      fun _ => embed ((⨆ w : U32, ⌜w.val = 1⌝ * (funLens 0 ↦ₐ w)) *
        (⨆ w : U32, ⌜w.val = 7⌝ * (funLens 1 ↦ₐ w)) * R) := by
  rg_vcgen
  -- `rg_vcgen` leaves the threads' results, elements of `Unit`, to name.
  all_goals exact ()

/-- Over runs, the library's semantics. -/
example : ∀ R, Comp.RGTriple (Set.diagonal Heap) Set.univ
    (embed ((funLens 0 ↦ₐ 0#u32) * (funLens 1 ↦ₐ 3#u32) * R))
    (Comp.par (bumpCell (C := Obs.Cmd (Obs.Flagged.fails (Obs.Runs Heap Obs.Agent))) 0)
      (doubleCell 1))
    fun _ => embed ((⨆ w : U32, ⌜w.val = 1⌝ * (funLens 0 ↦ₐ w)) *
      (⨆ w : U32, ⌜w.val = 7⌝ * (funLens 1 ↦ₐ w)) * R) :=
  bump_and_double

end RGAeneasTest.SLCells
