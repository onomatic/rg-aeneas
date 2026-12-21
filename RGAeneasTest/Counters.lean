import RGAeneas
import Obs

/-!
# Two threads, each running Rust code on its own counter

`demo::incr` from Aeneas's demo (`tests/src/demo.rs`), as Aeneas translates it: add one, failing
on overflow. Two threads each run it, atomically, on their own counter. From both counters zero,
both end one, and no thread panics: each thread's step from Aeneas's specification of `incr`,
proved with Aeneas's `step` tactic, and the threads composed by the rely-guarantee rule.
-/

namespace RGAeneasTest.Counters

open Aeneas Aeneas.Std Result
open RGAlgebra RGAeneas

/-- `demo::incr`, as Aeneas translates it. -/
def incr (x : Std.U32) : Result Std.U32 := do
  x + 1#u32

/-- `incr` adds one, when it does not overflow. -/
theorem incr_spec (x : U32) (h : x.val + 1 ≤ U32.max) : incr x ⦃ y => y.val = x.val + 1 ⦄ := by
  unfold incr
  step
  simp_all

/-- Thread 0's step: increment the first counter. -/
def incrFst (s : U32 × U32) : Result (Unit × (U32 × U32)) := do
  let x ← incr s.1
  ok ((), (x, s.2))

/-- Thread 1's step: increment the second counter. -/
def incrSnd (s : U32 × U32) : Result (Unit × (U32 × U32)) := do
  let x ← incr s.2
  ok ((), (s.1, x))

theorem incrFst_snd {s s' : U32 × U32} {a : Unit} (h : incrFst s = ok (a, s')) :
    s'.2 = s.2 := by
  unfold incrFst at h
  cases hx : incr s.1 with
  | ret x =>
    rw [hx, bind_ok] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    rfl
  | vis e k => simp_all
  | div => simp_all

theorem incrSnd_fst {s s' : U32 × U32} {a : Unit} (h : incrSnd s = ok (a, s')) :
    s'.1 = s.1 := by
  unfold incrSnd at h
  cases hx : incr s.2 with
  | ret x =>
    rw [hx, bind_ok] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    rfl
  | vis e k => simp_all
  | div => simp_all

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set (U32 × U32))]
  [SyncSteps C (U32 × U32)]

/-- What thread 0 leaves alone, and thread 1 relies on: the first counter. -/
abbrev KeepFst : Set ((U32 × U32) × (U32 × U32)) := relPre Prod.fst (Set.diagonal U32)

/-- The second counter. -/
abbrev KeepSnd : Set ((U32 × U32) × (U32 × U32)) := relPre Prod.snd (Set.diagonal U32)

/-- Thread 0 relies on the first counter being left alone, and leaves the second alone. -/
theorem thread0 :
    Comp.RGTriple KeepFst KeepSnd {s : U32 × U32 | s.1.val = 0}
      (ofRust (C := C) incrFst) fun _ => {s | s.1.val = 1} := by
  refine ofRust_rgTriple (fun x (hx : x.1 = x.2) => show x.1.2 = x.2.2 by rw [hx])
    (fun _ _ _ h => (incrFst_snd h).symm) (fun x (hx : x.1.1 = x.2.1) h => ?_)
    (fun _ x (hx : x.1.1 = x.2.1) h => ?_) fun s hs => ?_
  · change x.2.1.val = 0; rw [← hx]; exact h
  · change x.2.1.val = 1; rw [← hx]; exact h
  · unfold incrFst
    have hs : s.1.val = 0 := hs
    step with incr_spec
    change x.val = 1
    omega

/-- Thread 1, symmetrically. -/
theorem thread1 :
    Comp.RGTriple KeepSnd KeepFst {s : U32 × U32 | s.2.val = 0}
      (ofRust (C := C) incrSnd) fun _ => {s | s.2.val = 1} := by
  refine ofRust_rgTriple (fun x (hx : x.1 = x.2) => show x.1.1 = x.2.1 by rw [hx])
    (fun _ _ _ h => (incrSnd_fst h).symm) (fun x (hx : x.1.2 = x.2.2) h => ?_)
    (fun _ x (hx : x.1.2 = x.2.2) h => ?_) fun s hs => ?_
  · change x.2.2.val = 0; rw [← hx]; exact h
  · change x.2.2.val = 1; rw [← hx]; exact h
  · unfold incrSnd
    have hs : s.2.val = 0 := hs
    step with incr_spec
    change x.val = 1
    omega

/-- **Two threads, each running `demo::incr` on its own counter**, from both counters zero, end
with both one, and no thread panics. -/
theorem two_incr [InfiniteSync C (U32 × U32)] :
    Comp.RGTriple (Set.diagonal (U32 × U32)) Set.univ ({s | s.1.val = 0} ∩ {s | s.2.val = 0})
      (Comp.par (ofRust (C := C) incrFst) (ofRust incrSnd))
      fun _ => {s | s.1.val = 1} ∩ {s | s.2.val = 1} := by
  -- The threads first: matching the postcondition before them is slow.
  have h := Comp.RGTriple.par (r := Set.diagonal (U32 × U32)) (g := Set.univ)
    (thread0 (C := C)) (thread1 (C := C))
    (Set.union_subset (fun x (hx : x.1 = x.2) => show x.1.1 = x.2.1 by rw [hx]) subset_rfl)
    (Set.union_subset (fun x (hx : x.1 = x.2) => show x.1.2 = x.2.2 by rw [hx]) subset_rfl)
    (Set.subset_univ _)
  exact h

/-- Over runs, the library's semantics. -/
example : Comp.RGTriple (Set.diagonal (U32 × U32)) Set.univ
    ({s | s.1.val = 0} ∩ {s | s.2.val = 0})
    (Comp.par (ofRust (C := Obs.Cmd (Obs.Flagged.fails (Obs.Runs (U32 × U32) Obs.Agent))) incrFst)
      (ofRust incrSnd))
    fun _ => {s | s.1.val = 1} ∩ {s | s.2.val = 1} :=
  two_incr

end RGAeneasTest.Counters
