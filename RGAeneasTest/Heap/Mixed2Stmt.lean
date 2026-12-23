import RGAeneasTest.Heap.Mixed2Stmt.Heap

/-!
# One step per statement: `mixed2` again

The crate of `RGAeneasTest/Heap/Mixed2.lean`, translated one step per statement that reads or
writes memory or may panic (`tools/llbc2lean.py --stmt`): `transfer` is six steps, a load, a
checked subtraction and a store for each cell, and `transfer_twice`, whose own statements touch
only locals, is its two calls.

The mixed specification of `transfer_twice` (`mixed2.stmt.transfer_twice_spec`) has, for each
call, Aeneas's `transfer` as a contract on the two cells (`RGAeneas.Heap.owning`), not as a step:
under others leaving the cells alone, it changes only them, ending as Aeneas's code leaves them.

* Linking: the six steps of `transfer`, on distinct cells, meet the contract (`transfer_refines`,
  by `rg_vcgen`); so the program refines its mixed specification (`transfer_twice_refines_spec`).
* Using it: the mixed specification meets the contract of Aeneas's `transfer` done twice
  (`spec_meets`), from the contracts alone.
* Chained (`transfer_twice_refines`).

As one step, Aeneas's `transfer` could not be refined by six: between them another thread could
see the first cell changed and not the second. As a contract it can, since under the rely no
other thread looks.
-/

open Aeneas Aeneas.Std Result
open RGAlgebra RGAeneas RGAeneas.Heap

namespace RGAeneasTest.Heap.Mixed2Stmt

variable {C : Type} [RelyGuaranteeAlgebra C] [Tests C (Set Mem)] [SyncSteps C Mem]

theorem transfer_lift_eq : mixed2.stmt.transfer_lift = lift2 mixed2.transfer := rfl

/-- **The six steps of `transfer`, on distinct cells, meet Aeneas's `transfer` as a contract on
them.** -/
theorem transfer_refines {a b : Ptr} (hab : a ≠ b) :
    (mixed2.stmt.transfer_prog a b : Comp C Unit) ≤
      owning [a, b] (mixed2.stmt.transfer_lift a b) := by
  unfold mixed2.stmt.transfer_prog owning exec
  rw [transfer_lift_eq]
  rg_vcgen
  case vc =>
    simp only [exists_lift2_ok, lift2_ok', mixed2.transfer, bind_eq_ok_iff, mem_keeps_pair,
      load32_ok, load32_ok', check_ok, check_ok', store32_ok, store32_ok', and_imp, forall_eq,
      Function.update_apply, Ne.symm hab, ite_true, ite_false, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_exists_index]
    grind

/-- **`transfer_twice` refines its mixed specification**: the calls of `transfer`, on the distinct
cells its safety contract asks for, meet Aeneas's `transfer` as a contract. -/
theorem transfer_twice_refines_spec {a b : Ptr} (hab : a ≠ b) :
    (mixed2.stmt.transfer_twice_prog a b : Comp C Unit) ≤ mixed2.stmt.transfer_twice_spec a b :=
  Comp.bind_mono (transfer_refines hab) fun _ =>
    Comp.bind_mono (transfer_refines hab) fun _ => le_rfl

/-- Aeneas's `transfer`, twice. -/
def transfer2 (x z : U32) : Result (U32 × U32) := do
  let r ← mixed2.transfer x z
  mixed2.transfer r.1 r.2

/-- **The mixed specification meets Aeneas's `transfer` done twice, as a contract on the cells**,
from the contracts of the calls alone. -/
theorem spec_meets {a b : Ptr} (hab : a ≠ b) :
    (mixed2.stmt.transfer_twice_spec a b : Comp C Unit) ≤ owning [a, b] (lift2 transfer2 a b) := by
  unfold mixed2.stmt.transfer_twice_spec owning
  rw [transfer_lift_eq]
  rg_vcgen
  case vc =>
    simp only [exists_lift2_ok, lift2_ok', transfer2, bind_eq_ok_iff, and_imp,
      forall_exists_index, forall_eq, Function.update_apply, Ne.symm hab, ite_true, ite_false,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp]
    grind

/-- **The unsafe `transfer_twice`, one step per statement, meets Aeneas's `transfer` done twice on
the cells it is given**: from where the cells hold `u32`s on which two transfers return, under
others leaving the cells alone, it changes only them, ending as two transfers leave them. -/
theorem transfer_twice_refines {a b : Ptr} (hab : a ≠ b) :
    (mixed2.stmt.transfer_twice_prog a b : Comp C Unit) ≤ owning [a, b] (lift2 transfer2 a b) :=
  (transfer_twice_refines_spec hab).trans (spec_meets hab)

end RGAeneasTest.Heap.Mixed2Stmt
