import RGAeneas
import RGAeneasTest.Wallet.Generated
import Obs

/-!
# A Rust structure, field by field

`rust/wallet/src/lib.rs` defines a structure, `Wallet`, with a balance, the fees charged so far
and an owner, and two methods: `deposit` adds to the balance, `charge` doubles the fees and adds
one. `RGAeneasTest/Wallet/Generated.lean` is Aeneas's translation, unchanged (Charon 0.1.279,
Aeneas 557eff83):

    charon cargo --preset=aeneas
    aeneas -backend lean wallet.llbc

Separation logic needs no heap: a lens per field (`balanceL`, `feesL`, `ownerL`) makes each
field a part of the state to own, `balanceL ↦ₐ b` say. Each method changes only its field
(`depositStep_eq`, `chargeStep_eq`, by unfolding Aeneas's code), so it runs as that field's step
(`RGAeneas.ofRust_eq_ofRustAt`), and Aeneas's specification of what it does to the field gives
its separation-logic specification, framing the other fields. Then two threads, one depositing
and one charging, on the same wallet, compose by separating conjunction (`rg_vcgen`), and the
owner, in the frame, is untouched.
-/

namespace RGAeneasTest.Wallet

open Aeneas Aeneas.Std Result
open RGAlgebra SepAlg SepRG Optics PointedResource closedResource RGAeneas
open _root_.wallet

/-! ### The fields, as lenses -/

/-- The balance. -/
def balanceL : LawfulLens Wallet U32 where
  get s := s.balance
  set s v := { s with balance := v }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The fees. -/
def feesL : LawfulLens Wallet U32 where
  get s := s.fees
  set s v := { s with fees := v }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The owner. -/
def ownerL : LawfulLens Wallet U64 where
  get s := s.owner
  set s v := { s with owner := v }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-! ### Each method touches one field -/

/-- `deposit`, as a step of a thread. -/
def depositStep (amount : U32) (s : Wallet) : Result (Unit × Wallet) := do
  let s' ← s.deposit amount
  ok ((), s')

/-- `charge`, as a step of a thread. -/
def chargeStep (s : Wallet) : Result (Unit × Wallet) := do
  let s' ← s.charge
  ok ((), s')

/-- What `deposit` does to the balance. -/
def depositBalance (amount b : U32) : Result (Unit × U32) := do
  let i ← b + amount
  ok ((), i)

/-- What `charge` does to the fees. -/
def chargeFees (f : U32) : Result (Unit × U32) := do
  let i ← 2#u32 * f
  let i1 ← i + 1#u32
  ok ((), i1)

/-- `deposit` changes only the balance. -/
theorem depositStep_eq (amount : U32) (s : Wallet) :
    depositStep amount s = onLens balanceL (depositBalance amount) s := by
  simp [depositStep, onLens, depositBalance, Wallet.deposit, balanceL]

/-- `charge` changes only the fees. -/
theorem chargeStep_eq (s : Wallet) : chargeStep s = onLens feesL chargeFees s := by
  simp [chargeStep, onLens, chargeFees, Wallet.charge, feesL]

/-! ### What they do, by Aeneas's `step` -/

theorem depositBalance_spec (amount b : U32) (h : b.val + amount.val ≤ U32.max) :
    depositBalance amount b ⦃ y => y.2.val = b.val + amount.val ⦄ := by
  unfold depositBalance
  step
  simp_all

theorem chargeFees_spec (f : U32) (h : 2 * f.val + 1 ≤ U32.max) :
    chargeFees f ⦃ y => y.2.val = 2 * f.val + 1 ⦄ := by
  unfold chargeFees
  step as ⟨i⟩
  step as ⟨i'⟩
  simp_all

/-! ### Per field, by separation logic -/

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set Wallet)] [SyncSteps C Wallet]

/-- Depositing, as a thread's step. -/
noncomputable def deposit (amount : U32) : Comp C Unit := ofRust (depositStep amount)

/-- Charging, as a thread's step. -/
noncomputable def charge : Comp C Unit := ofRust chargeStep

/-- **Depositing owns the balance**: from the balance `b`, with any frame (the other fields, say),
it ends with the balance `b + amount`, the frame kept. -/
theorem deposit_sl (amount b : U32) (h : b.val + amount.val ≤ U32.max) :
    ∀ R, Comp.RGTriple (frameRely (lensFixed balanceL) R) (lensMoves balanceL AnyChange)
      (embed ((balanceL ↦ₐ b) * R)) (deposit (C := C) amount)
      fun _ => embed ((⨆ w : U32, ⌜w.val = b.val + amount.val⌝ * (balanceL ↦ₐ w)) * R) := by
  have e : (deposit amount : Comp C Unit) = ofRustAt balanceL (depositBalance amount) :=
    ofRust_eq_ofRustAt (depositStep_eq amount)
  rw [e]
  exact ofRustAt_sl (C := C) (l := balanceL) (f := depositBalance amount)
    (Q := fun _ w => w.val = b.val + amount.val) (depositBalance_spec amount b h)

/-- **Charging owns the fees**: from the fees `f`, with any frame, it ends with the fees
`2 f + 1`, the frame kept. -/
theorem charge_sl (f : U32) (h : 2 * f.val + 1 ≤ U32.max) :
    ∀ R, Comp.RGTriple (frameRely (lensFixed feesL) R) (lensMoves feesL AnyChange)
      (embed ((feesL ↦ₐ f) * R)) (charge (C := C))
      fun _ => embed ((⨆ w : U32, ⌜w.val = 2 * f.val + 1⌝ * (feesL ↦ₐ w)) * R) := by
  have e : (charge : Comp C Unit) = ofRustAt feesL chargeFees := ofRust_eq_ofRustAt chargeStep_eq
  rw [e]
  exact ofRustAt_sl (C := C) (l := feesL) (f := chargeFees)
    (Q := fun _ w => w.val = 2 * f.val + 1) (chargeFees_spec f h)

/-! ### Two threads on one wallet -/

@[rg_spec]
theorem deposit_five_sl :
    ∀ R, Comp.RGTriple (frameRely (lensFixed balanceL) R) (lensMoves balanceL AnyChange)
      (embed ((balanceL ↦ₐ 10#u32) * R)) (deposit (C := C) 5#u32)
      fun _ => embed ((⨆ w : U32, ⌜w.val = 15⌝ * (balanceL ↦ₐ w)) * R) :=
  deposit_sl 5#u32 10#u32 (by scalar_tac)

@[rg_spec]
theorem charge_three_sl :
    ∀ R, Comp.RGTriple (frameRely (lensFixed feesL) R) (lensMoves feesL AnyChange)
      (embed ((feesL ↦ₐ 3#u32) * R)) (charge (C := C))
      fun _ => embed ((⨆ w : U32, ⌜w.val = 7⌝ * (feesL ↦ₐ w)) * R) :=
  charge_sl 3#u32 (by scalar_tac)

variable [InfiniteSync C Wallet]

/-- **Depositing and charging, in parallel, on one wallet**: from the balance 10 and the fees 3,
with any frame, depositing 5 beside charging ends with the balance 15 and the fees 7, the frame
kept. Each thread owns its field. -/
theorem deposit_and_charge :
    ∀ R, Comp.RGTriple (Set.diagonal Wallet) Set.univ
      (embed ((balanceL ↦ₐ 10#u32) * (feesL ↦ₐ 3#u32) * R))
      (Comp.par (deposit (C := C) 5#u32) charge)
      fun _ => embed ((⨆ w : U32, ⌜w.val = 15⌝ * (balanceL ↦ₐ w)) *
        (⨆ w : U32, ⌜w.val = 7⌝ * (feesL ↦ₐ w)) * R) := by
  rg_vcgen
  -- `rg_vcgen` leaves the threads' results, elements of `Unit`, to name.
  all_goals exact ()

/-- The owner, in the frame, is untouched. -/
theorem deposit_and_charge_owner (o : U64) :
    Comp.RGTriple (Set.diagonal Wallet) Set.univ
      (embed ((balanceL ↦ₐ 10#u32) * (feesL ↦ₐ 3#u32) * (ownerL ↦ₐ o)))
      (Comp.par (deposit (C := C) 5#u32) charge)
      fun _ => embed ((⨆ w : U32, ⌜w.val = 15⌝ * (balanceL ↦ₐ w)) *
        (⨆ w : U32, ⌜w.val = 7⌝ * (feesL ↦ₐ w)) * (ownerL ↦ₐ o)) :=
  deposit_and_charge _

/-- Over runs, the library's semantics. -/
example (o : U64) : Comp.RGTriple (Set.diagonal Wallet) Set.univ
    (embed ((balanceL ↦ₐ 10#u32) * (feesL ↦ₐ 3#u32) * (ownerL ↦ₐ o)))
    (Comp.par (deposit (C := Obs.Cmd (Obs.Flagged.fails (Obs.Runs Wallet Obs.Agent))) 5#u32)
      charge)
    fun _ => embed ((⨆ w : U32, ⌜w.val = 15⌝ * (balanceL ↦ₐ w)) *
      (⨆ w : U32, ⌜w.val = 7⌝ * (feesL ↦ₐ w)) * (ownerL ↦ₐ o)) :=
  deposit_and_charge_owner o

end RGAeneasTest.Wallet
