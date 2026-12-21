import SepRG
import RGAeneas.Step

/-!
# Rust code on a part of a shared state, by separation logic

Aeneas's functions see only the data they are given: safe Rust's ownership is compiled away into
passing values. Once data is shared, several threads on parts of one state, Aeneas has no logic
for who owns which part, nor for what a function leaves alone. `sep-rg` has: points-to through
any lens (`l ↦ₐ v`), specifications that are families over frames, and threads composed by
separating conjunction (`SepRG.rgTriple_par_sep`), which `rg_vcgen` applies.

Here Aeneas code runs on the part of the state a lens focuses on (`RGAeneas.ofRustAt`), and its
Aeneas specification gives the separation-logic specification of the step
(`RGAeneas.ofRustAt_sl`): from `l ↦ₐ v` with any frame, it ends in `l ↦ₐ w` for some `w` the
specification allows, the frame kept. The step owns `l`'s focus: it relies on the environment
leaving it alone, and changes nothing else.

## Main definitions

* `RGAeneas.onLens l f` : `f` on `l`'s focus, the rest of the state kept.
* `RGAeneas.ofRustAt l f` : it, as an atomic step.

## Main results

* `RGAeneas.ofRustAt_sl` : the step's separation-logic specification, from Aeneas's `spec`.
* `RGAeneas.ofRust_eq_ofRustAt` : code that touches only the focus is the step on it.

## Notation

* `⊢ₛ[owning l, R] ⦃A⦄ m ⦃b, B⦄` : `m` owns the focus of `l`, beside the frame `R`. A
  specification is the family over frames, written out: `∀ R, ⊢ₛ[owning l, R] ⦃P * R⦄ m ⦃Q * R⦄`.
-/

namespace RGAeneas

open Aeneas.Std Result
open RGAlgebra SepAlg SepRG Optics PointedResource closedResource

variable {σ β α : Type} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set σ)] [SyncSteps C σ]

/-- Any change of a focus. -/
def AnyChange {β : Type} (_ _ : β) : Prop := True

instance {β : Type} : Std.Refl (@AnyChange β) := ⟨fun _ => trivial⟩

@[simp] theorem anyChange {β : Type} (a b : β) : AnyChange a b := trivial

/-- `⊢ₛ[owning l, R] ⦃A⦄ m ⦃b, B⦄`: `m` owns the focus of `l`, beside the frame `R`: under the
environment leaving the focus alone and keeping `R`, changing only the focus, from `A` it ends in
`B` of its result `b` (`sep-rg`'s `⊢ₛ[frameRely (lensFixed l) R, lensMoves l _] ⦃A⦄ m ⦃b, B⦄`). -/
scoped syntax:lead "⊢ₛ[owning " term ", " term "] " "⦃" term "⦄ " term:55 " ⦃" ident ", " term "⦄" :
  term

/-- `⊢ₛ[owning l, R] ⦃A⦄ m ⦃B⦄`: the same, whatever the result. -/
scoped syntax:lead "⊢ₛ[owning " term ", " term "] " "⦃" term "⦄ " term:55 " ⦃" term "⦄" : term

macro_rules
  | `(⊢ₛ[owning $l, $R] ⦃$p⦄ $m ⦃$b:ident, $q⦄) =>
    `(⊢ₛ[SepRG.frameRely (SepRG.lensFixed $l) $R, SepRG.lensMoves $l RGAeneas.AnyChange]
      ⦃$p⦄ $m ⦃$b, $q⦄)
  | `(⊢ₛ[owning $l, $R] ⦃$p⦄ $m ⦃$q⦄) => `(⊢ₛ[owning $l, $R] ⦃$p⦄ $m ⦃_b, $q⦄)

/-- `f` on the focus of `l`, the rest of the state kept. -/
def onLens (l : LawfulLens σ β) (f : β → Result (α × β)) (s : σ) : Result (α × σ) := do
  let y ← f (l.get s)
  ok (y.1, l.set s y.2)

/-- Rust code translated by Aeneas, as an atomic step on the focus of `l`. -/
noncomputable def ofRustAt (l : LawfulLens σ β) (f : β → Result (α × β)) : Comp C α :=
  ofRust (onLens l f)

/-- Code that touches only the focus of `l`, `f` on it, is the step on it: a method of a Rust
structure that changes one field runs as that field's step. -/
theorem ofRust_eq_ofRustAt {g : σ → Result (α × σ)} {l : LawfulLens σ β}
    {f : β → Result (α × β)} (h : ∀ s, g s = onLens l f s) :
    (ofRust g : Comp C α) = ofRustAt l f := by
  rw [ofRustAt, show g = onLens l f from funext h]

/-- Where it returns, it wrote the focus. -/
theorem onLens_eq_ok {l : LawfulLens σ β} {f : β → Result (α × β)} {s s' : σ} {a : α}
    (h : onLens l f s = ok (a, s')) : ∃ w, f (l.get s) = ok (a, w) ∧ s' = l.set s w := by
  unfold onLens at h
  cases hx : f (l.get s) with
  | ret y =>
    rw [hx, bind_ok] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨y.2, rfl, rfl⟩
  | vis e k => simp_all
  | div => simp_all

/-- **The separation-logic specification of Aeneas code on a part of the state**: from the
focus `l ↦ₐ v`, with any frame `R`, where Aeneas's specification of `f` at `v` holds, the step ends
in `l ↦ₐ w` for some `w` it allows, with the frame. It relies on the environment leaving the
focus alone, keeping `R`, and changes only the focus. -/
theorem ofRustAt_sl [Nonempty α] {l : LawfulLens σ β} {f : β → Result (α × β)} {v : β}
    {Q : α → β → Prop} (hf : WP.spec (f v) fun y => Q y.1 y.2) :
    ∀ R, ⊢ₛ[owning l, R] ⦃(l ↦ₐ v) * R⦄ ofRustAt (C := C) l f
      ⦃a, (⨆ w, ⌜Q a w⌝ * (l ↦ₐ w)) * R⦄ := by
  intro R
  have hfix : ∀ x ∈ frameRely (lensFixed l) R, l.get x.2 = l.get x.1 :=
    fun x hx => frameRely_subset hx
  refine ofRust_rgTriple (fun x (hx : x.1 = x.2) => ⟨l.get x.1, trivial, ?_⟩)
    (fun s a s' h => ?_) (stable_of_frame stableFrame_frameRely rfl (local_pt hfix))
    (fun a => stable_of_frame stableFrame_frameRely rfl
      (local_iSup fun w => local_sep (local_pureA _) (local_pt hfix))) fun s hs => ?_
  · rw [l.set_get, hx]
  · obtain ⟨w, -, hs'⟩ := onLens_eq_ok h
    exact ⟨w, trivial, hs'⟩
  · have hv : l.get s = v := get_of_focus rfl hs
    unfold onLens
    rw [hv]
    refine WP.spec_bind hf fun y hy => ?_
    rw [WP.spec_ok]
    have hw : l.set s y.2 ∈ embed ((l ↦ₐ y.2) * R) :=
      lensWrite_subset_slRel l (fun _ => y.2) v (show (s, l.set s y.2) ∈ lensWrite l _ from rfl)
        R hs
    refine embed_mono ?_ hw
    gcongr
    exact le_iSup_of_le y.2 (pureA_sep_of hy _).ge

end RGAeneas
