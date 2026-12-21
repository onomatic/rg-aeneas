import Aeneas

/-!
# What Aeneas's specifications say about results

Aeneas translates safe sequential Rust to Lean functions into `Result`: interaction trees that
return a value (`ok`), fail (a panic, `fail`), or run forever (`div`). Its specifications come in
two strengths: `spec` (total: the code returns, into the postcondition) and `dspec` (partial: the
code does not fail, and returns into the postcondition if it returns).

## Main results

* `RGAeneas.ok_of_spec` : under a total specification, the code returns.
* `RGAeneas.ok_or_div_of_dspec` : under a partial one, it returns or runs forever.
-/

namespace RGAeneas

open Aeneas.Std Result

/-- Under a total specification, the code returns, into the postcondition. -/
theorem ok_of_spec {β : Type} {m : Result β} {p : β → Prop} (h : WP.spec m p) :
    ∃ y, m = ok y ∧ p y := by
  cases m with
  | ret y => exact ⟨y, rfl, (WP.spec_ok y).mp h⟩
  | vis e k => exact ((WP.spec_vis e k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

/-- Under a partial specification, the code returns, into the postcondition, or runs forever: it
does not fail. -/
theorem ok_or_div_of_dspec {β : Type} {m : Result β} {p : β → Prop} (h : WP.dspec m p) :
    (∃ y, m = ok y ∧ p y) ∨ m = Result.div := by
  cases m with
  | ret y => exact Or.inl ⟨y, rfl, (WP.dspec_ok y).mp h⟩
  | vis e k => exact ((WP.dspec_vis e k).mp h).elim
  | div => exact Or.inr rfl

end RGAeneas
