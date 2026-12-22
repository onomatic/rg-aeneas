# rg-aeneas

Rust code translated by [Aeneas](https://github.com/AeneasVerif/aeneas), as steps of concurrent
threads in [`rg-algebra`](https://github.com/onomatic/rg-algebra), with the separation logic of
[`sep-rg`](https://github.com/onomatic/sep-rg), in Lean 4 with Mathlib.

Aeneas translates safe sequential Rust to Lean functions into `Result`, which return, fail (a
panic) or run forever, and proves their specifications with its own tactics. Here such a
function on a state, `f : σ → Result (α × σ)`, runs as one atomic step of a thread
(`RGAeneas.ofRust`): where it returns, a step to the state it returns; where it runs forever,
stuttering forever; where it fails, abort. Aeneas's specifications give the step's
rely-guarantee triples, so the sequential code is verified with Aeneas and the threads with
`rg-algebra`.

Run on the part a lens focuses on (`RGAeneas.ofRustAt`), a
function's Aeneas specification gives its separation-logic specification (`ofRustAt_sl`): from
`l ↦ₐ v` with any frame, to `l ↦ₐ w`, the frame kept. Threads owning separate parts then compose
by separating conjunction, by `rg_vcgen`, with no relies or guarantees written. The parts need not
be heap cells: a lens per field of a Rust structure makes each field a part to own, and a method
that changes one field runs as that field's step (`ofRust_eq_ofRustAt`). Specifications are
families over frames, written out, with `sep-rg`'s notation for each member:
`∀ R, ⊢ₛ ⦃P * R⦄ m ⦃Q * R⦄`, and `∀ R, ⊢ₛ[owning l, R] ⦃P * R⦄ m ⦃Q * R⦄` for a step owning the
focus of `l`.

Aeneas verifies functions one at a time, each on its own state type. Two programs on different
state types, an implementation and its specification, are related here by data refinement: a
coupling between their states, each step of the one refining a step of the other
(`rg-algebra`'s `CoupledRef`), and so what clients observe of the one is something they could
observe of the other (`Implements`). Code that always returns runs as a padded step
(`run_ofRust`), which these rules compare.

| Library | What it holds |
| --- | --- |
| `RGAeneas` | The step (`ofRust`); a total triple from Aeneas's `spec` (`ofRust_rgTriple`), a partial one from its `dspec` (`ofRust_rgpTriple`); the step on a lens's focus and its separation-logic specification (`ofRustAt`, `ofRustAt_sl`); code that always returns as a padded step (`run_ofRust`) |
| `RGAeneasTest` | Two threads each running Aeneas's translation of `demo::incr` on its own counter, by relies and guarantees; code that may run forever; threads running `incr` and `mul2_add1` on cells of a shared heap, by separation logic; a Rust structure (`rust/wallet`, translated by Aeneas unchanged) whose methods each change one field, two threads on one value owning a field each; data refinement between two Rust programs (`rust/parity`), a counter publishing its parity implementing a bit that flips; each also over runs, `rg-algebra`'s semantics |

## Building

Lean `v4.36.0-rc2` and Mathlib `v4.36.0-rc2`, through `rg-algebra` and `sep-rg`. Aeneas's Lean
library, pinned to a commit, asks for Mathlib `v4.36.0` and builds unchanged on this one:

```sh
lake exe cache get
lake build
```

The Rust sources of the examples Aeneas translated are in `rust/`, with how each was translated.

Everything builds with no `sorry`s; `RGAeneasTest/Axioms.lean` checks, as it builds, that every
declaration uses no axioms beyond Lean's own.

## What is not done

Design notes are in `docs/FutureWork.md`.

- Each step asks that every step the code can take be in the guarantee, from any state; a rule
  asking it only from the precondition, as `rg-algebra`'s `Comp.FTripleS.update_lift` does, is
  not written.
- Ownership is fixed for the whole run; a lock handing a cell between threads is not done.
- The code runs as one atomic step. Code that interleaves with other threads (a reduction from
  thread-local steps), and concurrency primitives (locks, atomics) as Aeneas's opaque functions
  or effects of its interaction trees, are not done.

## Related repositories

- [`rg-algebra`](https://github.com/onomatic/rg-algebra): the rely-guarantee algebra, its
  models and program logic.
- [`sep-rg-showcase`](https://github.com/onomatic/sep-rg-showcase): worked examples.
