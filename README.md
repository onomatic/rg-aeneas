# rg-aeneas

Rust code translated by [Aeneas](https://github.com/AeneasVerif/aeneas), as steps of concurrent
threads in [`rg-algebra`](https://github.com/onomatic/rg-algebra), with the separation logic of
[`sep-rg`](https://github.com/onomatic/sep-rg), in Lean 4 with Mathlib.

Aeneas translates Rust to Lean functions into `Result`, which return, fail (a panic) or run forever,
and proves their specifications with its own tactics. Here such a function on a state, `f : σ →
Result (α × σ)`, runs as one atomic step of a thread (`RGAeneas.ofRust`): where it returns, a step
to the state it returns; where it runs forever, stuttering forever; where it fails, abort. Aeneas's
specifications give the step's rely-guarantee triples, so the sequential code is verified with
Aeneas and the threads with `rg-algebra`.

Run on the part a lens focuses on (`RGAeneas.ofRustAt`), a
function's Aeneas specification gives its separation-logic specification (`ofRustAt_sl`): from
`l ↦ₐ v` with any frame, to `l ↦ₐ w`, the frame kept. Threads owning separate parts then compose
by separating conjunction, by `rg_vcgen`, with no relies or guarantees written. The parts need not
be heap cells: a lens per field of a Rust structure makes each field a part to own, and a method
that changes one field runs as that field's step (`ofRust_eq_ofRustAt`). Specifications are
families over frames, written out, with `sep-rg`'s notation for each member:
`∀ R, ⊢ₛ ⦃P * R⦄ m ⦃Q * R⦄`, and `∀ R, ⊢ₛ[owning l, R] ⦃P * R⦄ m ⦃Q * R⦄` for a step owning the
focus of `l`.

Two programs on different state types, an implementation and its specification, are related by
data refinement: a coupling between their states, each step of the one refining a step of the
other (`rg-algebra`'s `CoupledRef`), and so what clients observe of the one is something they
could observe of the other (`Implements`). Code that always returns runs as a padded step
(`run_ofRust`), which these rules compare.

### Experimental: a heap model from Charon's output

`RGAeneasHeap` and `tools/llbc2lean.py` are a quick and dirty translation of Rust, unsafe code
included, from Charon's output into functions on a memory of typed cells (`RGAeneas.Heap.Mem`):
raw pointers, loops, calls each in a frame of its own. It is not a semantics of Rust, and is not
meant to be trusted: it is a model to relate by refinement to Aeneas's translations above it and,
not done yet, to compiled code below it.

- The heap model of safe code refines Aeneas's translation of it, and unsafe code refines
  Aeneas's translation of safe code doing the same (`RGAeneasTest/Heap/Safe1.lean`).
- A function can run as one step, or split at its calls, a step for each call and for the code
  between, its frame passed from step to step as a value, out of other threads' reach
  (`RGAeneasTest/Heap/MixedSplit.lean`).
- Given Aeneas's output for the same crate, the translator also makes a *mixed specification*
  of each function Aeneas left as `sorry`: its own code between calls, and Aeneas's translation,
  run on the cells its references point to, for each call Aeneas translated. Nobody writes it.
  The program refines its mixed specification, which refines Aeneas-level steps, and the two
  chain (`rg-algebra`'s `CoupledRef.trans`; `RGAeneasTest/Heap/Mixed2.lean`). The cells a call
  is given being distinct is a hypothesis there: what `&mut` carries.
- Finer, with `--stmt`: one step for each statement that reads or writes memory or may panic,
  locals as Lean variables, so the translator chooses no boundaries. A call Aeneas translated is
  then many steps, and in the mixed specification Aeneas's translation is a contract on the
  cells passed to it, not a step: under others leaving them alone it changes only them, ending
  as Aeneas's code does. The steps meet the contract by `rg_vcgen`, ownership as rely and
  guarantee doing the work a claim of atomicity did (`RGAeneasTest/Heap/Mixed2Stmt.lean`).
  Loops become Lean's `repeat` and branches `if`, and slices a first cell and a length.
- A case study (`RGAeneasTest/Heap/Halves.lean`): the standard library's `split_at_mut`, written
  out with raw pointers, and a loop adding one to each element of each half. The heap loop meets
  Aeneas's translation of it as a contract on any slice's cells, by `rg_vcgen` with a
  specification of the rest of the loop; and the unsafe split and the two loops do what Aeneas's
  translation does to the whole slice, each call owning its half.
- The same, by separation logic (`RGAeneasHeap/SL.lean`, `RGAeneasTest/Heap/HalvesSL.lean`):
  each statement's small axiom comes from `ofRustAt_sl`, a segment of cells is a separating
  conjunction, `split_at_mut` splits ownership, and `rg_vcgen` carries what each call does not
  own as its frame. Without interference, where the relational version allows others to change
  other cells; in under half the proof.
- Stage 4 (`RGAeneasTest/Heap/HalvesPar.lean`): the two halves as two threads, each owning its
  half, a slice of memory as one lens. The heap loop's specification under that ownership is
  proved by `rg_vcgen` as the sequential one is: a load or store of a cell fits the segment's
  owner where its index is in bounds, which the engine asks where the call is made. The threads
  compose by `sep-rg`'s parallel rule; they are written in Lean, as they are not in the Rust.
- A spike from the binary down (`docs/Spike.md`, `RGAeneasTest/Spike/`): `safe1::incr` compiled
  to x86-64 and to wasm32, both lifted to one graph of a machine-neutral level shaped as seL4's
  GraphLang, where they meet a MIR model of our own lowered by a lowering proved once for every
  well-formed body; from there to the heap model and to Aeneas's translation, each a refinement
  of the one above, chained. The binaries are related to their bytes, not to the meaning of Rust:
  undefined behaviour is abort, and the one assumption needed was that the cell's bytes lie apart
  from every other cell's.

| Library | What it holds |
| --- | --- |
| `RGAeneas` | The step (`ofRust`); a total triple from Aeneas's `spec` (`ofRust_rgTriple`), a partial one from its `dspec` (`ofRust_rgpTriple`); the step on a lens's focus and its separation-logic specification (`ofRustAt`, `ofRustAt_sl`); code that always returns as a padded step (`run_ofRust`) |
| `RGAeneasHeap` | Experimental. The memory model (`Mem`), with frames saved as values between steps (`Mem.frame`, `Mem.restore`) and calls (`callFn`); a simulation between two translations as coupled refinement of their steps (`ofRust_coupledRef`); programs of steps passing values (`stepRuns_seq_coupledRef`), and programs agreeing step by step (`bind_diag`); a statement as a step (`exec`), and code owning cells as a contract (`owning`); the statements' separation-logic specifications, segments of cells (`seg`), Aeneas's code on a slice as a framed contract (`owning_liftSl_sl`); a segment as one lens a thread owns (`slL`), and its cells' loads and stores under that ownership (`slL_fixes_cell`, `cell_moves_slL`) |
| `RGAeneasTest` | Two threads each running Aeneas's translation of `demo::incr` on its own counter, by relies and guarantees; code that may run forever; threads running `incr` and `mul2_add1` on cells of a shared heap, by separation logic; a Rust structure (`rust/wallet`, translated by Aeneas unchanged) whose methods each change one field, two threads on one value owning a field each; data refinement between two Rust programs (`rust/parity`), a counter publishing its parity implementing a bit that flips; each also over runs, `rg-algebra`'s semantics. In `RGAeneasTest/Heap`, the heap model's examples: unsafe functions on raw pointers (`rust/unsafe1`); safe and unsafe code against Aeneas's translation (`rust/safe1`); safe code calling unsafe code (`rust/mixed`); unsafe code calling safe code, through its mixed specification (`rust/mixed2`), and again one step per statement; `split_at_mut` (`rust/halves`) |

## Building

Lean `v4.36.0-rc2` and Mathlib `v4.36.0-rc2`, through `rg-algebra` and `sep-rg`. Aeneas's Lean
library, pinned to a commit, asks for Mathlib `v4.36.0` and builds unchanged on this one:

```sh
lake exe cache get
lake build
```

The Rust sources of the examples are in `rust/`, with how each was translated.

Everything builds with no `sorry`s of ours; the one `sorry` is in Aeneas's output for
`rust/mixed2`, unchanged, the body of the function it left untranslated, which nothing uses.
`RGAeneasTest/Axioms.lean` checks, as it builds, that every declaration of `RGAeneas`,
`RGAeneasHeap` and the tests uses no axioms beyond Lean's own.

## What is not done

Design notes are in `docs/FutureWork.md`.

- Each step asks that every step the code can take be in the guarantee, from any state; a rule
  asking it only from the precondition, as `rg-algebra`'s `Comp.FTripleS.update_lift` does, is
  not written.
- Ownership is fixed for the whole run; a lock handing a cell between threads is not done.
- The heap model's open questions (compiled code, atomicity, coverage) are in
  `docs/FutureWork.md`.
- The code runs as one atomic step. Code that interleaves with other threads (a reduction from
  thread-local steps), and concurrency primitives (locks, atomics) as Aeneas's opaque functions
  or effects of its interaction trees, are not done.

## Related repositories

- [`rg-algebra`](https://github.com/onomatic/rg-algebra): the rely-guarantee algebra, its
  models and program logic.
- [`sep-rg-showcase`](https://github.com/onomatic/sep-rg-showcase): worked examples.
