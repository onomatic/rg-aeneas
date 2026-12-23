# Future work

Design notes for what `rg-aeneas` does not do yet. Nothing here is built unless it says so.

## Guarded steps

`ofRust_rgTriple` and `ofRust_rgpTriple` ask that every step the code can take be in the
guarantee, from any state. Guarantees restricted to an invariant (`rg-algebra`'s `Comp.liftGuar`,
`RG_Locks`'s `lift_guar`) hold only from the precondition. A rule asking it only there, as
`Comp.FTripleS.update_lift` does for updates, needs a guarded form of the checked step's weakest
precondition (`le_wp_atomicRelAssert` uses the whole step relation).

## Divergence

Code that runs forever (Aeneas's `div`) runs here as stuttering forever: program steps that change
nothing, forever. Aeneas's interaction trees have no tau; `div` stands for an infinite stream of
taus, and finite taus are erased (the comments of `Aeneas/Data/Coinductive/ITree.lean` and its
README, at the pinned commit). Read as internal steps, taus are stutters, which padded steps
already absorb when finitely many (`idle ⨾ idle = idle`), so Aeneas's quotient matches; infinitely
many are a genuine infinite run, which a partial specification allows and a total one excludes.

Read as tests (`τ`, no step), infinitely many taus are `iter nil = ⊤`, abort (Zeno). That reading
merges running forever with panicking, which Aeneas keeps apart (`dspec` allows the first, not
the second), and would leave no partial specification for code that may loop, a spinlock say. If
Aeneas's authors read `div` otherwise, this is the place to change (`RGAeneas.ofRust`).

## Code that interleaves: interpreting interaction trees

`ofRust` runs a whole function as one atomic step, which is right for code on data the thread
owns. Code that synchronises with other threads (locks, atomics) needs steps inside it. Aeneas's
`Result` is an interaction tree whose only event is failure; with more events (Aeneas's opaque
functions, or an effect for each primitive), a tree is interpreted in `Comp` by a handler: return
to return, `div` to stuttering forever, an event to the handler's command and the rest of the
tree. `Comp`'s loops already give the right infinite runs.

The obligation is that interpreting a recursive function (`partial_fixpoint`, a least fixpoint in
the approximation order, `div` at the bottom) gives the program Aeneas's proofs speak of. The
orders differ: `Comp` is ordered by refinement, its loops are greatest fixpoints, and the
interpretation does not even preserve the order (`div ≤ ok a`, but stuttering forever does not
refine returning `a`). No fixpoint-transfer theorem applies for free.

The cheaper route: Aeneas's specifications are parameterised by an effect weakest precondition
(`EffectWP`). Give one whose meaning for each event is its rely-guarantee step specification;
then Aeneas's own fixpoint induction (`dspec_induction`) does the recursion on its side, and what
is left is one soundness theorem, that a tree meeting its partial specification interprets below
the corresponding `Comp` specification, by coinduction in `Comp` (`iter_induct`) with the
specification as the invariant. With it, the interpretation itself and its law for `bind`. About
a week.

## Reduction: sequential code that is not atomic

Short of events, Rust code on thread-local state interleaves with other threads harmlessly: a run
of steps on what the thread owns refines one atomic step, when the rely leaves that state alone.
Stated with `rg-algebra`'s frame rule (`CoupledRefS.keep`) or `sep-rg`'s footprints, this would
justify `ofRust` for code that is not run atomically.

## Separation logic beyond fixed cells

`RGAeneasTest/SLCells.lean` gives each thread a cell of a shared heap, owned for the whole run.
Ownership that moves, a lock handing a cell from one thread to another, needs the lock as an
event (above) and `sep-rg`'s sharing (`SepRG.Sharing`).

## The heap model

`RGAeneasHeap` and `tools/llbc2lean.py` are experimental: a heap model of Rust translated from
Charon's output, related by refinement to Aeneas's translations. Open:

- **Compiled code.** The model is meant to be checked against binaries by refinement, so that
  neither the translator nor a compiler is trusted. No model of machine code is related to it
  yet; that refinement is also where the granularity of steps is checked.
- **Atomicity.** By default a function, or the code between its calls, runs as one atomic step.
  That is right where no other thread can touch the cells it uses, which is an ownership
  argument not made there. With `--stmt`, each statement touching memory is a step, and a call
  Aeneas translated meets Aeneas's translation as a contract owning the cells passed, by rely
  and guarantee (`RGAeneasTest/Heap/Mixed2Stmt.lean`): that argument, made. What is left is to
  derive the coarser translations from it, a lemma reducing steps on owned cells to one, so that
  coarse steps are proved rather than chosen.
- **The case study's threads.** `RGAeneasTest/Heap/HalvesPar.lean` runs the two halves as two
  threads written in Lean: Rust's own threads (`std::thread::scope`, say) are not translated.
  The heap loop's specification under ownership of its segment comes through its relational
  linking proof, as `rg_vcgen`'s separation-logic engine does not check a store's guarantee
  from where its index is in bounds; and the two threads are named (`incrBoth`), so that the
  engine takes their composition by its proved specification rather than each thread by the
  sequential one also registered.
- **Segments in the entailment.** `rg_vcgen`'s entailment splits structures held through lenses,
  not segments of cells along a list; so a loop's invariant holds the next cell apart
  (`HalvesSL.incr_all_sl`), and joining a cell to a segment, or two segments, is left to the
  proof (`seg_append`). Teaching the entailment `seg_append`, or making a segment a lens, would
  close those too.
- **Concurrency.** The examples run one thread. Unsafe code shared between threads, and atomic
  operations (calls carrying their memory ordering, of which interleaving fits sequentially
  consistent ones), are not done.
- **Automation.** The lemmas linking a function's heap translation to Aeneas's, and those of the
  code between calls, are `simp` proofs of one shape, which the translator or a tactic could
  make.
- **Coverage.** `u32`, `usize`, `bool` and pointers only; no structures, enumerations, slices or
  generics. Only calls at the top of a function's body split it. A pointer to a caller's local,
  passed to a call, points into a frame that is out of memory while the callee runs, and is not
  detected. Functions calling each other recursively are not ordered. The lifting of Aeneas's
  translations takes `u32` and references to `u32` returning nothing, and reads Aeneas's output
  by the shape it had here: a reference `&mut` passed in and given back in a tuple, in order.
  `--stmt` takes `u32` cells, slices of them, `usize` and `bool`, loops (`repeat`, `break` and
  `continue` of the innermost loop) and `if`, and a few library functions on slices and raw
  pointers, modelled without their safety conditions (`from_raw_parts_mut` and `add` check
  nothing); no local whose address is taken (which would need to be a cell). Aeneas's
  translations are lifted for functions of `u32`s and `&mut u32`s, and of one `&mut [u32]`
  (`liftSl`), on the cells of the slice; one using a function Aeneas's output declares as an
  `axiom` is taken as not translated.
