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
