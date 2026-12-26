# Spike: from the binary to Aeneas

One function, `safe1::incr(x: &mut u32) { *x = *x + 1 }`, related at four levels, each a refinement
of the one above, chained into one theorem (`RGAeneasTest/Spike/Incr.lean`, `incr_chain`):

| Level | What it is | Where |
| --- | --- | --- |
| Binary | x86-64 from `rustc 1.92.0 -C opt-level=2 -C overflow-checks=on`, transcribed from `objdump -dr` | `Spike/X86.lean`, `incrCode` |
| MIR | Charon's ULLBC before its passes (`--print-original-ullbc`), as data, with our own meaning | `Spike/Mir.lean`, `incrBody` |
| Heap model | `llbc2lean.py` from Charon's LLBC | `Heap/Safe1/Heap.lean` |
| Aeneas | Aeneas's translation | `Heap/Safe1/Aeneas.lean` |

The idea is to build on the binary rather than on the meaning of Rust: the MIR level is a model
of our choosing, defined more than Rust is where that costs nothing. Undefined behaviour is
abort (`fail .undef`), and a panic keeps its kind.

## The links

* **Binary ≤ MIR** (`bin_refines`). The binary runs symbolically, by `simp`, to one of two
  outcomes: the four bytes at `x` are all ones and it panics on overflow, or it ends with them
  one more (`callBin_cases`). The coupling reads typed memory off the bytes: each cell of a set
  `S`, at its address, holds the `u32` its four bytes encode (`absMem`). Its one assumption is
  that the bytes of `x` lie apart from every other cell's (`Apart`): the *allocations are
  separate* assumption, entering as a hypothesis on the address map, not as undefined behaviour.
  Nothing about aliasing was needed. The panics agree exactly (`callBin_fail_iff`).
* **MIR ≤ heap model** (`mir_refines`). On memory without the caller's frame the two are the
  same function (`callMir_eq_callHeap`), by `simp` on each case of what the cell holds. This is
  translation validation by symbolic evaluation, and the most mechanical link.
* **Heap model ≤ Aeneas** (`heap_refines`): `Safe1.incr_refines`, adapted to the heap model's
  call with its frame cleared after (the heap model leaves its return local live; the MIR keeps
  locals apart).

The composite coupling is the expected one: a machine state is coupled to Aeneas's value `v`
where the four bytes at `x` hold `v` (`mem_incr_coupling`).

## What is trusted, and what is not done

* **The transcriptions.** Both the binary's instructions (from `objdump`) and the MIR (from
  Charon's printout) are written into Lean by hand. Generators reading the object file's bytes
  and Charon's JSON would remove both.
* **The x86 fragment.** Only the instructions used, and of the flags only `ZF`. `ret` returns
  without reading the return address, and the calling convention (`x` in `rdi`) is in the
  wrapper `callBin`, not the stack. Callee-saved registers are not checked. A call to
  `panic_const_add_overflow` panics with overflow: that symbol's specification is assumed.
* **Panics at the level of threads.** The links are coupled refinements of one atomic step each
  (`ofRust_coupledRef`), and `ofRust` reads any failure as abort, panics included. So the chain
  in `Comp` does not see that the binary panics exactly where the MIR does; the step functions
  do (`callBin_fail_iff`). A panic outcome of its own in `ofRust` would carry it through.
* **One step per function.** The binary's five instructions are one step, as is the MIR's
  body. Finer steps, and a reduction relating them, are the next question for threads.

## Sizes

About 150 lines for the x86 fragment, 150 for the MIR model, and 350 for the case study: 70 of
data, 45 for MIR against the heap model, 55 for the heap model against Aeneas, 90 for the binary
against the MIR, and 40 for the chain.

## Next

1. Generators for both levels' data, from the object file and from Charon's JSON.
2. A loop (`halves::incr_all`), so that the binary link needs a simulation with an invariant
   rather than symbolic execution of straight-line code.
3. A panic outcome in `ofRust`, so that the chain in `Comp` keeps panics apart from undefined
   behaviour.
