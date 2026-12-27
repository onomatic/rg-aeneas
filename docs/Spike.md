# Spike: from the binary to Aeneas

One function, `safe1::incr(x: &mut u32) { *x = *x + 1 }`, built for two backends and related at
each level to the one above, chained into one theorem per backend (`IncrX86.incr_chain`,
`IncrWasm.incr_chain`):

| Level | What it is | Where |
| --- | --- | --- |
| x86-64 | from `rustc 1.92.0 -C opt-level=2 -C overflow-checks=on`, transcribed from `objdump -dr` | `Spike/X86.lean`, `IncrX86.incrCode` |
| wasm32 | the same flags, `--target wasm32-unknown-unknown --emit obj`, from `wasm-tools print` | `Spike/Wasm.lean`, `IncrWasm.incrWasm` |
| Neutral | where the backends and MIR meet: graphs of nodes over variables, bytes where mapped | `Spike/Low.lean`, `Incr.incrLow`, `Incr.incrLowered` |
| MIR | Charon's ULLBC before its passes (`--print-original-ullbc`), as data, with our own meaning | `Spike/Mir.lean`, `Incr.incrBody` |
| Heap model | `llbc2lean.py` from Charon's LLBC | `Heap/Safe1/Heap.lean` |
| Aeneas | Aeneas's translation | `Heap/Safe1/Aeneas.lean` |

The idea is to build on the binary rather than on the meaning of Rust: the levels above it are
models of our choosing, defined more than Rust is where that costs nothing. Undefined behaviour
is abort (`fail .undef`), as is a wasm trap; a panic keeps its kind.

## The neutral level

The backends differ most in what is cheapest to keep concrete: x86 has flags read by a jump and
a machine stack; wasm has an operand stack, structured control, and a defined trap past the end
of memory. What they share is the neutral level, shaped as seL4's GraphLang: a function has
parameter and result variables and a graph of nodes at addresses, each a simultaneous assignment,
a load, a store, a two-way branch, or a call with argument and result variables, continuing to a
node, to `ret`, or to `err`. Unlike GraphLang, memory is shared rather than passed: bytes at the
addresses that are mapped, an unmapped one undefined. Addresses are 64 bits; wasm's are
zero-extended, so the bytes from an address never wrap, as wasm's do not. Which symbols panic,
and how, is one table keyed by the symbol's path, the hash of the build dropped (`Low.panicOf`):
the two builds' hashes differ.

Both builds lift to the same graph (`incrLow`): load the cell; if it holds all ones, call the
panic; otherwise store one more and return. MIR is lowered to the same language (`incrLowered`),
and the two graphs are compared there, as GraphLang compares the binary with the C.

## The lowering

`Lower.lower` takes a MIR body to a graph: local `i` in variables `2i` and `2i+1`, one node per
statement, an `assert` a branch to a call of the panic. Its theorem, `Lower.run_sim`, holds for
every body that passes a check (`checkBody`): locals typed (`u32`, `bool`, pointers to `u32`
cells, the pair a checked addition returns), every statement and terminator typed, and every
local read already written, per a certificate of the locals written on entry to each block. For
such a body the lowered graph does what the MIR does, on memory as the bytes say (`absMem`), the
outcome the same, panics and undefined behaviour included. The gap between MIR's typed cells and
the bytes is crossed there, once, rather than for each function; for `incr` the check is
evaluated by `decide` (`incr_wf`).

The theorem asks the graph and the MIR to agree exactly, not the graph to do anything where the
MIR is undefined: a coupled refinement holds its coupling at every step, so a link cannot use the
abstract side's abort to excuse a concrete step. The check is what makes exactness hold: in a
well-formed body the only undefined behaviour left is in memory, where the bytes are not mapped,
and there both sides fail together.

## The links

Every link but one has the same shape: a function of the concrete state under which the two
steps commute, outcomes included. `coupledRef_of_proj` turns such an equation into a coupled
refinement.

* **x86-64 ≤ neutral** (`IncrX86.callBin_low`): memory seen as mapped throughout (`pmem`). The
  binary runs by `simp`, against the cases of `incrLow` (`callLow_cases`).
* **wasm32 ≤ neutral** (`IncrWasm.callWasm_low`): memory as it is. The same, the wasm run by
  `simp` through its blocks and operand stack.
* **Lifted = lowered** (`callLow_eq_lowered`): the two graphs agree, by `simp` on each case; the
  binary's `cmp` against all ones and the MIR's overflow flag meet here (`carry_one`).
* **Neutral ≤ MIR** (`callLowered_absMem`): `Lower.run_sim` for this body. Its one assumption is
  that the cells' bytes lie apart (`Apart`): the *allocations are separate* assumption, entering
  as a hypothesis on the address map, not as undefined behaviour. Nothing about aliasing was
  needed, nor anything about bounds: a cell whose bytes are not mapped is not live above.
* **MIR ≤ heap model** (`mir_refines`). On memory without the caller's frame the two are the
  same function (`callMir_eq_callHeap`), by `simp` on each case of what the cell holds.
* **Heap model ≤ Aeneas** (`heap_refines`): `Safe1.incr_refines`, adapted to the heap model's
  call with its frame cleared after (the heap model leaves its return local live; the MIR keeps
  locals apart).

The composite couplings are the expected ones: a machine state is coupled to Aeneas's value `v`
where the four bytes at `x` hold `v` (`mem_incr_coupling`, for each backend).

## What is trusted, and what is not done

* **The transcriptions.** The instructions of both builds and the MIR are written into Lean by
  hand. Generators reading the object files' bytes and Charon's JSON would remove them.
* **The backend fragments.** Only the instructions used. On x86, of the flags only `ZF`; every
  address is mapped, so a fault is not modelled; `ret` returns without reading the return
  address, and the calling convention (`x` in `rdi`) is in the wrapper `callBin`, not the stack;
  callee-saved registers are not checked. On wasm, `i32` values only, loads and stores at offset
  `0`, and validation is assumed (a stack too short is `fail .undef`). On both, a call to a
  symbol known to panic panics: the panic table is assumed.
* **Panics at the level of threads.** Each link's equation keeps panics apart, but `ofRust` reads
  any failure as abort, so the chains in `Comp` do not.
* **One step per function.** The binaries' instructions are one step, as are the neutral and MIR
  bodies. Finer steps, and a reduction relating them, are the next question for threads.
* **The lowering's fragment.** Only the MIR the model has: no calls (the graph language has
  them; the lowering does not yet emit them), cells of `u32` only, checked addition the one
  operation. Loops are covered: the theorem holds for any well-formed body, back edges included,
  though none has been lowered yet.

## Sizes

About 140 lines for the x86 fragment, 105 for wasm's, 175 for the neutral level and 150 for the
MIR model. The lowering and its theorem are 590 lines, once for every body. The case study is 430
lines shared, from the neutral level up, and under 90 for each backend's lift and chain.

## Next

1. Generators for the data, from the object files and from Charon's JSON; Charon's types for
   the locals, and the certificate of written locals computed rather than written.
2. A loop (`halves::incr_all`), so that the lifts need a simulation with an invariant rather
   than symbolic execution of straight-line code.
3. A panic outcome in `ofRust`, so that the chains in `Comp` keep panics apart from undefined
   behaviour.
