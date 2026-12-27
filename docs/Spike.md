# Spike: from the binary to Aeneas

One function, `safe1::incr(x: &mut u32) { *x = *x + 1 }`, built for two backends and related at
each level to the one above, chained into one theorem per backend (`IncrX86.incr_chain`,
`IncrWasm.incr_chain`):

| Level | What it is | Where |
| --- | --- | --- |
| x86-64 | from `rustc 1.92.0 -C opt-level=2 -C overflow-checks=on`, transcribed from `objdump -dr` | `Spike/X86.lean`, `IncrX86.incrCode` |
| wasm32 | the same flags, `--target wasm32-unknown-unknown --emit obj`, from `wasm-tools print` | `Spike/Wasm.lean`, `IncrWasm.incrWasm` |
| Neutral | where the backends meet: locals of words, bytes where mapped, blocks | `Spike/Low.lean`, `Incr.incrLow` |
| MIR | Charon's ULLBC before its passes (`--print-original-ullbc`), as data, with our own meaning | `Spike/Mir.lean`, `Incr.incrBody` |
| Heap model | `llbc2lean.py` from Charon's LLBC | `Heap/Safe1/Heap.lean` |
| Aeneas | Aeneas's translation | `Heap/Safe1/Aeneas.lean` |

The idea is to build on the binary rather than on the meaning of Rust: the levels above it are
models of our choosing, defined more than Rust is where that costs nothing. Undefined behaviour
is abort (`fail .undef`), as is a wasm trap; a panic keeps its kind.

## The neutral level

The backends differ most in what is cheapest to keep concrete: x86 has flags read by a jump and
a machine stack; wasm has an operand stack, structured control, and a defined trap past the end
of memory. What they share is the neutral level: locals holding words, memory as bytes at the
addresses that are mapped, and blocks ending in a return, a branch, or a call that does not
return. Addresses are 64 bits; wasm's are zero-extended, so the bytes from an address never wrap,
as wasm's do not. Which symbols panic, and how, is one table keyed by the symbol's path, the
hash of the build dropped (`Low.panicOf`): the two builds' hashes differ.

Both builds lift to the same neutral program (`incrLow`): load the cell; if it holds all ones,
call the panic; otherwise store one more and return. Everything above it is proved once.

## The links

Every link but one has the same shape: a function of the concrete state under which the two
steps commute, outcomes included, panics and undefined behaviour alike. `coupledRef_of_proj`
turns such an equation into a coupled refinement.

* **x86-64 ≤ neutral** (`IncrX86.callBin_low`): memory seen as mapped throughout (`pmem`). The
  binary runs by `simp`, against the cases of the neutral program (`callLow_cases`).
* **wasm32 ≤ neutral** (`IncrWasm.callWasm_low`): memory as it is. The same, the wasm run by
  `simp` through its blocks and operand stack.
* **Neutral ≤ MIR** (`Incr.callLow_absMem`): the coupling reads typed memory off the bytes: each
  cell of a set `S`, at its address, holds the `u32` its four bytes encode, if they are mapped
  (`absMem`); otherwise it is not live. Its one assumption is that the bytes of `x` lie apart from
  every other cell's (`Apart`): the *allocations are separate* assumption, entering as a
  hypothesis on the address map, not as undefined behaviour. Nothing about aliasing was needed,
  nor anything about bounds: a cell whose bytes are not mapped is not live above.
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

## Sizes

About 140 lines for the x86 fragment, 105 for wasm's, 155 for the neutral level and 150 for the
MIR model. The case study is 355 lines shared, from the neutral level up, and under 90 for each
backend's lift and chain: adding wasm cost its fragment and one `simp` proof.

## Next

1. Generators for the data, from the object files and from Charon's JSON.
2. A loop (`halves::incr_all`), so that the lifts need a simulation with an invariant rather
   than symbolic execution of straight-line code.
3. A panic outcome in `ofRust`, so that the chains in `Comp` keep panics apart from undefined
   behaviour.
