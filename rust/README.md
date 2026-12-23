# Rust sources

`parity`: an implementation and its specification, both in Rust: `Counter` counts up, wrapping,
and publishes whether its count is odd; `Flag` flips a bit and publishes it. Translated the same
way, into `RGAeneasTest/Parity/Generated.lean`.

`wallet`: a structure with a balance, fees and an owner, and two methods each changing one
field. Its Lean translation is `RGAeneasTest/Wallet/Generated.lean`, made with Charon 0.1.279 and
Aeneas 557eff83:

```sh
cd wallet
charon cargo --preset=aeneas
aeneas -backend lean wallet.llbc -dest out
```

## The heap model's examples

`unsafe1`: `swap_raw` swaps two values through raw pointers, and `sum` adds up `n` values from a
raw pointer, wrapping. `safe1`: `incr` and `swap` on `&mut u32`. `mixed`: a safe `swap_incr`
calling the unsafe `swap_raw`. `mixed2`: an unsafe `transfer_twice` calling the safe `transfer`
twice.

Each is translated by `tools/llbc2lean.py` from Charon's output, into
`RGAeneasTest/Heap/<Crate>/Heap.lean`, and `safe1` and `mixed2` also by Aeneas, into
`RGAeneasTest/Heap/<Crate>/Aeneas.lean`, unchanged (Charon 0.1.279, Aeneas 557eff83). For
`mixed2`, the translator reads Aeneas's output, to lift the functions Aeneas translated and make
the mixed specification of the others:

```sh
cd mixed2
charon cargo --preset=aeneas
aeneas -backend lean mixed2.llbc -dest out
cp out/Mixed2.lean ../../RGAeneasTest/Heap/Mixed2/Aeneas.lean
python3 ../../tools/llbc2lean.py mixed2.llbc mixed2.heap \
  --aeneas ../../RGAeneasTest/Heap/Mixed2/Aeneas.lean RGAeneasTest.Heap.Mixed2.Aeneas \
  > ../../RGAeneasTest/Heap/Mixed2/Heap.lean
```

and likewise, without `--aeneas`, `unsafe1`, `safe1` and `mixed`, into the namespaces
`unsafe1.heap`, `safe1.heap` and `mixed.heap`. One step per statement:

```sh
python3 ../../tools/llbc2lean.py mixed2.llbc mixed2.stmt --stmt \
  --aeneas ../../RGAeneasTest/Heap/Mixed2/Aeneas.lean RGAeneasTest.Heap.Mixed2.Aeneas \
  > ../../RGAeneasTest/Heap/Mixed2Stmt/Heap.lean
```

`halves`: the standard library's `split_at_mut` written out, a loop adding one to each element of
a slice, and a function running it on each half. One step per statement. In Aeneas's output the
library functions `split_at_mut` calls are `axiom`s, so the translator takes Aeneas's translation
of `incr_all` only, as a contract on the cells of the slice it is given:

```sh
cd halves
charon cargo --preset=aeneas
aeneas -backend lean halves.llbc -dest out
cp out/Halves.lean ../../RGAeneasTest/Heap/Halves/Aeneas.lean
python3 ../../tools/llbc2lean.py halves.llbc halves.stmt --stmt \
  --aeneas ../../RGAeneasTest/Heap/Halves/Aeneas.lean RGAeneasTest.Heap.Halves.Aeneas \
  > ../../RGAeneasTest/Heap/Halves/Heap.lean
```
