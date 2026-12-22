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
