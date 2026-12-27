import RGAeneasTest.Counters
import RGAeneasTest.Diverge
import RGAeneasTest.SLCells
import RGAeneasTest.Wallet
import RGAeneasTest.Parity
import RGAeneasTest.Heap.Unsafe1
import RGAeneasTest.Heap.Safe1
import RGAeneasTest.Heap.Mixed
import RGAeneasTest.Heap.MixedSplit
import RGAeneasTest.Heap.Mixed2
import RGAeneasTest.Heap.Mixed2Stmt
import RGAeneasTest.Heap.Halves
import RGAeneasTest.Heap.HalvesSL
import RGAeneasTest.Heap.HalvesPar
import RGAeneasTest.Spike.IncrX86
import RGAeneasTest.Spike.IncrWasm

/-!
# What the package rests on

Every declaration of `RGAeneas` and its tests uses no axioms beyond Lean's own three: `propext`,
`Classical.choice` and `Quot.sound`. No `sorry` (which would show as `sorryAx`) and no
`native_decide` (`Lean.ofReduceBool`).
-/

open Lean Elab Command in
/-- Check that every declaration under `RGAeneas` and `RGAeneasTest` uses only Lean's standard
axioms. -/
elab "#check_rg_aeneas_axioms" : command => do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n : Nat := 0
  let mut ok := true
  for (decl, _) in env.constants.toList do
    let inPackage := (`RGAeneas).isPrefixOf decl || (`RGAeneasTest).isPrefixOf decl
    unless inPackage && !decl.isInternal do continue
    n := n + 1
    let axs ← liftCoreM <| collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        logError m!"{decl} depends on {ax}"
        ok := false
  if ok then logInfo m!"{n} declarations, using only propext, Classical.choice and Quot.sound"

#check_rg_aeneas_axioms
