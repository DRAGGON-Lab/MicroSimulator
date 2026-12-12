import Lean.Elab.Command
import Lean.Util.CollectAxioms
import MicroSimulator
import Numerics

/-!
# The axioms of the library

Fails when a declaration of `Numerics` or `MicroSimulator` depends on an axiom other than the three
that Mathlib rests on. A `sorry` is the axiom `sorryAx`, and `native_decide` adds an axiom of its
own, so neither passes.

  `lake env lean scripts/check_axioms.lean`
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants.map₁.toList do
    let some index := env.getModuleIdxFor? name | continue
    unless [`Numerics, `MicroSimulator].contains env.header.moduleNames[index.toNat]!.getRoot do
      continue
    checked := checked + 1
    let others := (← liftCoreM (collectAxioms name)).filter (!allowed.contains ·)
    unless others.isEmpty do
      logError m!"{name} depends on {others}"
  if checked = 0 then
    logError "no declaration of the library was found"
  logInfo m!"checked the axioms of {checked} declarations"
