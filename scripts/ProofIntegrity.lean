module

import Lean

/-! Audit public and private declarations from the project modules and Palomar proofs.
Run this client with `lake env lean -DwarningAsError=true scripts/ProofIntegrity.lean`. -/
open Lean

run_cmd Lean.withEnv (← Lean.importModules #[`Solution] {} (level := .private)) do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  let mut modules : NameSet := {}
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if let some info := env.header.modules[idx]? then
        if info.module.getRoot == `QIS || info.module == `Solution then
          modules := modules.insert info.module
          for axiomName in ← collectAxioms name do
            unless allowed.contains axiomName do
              throwError "{name} depends on unapproved axiom {axiomName}"
          checked := checked + 1
  unless modules.contains `Solution && modules.contains `QIS.PolynomialWitness do
    throwError "The public entry point does not import the polynomial witness"
  unless (env.getModuleIdx? `QIS.IndependentProducts).isSome && modules.contains `QIS.IndependentProduct.Examples do
    throwError "The public entry point does not reach the independent-product results"
  logInfo m!"Checked the axiom dependencies of {checked} declarations in {modules.toList.length} project modules."
