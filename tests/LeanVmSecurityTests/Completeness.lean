/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.FinalMemory
public import LeanVmSecurity.Prover.RowConstraints
public import LeanVmSecurity.Prover.WitnessCompleteness
meta import LeanVmSecurity.Prover.FinalMemory
meta import LeanVmSecurity.Prover.RowConstraints
meta import LeanVmSecurity.Prover.WitnessCompleteness
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-! Kernel-trust checks for universal instruction, memory and natural-counter completeness. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (name, _) in env.constants.toList do
    if name.toString.startsWith "LeanVmSecurity.Prover." then
      for axiomName in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
          throwError "Unapproved axiom {axiomName} in {name}"
