/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.BranchStep
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-! Conditional jump decomposition uses only kernel-checked VM semantics. -/

open Lean Elab Command in
run_cmd do
  for name in [``LeanVmSecurity.Recursion.GuestReader.BranchStep.execute_taken,
      ``LeanVmSecurity.Recursion.GuestReader.BranchStep.jump_split] do
    for axiomName in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unapproved axiom {axiomName} in {name}"
