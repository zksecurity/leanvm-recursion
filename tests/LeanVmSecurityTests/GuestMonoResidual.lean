/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.MonoResidual
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-! Actual mono residual dispatch and first-mark transport inherit only the confined concrete bytecode import check. -/

open Lean Elab Command in
run_cmd do
  let importedData := "_private.LeanVmSecurity.Recursion.Guest.Translation.Program.0.LeanVmSecurity.Recursion.Translation.Pinned.parsed_checked._native.native_decide.ax_1_1"
  for (name, _) in (← getEnv).constants.toList do
    if (name.toString.splitOn "GuestReader.MonoResidual").length > 1 then
      for axiomName in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName ||
            axiomName.toString = importedData do
          throwError "Unapproved axiom {axiomName} in {name}"
