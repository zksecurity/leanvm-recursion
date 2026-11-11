/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ChildDigestObservation
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceTrace
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-! Actual child-digest facts and their source-checker integration inherit only exact imported bytecode facts. -/

open Lean Elab Command in
run_cmd do
  let importedData := "_private.LeanVmSecurity.Recursion.Guest.Translation.Program.0.LeanVmSecurity.Recursion.Translation.Pinned.parsed_checked._native.native_decide.ax_1_1"
  for (name, _) in (← getEnv).constants.toList do
    if (name.toString.splitOn "GuestReader.ChildDigestRegion").length > 1 ||
        (name.toString.splitOn "Dsl.ChildDigestObservation").length > 1 ||
        name == ``LeanVmSecurity.Recursion.Translation.Dsl.SourceTrace.check_sound then
      for axiomName in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName ||
            axiomName.toString = importedData do
          throwError "Unapproved axiom {axiomName} in {name}"
