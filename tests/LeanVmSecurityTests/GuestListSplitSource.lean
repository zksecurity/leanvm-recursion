/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.ListSplitSource
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-! The original list-split assertions and scalar ABI identify bounded count decomposition without native proof trust. -/

open Lean Elab Command in
run_cmd do
  for (name, _) in (← getEnv).constants.toList do
    if (name.toString.splitOn "GuestReader.ListSplitSource").length > 1 then
      for axiomName in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
          throwError "Unapproved axiom {axiomName} in {name}"
