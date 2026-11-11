/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.DigitShares
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-! Exact constructor writes, scalar return transfer and share-table contract interpretation use kernel proofs. -/

open Lean Elab Command in
run_cmd do
  for (name, _) in (← getEnv).constants.toList do
    if (name.toString.splitOn "GuestReader.DigitShares").length > 1 ||
        (name.toString.splitOn "Dsl.RankTable").length > 1 then
      for axiomName in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
          throwError "Unapproved axiom {axiomName} in {name}"
