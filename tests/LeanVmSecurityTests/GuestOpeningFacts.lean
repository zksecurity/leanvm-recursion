/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.OpeningFacts
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-! Complete source identity and opening-prefix consequences require no native axioms. -/

open LeanVmSecurity.Recursion.Translation.Dsl in
/-- Lookup order is part of source identity even when duplicate names have the same set of definitions. -/
example : SourceIdentity.check
    ⟨[], [⟨"table", [(1, 0, 0)]⟩, ⟨"table", [(2, 0, 0)]⟩]⟩
    ⟨[], [⟨"table", [(2, 0, 0)]⟩, ⟨"table", [(1, 0, 0)]⟩]⟩ = false := by decide

open LeanVmSecurity.Recursion.Translation.Dsl in
/-- Inline classification is part of the exact function identity used by the source consequence. -/
example : SourceIdentity.check ⟨[⟨"f", [], [], [], false⟩], []⟩
    ⟨[⟨"f", [], [], [], true⟩], []⟩ = false := by decide

open Lean Elab Command in
run_cmd do
  for (name, _) in (← getEnv).constants.toList do
    if (name.toString.splitOn "Dsl.OpeningFacts").length > 1 ||
        (name.toString.splitOn "Dsl.SourceIdentity").length > 1 then
      for axiomName in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
          throwError "Unapproved axiom {axiomName} in {name}"
