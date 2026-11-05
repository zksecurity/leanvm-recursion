/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-! Every library declaration, including private helpers and both protocol certificates, depends only on the kernel's three permitted logical axioms. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (name, _) in env.constants.toList do
    if (name.toString.splitOn "LeanVmSecurity").length > 1 then
      for axiomName in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
          throwError "Unapproved axiom {axiomName} in {name}"
