/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-! Every library declaration is audited; compiler-native trust is confined to three pinned guest checks and an exact declaration allowlist. -/

open Lean Elab Command

/-- Exact compiler-generated native axioms admitted for the three concrete guest certificates. -/
private meta def guestNativeAxioms : List String :=
  ["_private.LeanVmSecurity.Recursion.Guest.Translation.Dsl.Pinned.0.LeanVmSecurity.Recursion.Translation.Dsl.Pinned.diagnostics_checked._native.native_decide.ax_1_1",
   "_private.LeanVmSecurity.Recursion.Guest.Translation.Bindings.0.LeanVmSecurity.Recursion.Translation.bindings_checked._native.native_decide.ax_1_1",
   "_private.LeanVmSecurity.Recursion.Guest.Translation.Program.0.LeanVmSecurity.Recursion.Translation.Pinned.parsed_checked._native.native_decide.ax_1_1"]

/-- Exact library declarations allowed to depend on the concrete guest certificates. -/
private meta def guestNativeDeclarations : List String :=
  ["LeanVmSecurity.Application.AppGood",
   "LeanVmSecurity.Application.extract",
   "LeanVmSecurity.Application.extract.eq_1",
   "LeanVmSecurity.Application.extractTargets",
   "LeanVmSecurity.Application.extractTargets.eq_1",
   "LeanVmSecurity.Application.extractTargetsPrepared",
   "LeanVmSecurity.Application.extractTargetsPrepared.eq_1",
   "LeanVmSecurity.Application.extractTargets_code",
   "LeanVmSecurity.Application.knowledgeSoundness",
   "LeanVmSecurity.Recursion.Aggregation.program_wellFormed",
   "LeanVmSecurity.Recursion.Aggregation.setup",
   "LeanVmSecurity.Recursion.knowledgeSoundness",
   "LeanVmSecurity.Wire.Recursive.knowledgeSoundness",
   "LeanVmSecurity.Recursion.Translation.Dsl.Pinned.diagnostics_checked",
   "_private.LeanVmSecurity.Recursion.Guest.Translation.Dsl.Pinned.0.LeanVmSecurity.Recursion.Translation.Dsl.Pinned.diagnostics_checked._native.native_decide.ax_1_1",
   "LeanVmSecurity.Recursion.Translation.Pinned.parsed_checked",
   "LeanVmSecurity.Recursion.Translation.Pinned.program",
   "LeanVmSecurity.Recursion.Translation.Pinned.program._proof_2",
   "LeanVmSecurity.Recursion.Translation.assert_contract",
   "LeanVmSecurity.Recursion.Translation.assert_correct",
   "LeanVmSecurity.Recursion.Translation.assert_vc",
   "LeanVmSecurity.Recursion.Translation.bindings_checked",
   "LeanVmSecurity.Recursion.Translation.bindings_checked._proof_10",
   "LeanVmSecurity.Recursion.Translation.bindings_checked._proof_2",
   "LeanVmSecurity.Recursion.Translation.bindings_checked._proof_6",
   "LeanVmSecurity.Recursion.Translation.canonical_correct",
   "LeanVmSecurity.Recursion.Translation.canonical_vc",
   "LeanVmSecurity.Recursion.Translation.fetch_assert",
   "LeanVmSecurity.Recursion.Translation.fetch_canonical",
   "LeanVmSecurity.Recursion.Translation.fetch_pack",
   "LeanVmSecurity.Recursion.Translation.pack_correct",
   "LeanVmSecurity.Recursion.Translation.pack_vc",
   "_private.LeanVmSecurity.Recursion.Guest.Translation.Bindings.0.LeanVmSecurity.Recursion.Translation.bindings_checked._native.native_decide.ax_1_1",
   "_private.LeanVmSecurity.Recursion.Guest.Translation.Program.0.LeanVmSecurity.Recursion.Translation.Pinned.parsed_checked._native.native_decide.ax_1_1"]

run_cmd do
  let env ← getEnv
  let mut observed : List String := []
  let mut observedAxioms : List String := []
  for (name, _) in env.constants.toList do
    if (name.toString.splitOn "LeanVmSecurity").length > 1 then
      for axiomName in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
          unless guestNativeAxioms.contains axiomName.toString &&
              guestNativeDeclarations.contains name.toString do
            throwError "Unapproved axiom {axiomName} in {name}"
          observed := name.toString :: observed
          observedAxioms := axiomName.toString :: observedAxioms
  for name in guestNativeDeclarations do
    unless (if guestNativeAxioms.contains name then observedAxioms.contains name else observed.contains name) do
      throwError "Stale guest native-trust allowance: {name}"
