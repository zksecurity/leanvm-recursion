/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FlowHints
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.CompilerData
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Source

/-! Explicit complete source-flow obligations retain their compiler index and independently checked ABI. -/

set_option autoImplicit false
set_option maxRecDepth 16384
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.FlowPinned
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Complete source-flow obligations cannot disappear when certificate construction fails. -/
def checkedIndices : List Nat := [1, 430]

/-- Every selected source-flow range is reconstructed from its complete compiler occurrence tree. -/
def candidate (raw : Array Translation.Pinned.RawInstruction) (index : Nat) : Option SourceRange.Certificate := do
  let f ← CompilerData.functions[index]?
  let occurrences ← FlowHints.candidates.lookup index
  SourceSynthesis.candidate Pinned.source raw f #[] #[] occurrences

/-- Each explicit compiler index must resolve and independently validate its complete source trace and return. -/
def check (raw : Array Translation.Pinned.RawInstruction) (index : Nat) : Bool := (candidate raw index).isSome

/-- Acceptance requires every complete source-flow obligation to succeed. -/
def accepted (raw : Array Translation.Pinned.RawInstruction) : Bool := checkedIndices.all (check raw)

/-- Successful complete source-flow construction supplies exact source execution and a strictly shorter saved-caller continuation. -/
theorem candidate_sound (raw : Array Translation.Pinned.RawInstruction) (index : Nat) (certificate : SourceRange.Certificate)
    (constructed : candidate raw index = some certificate) :
    ∃ f map, CompilerData.functions[index]? = some f ∧ Range.parameters 2 f.source.params = some map ∧
      ContractCalls.Correct Pinned.source raw ⟨f, map, [], []⟩ := by
  unfold candidate at constructed
  obtain ⟨f, found, tail⟩ := Option.bind_eq_some_iff.mp constructed
  obtain ⟨occurrences, _, generated⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨map, result, parameters, checked⟩ := SourceSynthesis.candidate_checked Pinned.source raw f #[] #[] occurrences certificate generated
  exact ⟨f, map, found, parameters, SourceRange.check_sound Pinned.source raw f #[] #[] (by intro contract member; cases member) (by intro contract member; cases member) map [] [] certificate result checked⟩

end LeanVmSecurity.Recursion.Translation.Dsl.FlowPinned
