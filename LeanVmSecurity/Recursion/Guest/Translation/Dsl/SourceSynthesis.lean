/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceRange
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FlowOccurrence
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Synthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceTraceSynthesis

/-! Untrusted nested occurrence search constructs independently checked complete source traces. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.SourceSynthesis
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Construct a returned source-body candidate through the single compositional trace synthesis engine. -/
abbrev body := SourceTraceSynthesis.body

/-- A complete source trace is accepted only with all result transfers and the actual final ABI return. -/
def construct (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (f : Compiler.Function) (contracts : Array ContractCalls.Contract) (loops : Array LoopContract.Contract)
    (occurrences : List FlowOccurrence) : Option SourceRange.Certificate := do
  let map ← Range.parameters 2 f.source.params
  let (source, result) ← body ast raw contracts loops f.entry (f.entry + f.size - 1) (SourceTraceSynthesis.workBudget f.size)
    f.entry map [] [] f.source.body occurrences
  let .jump condition 0 1 ← raw[result.stop]? | none
  let certificate : SourceRange.Certificate := ⟨source,
    ← Synthesis.transfers result.equations f.source.returns result.terms (Range.results (2 + f.argumentCells) f.source.returns),
    condition, ← Derive.equality result.equations (.local (gpow condition)) (.constant 1), []⟩
  pure certificate

/-- Independent acceptance binds a constructed candidate to its exact entry map and complete range checker. -/
def candidate (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (f : Compiler.Function) (contracts : Array ContractCalls.Contract) (loops : Array LoopContract.Contract)
    (occurrences : List FlowOccurrence) : Option SourceRange.Certificate := do
  let certificate ← construct ast raw f contracts loops occurrences
  let map ← Range.parameters 2 f.source.params
  let _ ← SourceRange.check ast raw f contracts loops map [] [] certificate
  pure certificate

/-- Successful source-flow synthesis supplies an independently checked complete range with the exact ABI entry map. -/
theorem candidate_checked (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (f : Compiler.Function) (contracts : Array ContractCalls.Contract) (loops : Array LoopContract.Contract)
    (occurrences : List FlowOccurrence) (certificate : SourceRange.Certificate)
    (generated : candidate ast raw f contracts loops occurrences = some certificate) :
    ∃ map result, Range.parameters 2 f.source.params = some map ∧
      SourceRange.check ast raw f contracts loops map [] [] certificate = some result := by
  unfold candidate at generated
  obtain ⟨selected, _, tail⟩ := Option.bind_eq_some_iff.mp generated
  obtain ⟨map, parameters, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨result, checked, same⟩ := Option.bind_eq_some_iff.mp tail
  cases same
  exact ⟨map, result, parameters, checked⟩

end LeanVmSecurity.Recursion.Translation.Dsl.SourceSynthesis
