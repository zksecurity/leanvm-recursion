/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceLoopCases
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceLoopSynthesis

/-! Untrusted finite-case construction retains the same source body, ABI counter and common recursive invariant. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.SourceLoopCasesSynthesis
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Construct one complete iteration from its exact counter refinement and independently check its common next-frame obligations. -/
def caseCandidate (ast : Ast) (raw : Array Translation.Pinned.RawInstruction)
    (functions : Array ContractCalls.Contract) (loops : Array LoopContract.Contract)
    (contract : LoopContract.Contract) (index : Nat) (hints : List FlowOccurrence) : Option SourceLoopValidation.Certificate := do
  let premises := SourceLoopCases.premisesAt (contract.equations ++ contract.cutpoint index) index
  let (source, result) ← SourceTraceSynthesis.body ast raw functions loops contract.helper.entry
    (contract.helper.entry + contract.helper.size - 2) (SourceTraceSynthesis.workBudget contract.helper.size) contract.helper.entry
    (LoopState.sourceMap contract.outer contract.counter) premises contract.bases contract.body hints
  let edge ← SourceLoopSynthesis.tail raw contract.helper result.stop contract.stop (contract.equations ++ contract.cutpoint (index + 1)) contract.bases
    result.equations result.bases
  let facts := (edge.facts result.stop result.equations result.bases).1 ++ [⟨LoopTail.advanced, contract.stop⟩]
  let impossible : Option Preconditions.Evidence := do
    let .finite bound := contract.domain | none
    let left := ofK (gpow (index + 1))
    let right := ofK (gpow bound)
    guard (left ≠ right)
    let advanced ← Derive.equality facts LoopTail.advanced (.constant left)
    let stop ← Derive.equality facts contract.stop (.constant right)
    let equality := EqualityProof.trans (.symm advanced) (.trans (.premise (facts.length - 1)) stop)
    pure (.absurd ⟨.constant 0, .constant 0⟩ left right equality)
  let search := Derive.searchIndex facts (Derive.defined facts)
  let posts ← contract.postconditions.mapM fun equation => do
    let rebased := Postconditions.inFrame (.local g) equation
    if let some (.absurd _ left right proof) := impossible then
      let evidence := Preconditions.Evidence.absurd rebased left right proof
      let _ ← evidence.check facts
      pure evidence
    else PreconditionSynthesis.establishedIndexed facts search rebased
  let certificate : SourceLoopValidation.Certificate := ⟨edge, source, posts⟩
  let _ ← SourceLoopCases.checkCase ast raw functions loops contract index certificate
  pure certificate

/-- Every finite family derives its exact bound and covers every active counter before its independent full check. -/
def candidate (ast : Ast) (raw : Array Translation.Pinned.RawInstruction)
    (functions : Array ContractCalls.Contract) (loops : Array LoopContract.Contract)
    (contract : LoopContract.Contract) (bound : Nat) (hints : List FlowOccurrence) : Option SourceLoopCases.Certificate := do
  let cases ← (List.range bound).mapM fun index => caseCandidate ast raw functions loops contract index hints
  let certificate : SourceLoopCases.Certificate := ⟨bound,
    fun index => cases[index]?.getD ⟨⟨[], 0, 0, 0, 0, .constant 0, .constant 0, .constant 0,
      .constant 0, .constant 0, .constant 0, .constant 0, [], [], []⟩, .done, []⟩⟩
  guard (SourceLoopCases.check ast raw functions loops contract certificate)
  pure certificate

end LeanVmSecurity.Recursion.Translation.Dsl.SourceLoopCasesSynthesis
