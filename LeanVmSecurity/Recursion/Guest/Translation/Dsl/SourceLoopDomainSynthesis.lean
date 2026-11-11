/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceLoopDomain
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceLoopSynthesis

/-! Bounded iteration construction retains the complete original body and checks every exact recursive transfer. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.SourceLoopDomainSynthesis
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- One symbolic body uses only its proved active interval and exports its complete original helper contract. -/
def candidate (ast : Ast) (raw : Array Translation.Pinned.RawInstruction)
    (functions : Array ContractCalls.Contract) (loops : Array LoopContract.Contract)
    (contract : LoopContract.Contract) (capacity : Nat) (hints : List FlowOccurrence) : Option SourceLoopDomain.Certificate := do
  let premises := SourceLoopDomain.premises contract capacity
  let (source, result) ← SourceTraceSynthesis.body ast raw functions loops contract.helper.entry
    (contract.helper.entry + contract.helper.size - 2) (SourceTraceSynthesis.workBudget contract.helper.size) contract.helper.entry
    (LoopState.sourceMap contract.outer contract.counter) premises contract.bases contract.body hints
  let edge ← SourceLoopSynthesis.tail raw contract.helper result.stop contract.stop contract.equations contract.bases
    result.equations result.bases
  let facts := (edge.facts result.stop result.equations result.bases).1 ++ [⟨LoopTail.advanced, contract.stop⟩]
  let search := Derive.searchIndex facts (Derive.defined facts)
  let posts ← contract.postconditions.mapM fun equation =>
    PreconditionSynthesis.establishedIndexed facts search (Postconditions.inFrame (.local g) equation)
  let certificate : SourceLoopDomain.Certificate := ⟨capacity, ⟨edge, source, posts⟩⟩
  guard (SourceLoopDomain.check ast raw functions loops contract certificate)
  pure certificate

end LeanVmSecurity.Recursion.Translation.Dsl.SourceLoopDomainSynthesis
