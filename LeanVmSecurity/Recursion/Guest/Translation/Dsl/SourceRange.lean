/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceFlow
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Flow

/-! Complete source-flow ranges bind every returned value and the actual saved-register ABI return. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.SourceRange
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A complete range checks its source trace, every return transfer and its exact ABI jump. -/
structure Certificate where
  /-- The full source-body trace at exact instruction cursors. -/
  source : SourceFlow.Certificate
  /-- Every by-value result transfer in ABI order. -/
  transfers : List TransferEvidence
  /-- The actual unconditional-return condition cell. -/
  condition : Nat
  /-- Defined equality of the return condition with one. -/
  conditionProof : EqualityProof

/-- Check the complete source trace and its final return at the exact end of the compiler range. -/
def check (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (f : Compiler.Function) (contracts : Array ContractCalls.Contract) (loops : Array LoopContract.Contract)
    (map : FrameMap) (certificate : Certificate) : Option SourceFlow.Result := do
  guard (f.check f.entry)
  let result ← SourceFlow.check ast raw contracts loops f.entry map [] [] f.source.body certificate.source
  guard (result.stop = f.entry + f.size - 1 ∧ result.stop < 2 ^ 19 - 1)
  guard (Range.checkReturn raw f certificate.condition)
  guard (checkTermEq result.equations (.local (gpow certificate.condition)) (.constant 1) certificate.conditionProof)
  guard (checkTransfers result.equations f.source.returns result.terms
    (Range.results (2 + f.argumentCells) f.source.returns) certificate.transfers)
  pure result

/-- An accepted complete source range supplies all source assertions, exact ABI results and a strictly shorter caller continuation. -/
theorem check_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (f : Compiler.Function) (contracts : Array ContractCalls.Contract) (loops : Array LoopContract.Contract)
    (contractsSound : ∀ contract ∈ contracts.toList, ContractCalls.Correct ast raw contract)
    (loopsSound : ∀ contract ∈ loops.toList, LoopContract.Correct ast raw contract)
    (map : FrameMap) (certificate : Certificate) (result : SourceFlow.Result)
    (checked : check ast raw f contracts loops map certificate = some result) :
    ContractCalls.Correct ast raw ⟨f, map⟩ := by
  obtain ⟨_, tail⟩ := guard_some checked
  obtain ⟨selected, sourceChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨⟨atEnd, before⟩, tail⟩ := guard_some tail
  obtain ⟨returnChecked, tail⟩ := guard_some tail
  obtain ⟨conditionChecked, tail⟩ := guard_some tail
  obtain ⟨transfersChecked, same⟩ := guard_some tail
  cases same
  intro κ image memoryBound steps fp pc caller env represented valid baseValid savedPc savedFp execution
  obtain ⟨values, restSteps, source, tuple, decrease, equations, memberships, suffix⟩ :=
    SourceFlow.check_sound ast raw contracts loops contractsSound loopsSound certificate.source f.entry map [] [] f.source.body result sourceChecked
      image memoryBound steps fp env represented valid baseValid execution
  obtain ⟨xs, ys, hxs, hys, transfers, widthX, widthY⟩ := checkTransfers_sound result.equations image.read fp equations
    f.source.returns result.terms (Range.results (2 + f.argumentCells) f.source.returns) certificate.transfers transfersChecked
  have sameValues : xs = values := Option.some.inj (hxs.symm.trans tuple)
  subst xs
  obtain ⟨condition, hc, hone⟩ := checkTermEq_sound _ _ _ certificate.conditionProof image.read fp equations conditionChecked
  cases hone
  have actual := Range.checkReturn_sound raw f certificate.condition returnChecked
  rw [← atEnd] at actual
  have fetch := Range.fetch_raw raw result.stop _ (by omega) actual
  obtain ⟨remaining, count, continuation⟩ := jump_split (Range.program raw) image (gpow result.stop) fp restSteps
    (gpow certificate.condition) (gpow 0) (gpow 1) pc caller
    (beforeSentinel (Range.program raw) _ fp before) fetch hc
    (by simpa only [pow_zero, mul_one] using savedPc)
    (by simpa only [pow_one] using savedFp) suffix
  exact ⟨values, ys, remaining, source, hys, transfers, widthX, widthY, by omega, continuation⟩

end LeanVmSecurity.Recursion.Translation.Dsl.SourceRange
