/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceTrace

/-! Logical scalar cases validate the identical original source block and actual VM cursor in both cases. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.LogicalSplit
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Both scalar cases retain complete certificates for the identical source block and memory image. -/
structure Certificate where
  /-- An actually defined scalar supplies the exhaustive zero or nonzero split. -/
  value : Term
  /-- Definedness is independently checked from the original incoming facts. -/
  defined : EqualityProof
  /-- The zero case receives only the exact scalar-zero equation. -/
  zero : SourceTrace.Certificate
  /-- The nonzero case receives only the exact multiplicative-group equation. -/
  nonzero : SourceTrace.Certificate

/-- Both complete source traces must agree on their cursor, returned terms and represented final environment. -/
def check (ast : Ast) (raw : Array Translation.Pinned.RawInstruction)
    (contracts : Array ContractCalls.Contract) (loops : Array LoopContract.Contract)
    (start : Nat) (map : FrameMap) (premises : List Equation) (bases : List Term)
    (body : List Stmt) (certificate : Certificate) : Option SourceTrace.Result := do
  guard (checkTermEq premises certificate.value certificate.value certificate.defined)
  let zero ← SourceTrace.check ast raw contracts loops start map
    (premises ++ [⟨certificate.value, .constant 0⟩]) bases body certificate.zero
  let nonzero ← SourceTrace.check ast raw contracts loops start map
    (premises ++ [BranchFacts.nonzeroEquation certificate.value]) bases body certificate.nonzero
  guard (zero.stop = nonzero.stop ∧ zero.terms = nonzero.terms ∧ zero.finalMap = nonzero.finalMap)
  pure ⟨zero.stop, zero.terms, premises, bases, zero.finalMap⟩

/-- Logical cases reconstruct the unchanged source semantics without introducing a source or VM branch. -/
theorem check_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction)
    (contracts : Array ContractCalls.Contract) (loops : Array LoopContract.Contract)
    (contractsSound : ∀ contract ∈ contracts.toList, ContractCalls.Correct ast raw contract)
    (loopsSound : ∀ contract ∈ loops.toList, LoopContract.Correct ast raw contract)
    (start : Nat) (map : FrameMap) (premises : List Equation) (bases : List Term)
    (body : List Stmt) (certificate : Certificate) (result : SourceTrace.Result)
    (accepted : check ast raw contracts loops start map premises bases body certificate = some result) :
    SourceTrace.Correct ast raw start map premises bases body result := by
  obtain ⟨defined, accepted⟩ := guard_some accepted
  obtain ⟨zero, zeroChecked, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨nonzero, nonzeroChecked, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨same, accepted⟩ := guard_some accepted
  cases accepted
  intro κ image memoryBound initialized steps fp env represented valid baseValid execution
  obtain ⟨value, evaluated, _⟩ := checkTermEq_sound premises _ _ certificate.defined image.read fp valid defined
  by_cases isZero : value = 0
  · have facts : ∀ equation ∈ premises ++ [⟨certificate.value, .constant 0⟩], equation.Holds image.read fp := by
      intro equation member
      rcases List.mem_append.mp member with old | extra
      · exact valid equation old
      · obtain rfl := List.mem_singleton.mp extra
        exact ⟨0, isZero ▸ evaluated, rfl⟩
    obtain ⟨outcome, remaining, source, matched, smaller, _, _, continued⟩ :=
      SourceTrace.check_sound ast raw contracts loops contractsSound loopsSound certificate.zero
        start map _ bases body zero zeroChecked image memoryBound initialized steps fp env represented facts baseValid execution
    exact ⟨outcome, remaining, source, matched, smaller, valid, baseValid, continued⟩
  · let : Fintype E := Fintype.ofFinite E
    have power := FiniteField.pow_card_sub_one_eq_one value isZero
    rw [BF64.card_ext3] at power
    have facts : ∀ equation ∈ premises ++ [BranchFacts.nonzeroEquation certificate.value], equation.Holds image.read fp := by
      intro equation member
      rcases List.mem_append.mp member with old | extra
      · exact valid equation old
      · obtain rfl := List.mem_singleton.mp extra
        refine ⟨1, ?_, rfl⟩
        change (certificate.value.eval image.read fp).map (· ^ (2 ^ 192 - 1)) = some 1
        rw [evaluated, Option.map_some, power]
    obtain ⟨outcome, remaining, source, matched, smaller, _, _, continued⟩ :=
      SourceTrace.check_sound ast raw contracts loops contractsSound loopsSound certificate.nonzero
        start map _ bases body nonzero nonzeroChecked image memoryBound initialized steps fp env represented facts baseValid execution
    refine ⟨outcome, remaining, source, ?_, smaller, valid, baseValid, ?_⟩
    · simpa only [SourceTrace.Result.Holds, same.2.1, same.2.2] using matched
    · simpa only [same.1] using continued

end LeanVmSecurity.Recursion.Translation.Dsl.LogicalSplit
