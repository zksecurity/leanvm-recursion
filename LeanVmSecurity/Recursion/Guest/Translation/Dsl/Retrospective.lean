/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceRange

/-! Auxiliary checked traces expose fixed-image facts before validating the unchanged complete source body. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.Retrospective
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- An auxiliary observation and the complete original body are independently checked from the same entry. -/
structure Certificate where
  /-- Auxiliary statements supply no premise until their exact VM trace accepts. -/
  statements : List Stmt
  /-- The observation starts with the original formal environment and original requirements. -/
  observation : SourceTrace.Certificate
  /-- Only independently proved exact observation consequences reach the original entry. -/
  exports : List Equation
  /-- Every exported equation has independent evidence from the observation. -/
  exportEvidence : List Preconditions.Evidence
  /-- The complete original body retains every assertion, output and ABI return. -/
  original : SourceRange.Certificate

/-- Auxiliary facts are available to the original body only after their independent trace check. -/
def check (ast : Ast) (raw : Array Translation.Pinned.RawInstruction)
    (contracts : Array ContractCalls.Contract) (loops : Array LoopContract.Contract)
    (home : ContractCalls.Contract) (certificate : Certificate) : Option SourceFlow.Result := do
  let observed ← SourceTrace.check ast raw contracts loops home.home.entry home.map home.equations []
    certificate.statements certificate.observation
  guard (Postconditions.check observed.equations certificate.exports certificate.exportEvidence)
  SourceRange.check ast raw home.home contracts loops home.map (home.equations ++ certificate.exports) home.postconditions certificate.original

/-- Later checked memory facts justify the unchanged original source at the identical entry and public-input execution. -/
theorem check_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction)
    (contracts : Array ContractCalls.Contract) (loops : Array LoopContract.Contract)
    (contractsSound : ∀ contract ∈ contracts.toList, ContractCalls.Correct ast raw contract)
    (loopsSound : ∀ contract ∈ loops.toList, LoopContract.Correct ast raw contract)
    (home : ContractCalls.Contract) (certificate : Certificate) (result : SourceFlow.Result)
    (checked : check ast raw contracts loops home certificate = some result) :
    ContractCalls.Correct ast raw home := by
  unfold check at checked
  obtain ⟨observed, observationChecked, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨exportsChecked, originalChecked⟩ := guard_some checked
  intro κ image memoryBound initialized steps fp pc caller env represented valid baseValid savedPc savedFp execution
  have originalSound := SourceRange.check_sound (κ := κ) ast raw home.home contracts loops contractsSound loopsSound
    home.map (home.equations ++ certificate.exports) home.postconditions certificate.original result originalChecked
  obtain ⟨_, _, _, _, _, equations, _, _⟩ :=
    SourceTrace.check_sound ast raw contracts loops contractsSound loopsSound certificate.observation
      home.home.entry home.map home.equations [] certificate.statements observed observationChecked
      image memoryBound initialized steps fp env represented valid baseValid execution
  have exported := Postconditions.sound observed.equations certificate.exports certificate.exportEvidence exportsChecked image memoryBound fp equations
  apply originalSound image memoryBound initialized steps fp pc caller env represented _ baseValid savedPc savedFp execution
  intro equation member
  rcases List.mem_append.mp member with old | learned
  · exact valid equation old
  · exact exported equation learned

end LeanVmSecurity.Recursion.Translation.Dsl.Retrospective
