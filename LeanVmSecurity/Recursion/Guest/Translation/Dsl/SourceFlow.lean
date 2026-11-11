/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceTrace

/-! Complete source bodies retain explicit returns and implicit empty returns under the original source semantics. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.SourceFlow
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Complete returned bodies retain the generic trace's exact cursors, results and established facts. -/
abbrev Result := SourceTrace.Result

/-- Returned source bodies use the same finite compositional certificates as fallthrough blocks. -/
abbrev Certificate := SourceTrace.Certificate

/-- A complete body exports a result tuple only for an explicit return or an empty fallthrough. -/
def check (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contracts : Array ContractCalls.Contract) (loops : Array LoopContract.Contract)
    (start : Nat) (map : FrameMap) (premises : List Equation) (bases : List Term) (body : List Stmt)
    (certificate : Certificate) : Option Result := do
  let result ← SourceTrace.check ast raw contracts loops start map premises bases body certificate
  guard (result.finalMap = none ∨ result.terms = [])
  pure result

/-- An accepted body returns its exact source values and a same-frame VM continuation with all exported facts valid. -/
def Correct (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (start : Nat)
    (map : FrameMap) (premises : List Equation) (bases : List Term) (body : List Stmt) (result : Result) : Prop :=
  ∀ {κ : Nat} (image : MemImage κ), κ ≤ maxLogMem → GlobalInitialization.Facts raw image.read → ∀ (steps : Nat) (fp : K) (env : Env),
    map.Represents env image.read fp →
    (∀ eq ∈ premises, eq.Holds image.read fp) → (∀ term ∈ bases, BaseFact image.read fp term) →
    run (Range.program raw) image steps ⟨gpow start, fp⟩ = some (Regs.final (Range.program raw)) →
    ∃ values remaining, ContractCalls.Completed ast image.read env body values ∧
      valueTuple image.read fp result.terms = some values ∧ remaining ≤ steps ∧
      (∀ eq ∈ result.equations, eq.Holds image.read fp) ∧
      (∀ term ∈ result.bases, BaseFact image.read fp term) ∧
      run (Range.program raw) image remaining ⟨gpow result.stop, fp⟩ = some (Regs.final (Range.program raw))

/-- Every accepted returned trace exports exact source execution, return values and its shorter same-frame VM continuation. -/
theorem check_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contracts : Array ContractCalls.Contract) (loops : Array LoopContract.Contract)
    (contractsSound : ∀ contract ∈ contracts.toList, ContractCalls.Correct ast raw contract)
    (loopsSound : ∀ contract ∈ loops.toList, LoopContract.Correct ast raw contract) (certificate : Certificate)
    (start : Nat) (map : FrameMap) (premises : List Equation) (bases : List Term) (body : List Stmt) (result : Result)
    (checked : check ast raw contracts loops start map premises bases body certificate = some result) :
    Correct ast raw start map premises bases body result := by
  obtain ⟨selected, sourceChecked, tail⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨returned, same⟩ := guard_some tail
  cases same
  intro κ image memoryBound initialized steps fp env represented valid baseValid execution
  obtain ⟨outcome, remaining, source, matched, decrease, equations, memberships, suffix⟩ :=
    SourceTrace.check_sound ast raw contracts loops contractsSound loopsSound certificate start map premises bases body result sourceChecked
      image memoryBound initialized steps fp env represented valid baseValid execution
  rcases returned with returned | empty
  · obtain ⟨values, rfl, tuple⟩ : ∃ values, outcome = .returned values ∧ valueTuple image.read fp result.terms = some values := by
      simpa only [SourceTrace.Result.Holds, returned] using matched
    exact ⟨values, remaining, Or.inl source, tuple, decrease, equations, memberships, suffix⟩
  · cases finalMap : result.finalMap with
    | none =>
      obtain ⟨values, rfl, tuple⟩ : ∃ values, outcome = .returned values ∧ valueTuple image.read fp result.terms = some values := by
        simpa only [SourceTrace.Result.Holds, finalMap] using matched
      exact ⟨values, remaining, Or.inl source, tuple, decrease, equations, memberships, suffix⟩
    | some map =>
      obtain ⟨final, rfl, _⟩ : ∃ final, outcome = .next final ∧ map.Represents final image.read fp := by
        simpa only [SourceTrace.Result.Holds, finalMap] using matched
      exact ⟨[], remaining, Or.inr ⟨rfl, final, source⟩, by rw [empty]; rfl,
        decrease, equations, memberships, suffix⟩

end LeanVmSecurity.Recursion.Translation.Dsl.SourceFlow
