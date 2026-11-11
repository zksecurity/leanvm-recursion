/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.EquationCases
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Derive

/-! Untrusted invariant search enumerates only independently established finite selector roots. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.EquationCasesSynthesis
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Direct invariant search retains exact endpoint proofs and coefficient premises. -/
def direct (premises : List Equation) (index : DerivationIndex) (equation : Equation) : Option EquationCases.Evidence := do
  if let some proof := Derive.equalityIndexed premises index equation.left equation.right then return .equality proof
  if let .limb .. := equation.left then
    if let some proof := Derive.equality (CoefficientFacts.facts premises) equation.left equation.right then return .coefficients proof
  premises.zipIdx.findSome? fun (fact, position) => do
    match fact.left with | .roots .. => none | _ => pure ()
    let (.constant left, leftProof) ← Derive.normalizeIndexed index [] 16 [] fact.left | none
    let (.constant right, rightProof) ← Derive.normalizeIndexed index [] 16 [] fact.right | none
    guard (left ≠ right)
    let proof := EquationCases.Evidence.absurd equation left right (.trans (.symm leftProof) (.trans (.premise position) rightProof))
    guard ((proof.check premises).isSome)
    pure proof

/-- Finite cases refine one actual selector at a time and check every resulting original equation. -/
def construct : Nat → List Equation → DerivationIndex → Equation → Option EquationCases.Evidence
  | 0, premises, index, equation => direct premises index equation
  | fuel + 1, premises, index, equation => do
    if let some proof := direct premises index equation then return proof
    premises.zipIdx.findSome? fun (fact, position) => do
      guard (fact.right == .constant 0)
      let (selector, capacity) ← FiniteRoots.decode fact.left
      guard (0 < capacity ∧ capacity ≤ 64)
      let branches ← (List.finRange capacity).mapM fun chosen => do
        let literal := Term.constant (ofK (gpow chosen.val))
        let refined := premises ++ [⟨selector, literal⟩]
        let refinedIndex := Derive.refineLiteral index selector literal (.premise premises.length)
        construct fuel refined refinedIndex equation
      let proof := EquationCases.Evidence.cases selector capacity (.premise position) equation
        (fun i => branches[i.val]?.getD (.equality (.constant 0)))
      guard ((proof.check premises).isSome)
      pure proof

/-- One original premise index is shared across the complete invariant's finite construction. -/
def candidate (premises : List Equation) (index : DerivationIndex) (equation : Equation) : Option EquationCases.Evidence :=
  construct 1 premises index equation

end LeanVmSecurity.Recursion.Translation.Dsl.EquationCasesSynthesis
