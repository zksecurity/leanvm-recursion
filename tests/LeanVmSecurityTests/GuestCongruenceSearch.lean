/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Derive
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Derive

/-! Congruence candidates remain subject to actual read evidence and independent original-premise checking. -/

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Derive
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Derive

@[expose] public section
namespace LeanVmSecurityTests.GuestCongruenceSearch
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- A scaled pointer and a commuted product are constrained by actual instruction equations. -/
def facts : List Equation := [
  ⟨.mul (.local (gpow 2)) (.constant (ofK g)), .local (gpow 4)⟩,
  ⟨.load (.local (gpow 4)) 1, .local (gpow 5)⟩,
  ⟨.mul (.local (gpow 3)) (.local (gpow 2)), .local (gpow 6)⟩]

/-- Every candidate is checked against the original endpoints and exact original premise list. -/
def checked (left right : Term) : Bool :=
  let initial := Derive.rawIndex facts (Derive.defined facts)
  let index := CongruenceSearch.build facts initial.defined
  match CongruenceSearch.equality index left right with
  | none => false
  | some proof => checkTermEq facts left right proof

#guard checked (.load (.mul (.local (gpow 2)) (.constant (ofK g))) 1) (.local (gpow 5))
#guard checked (.mul (.local (gpow 2)) (.local (gpow 3))) (.local (gpow 6))
#guard !(checked (.load (.mul (.local (gpow 2)) (.constant (ofK (gpow 2)))) 1) (.local (gpow 5)))
#guard !(checked (.load (.constant 1) 1) (.constant 1))

/-- An extended index retains the original copy equation and the new literal's absolute premise index. -/
def prefixFacts : List Equation := [⟨.local (gpow 2), .local (gpow 3)⟩]

/-- The new literal equation extends the exact indexed prefix. -/
def extraFacts : List Equation := [⟨.local (gpow 3), .constant 7⟩]

/-- Prefix reuse generates independently checked equality evidence from the complete current premise list. -/
def extendedEvidence : Option EqualityProof :=
  let previous := Derive.searchIndex prefixFacts (Derive.defined prefixFacts)
  let current := prefixFacts ++ extraFacts
  Derive.equalityIndexed current (Derive.extendPremises previous prefixFacts.length extraFacts current)
    (.local (gpow 2)) (.constant 7)

#guard extendedEvidence.any (checkTermEq (prefixFacts ++ extraFacts) (.local (gpow 2)) (.constant 7))
#guard !(extendedEvidence.any (checkTermEq prefixFacts (.local (gpow 2)) (.constant 7)))
#guard !(extendedEvidence.any (checkTermEq
  [⟨.local (gpow 2), .local (gpow 4)⟩, ⟨.local (gpow 3), .constant 7⟩] (.local (gpow 2)) (.constant 7)))

/-- An actual offset read establishes its exact equivalent scaled-pointer read. -/
def offsetFacts : List Equation := [⟨.load (.local (gpow 2)) (gpow 3), .local (gpow 4)⟩]

/-- Scaled-read normalization uses the original accessed cell before expanding pointer aliases. -/
def offsetEvidence : Option EqualityProof :=
  Derive.equality offsetFacts (.load (.mul (.local (gpow 2)) (.constant (ofK (gpow 3)))) 1) (.local (gpow 4))

#guard offsetEvidence.any (checkTermEq offsetFacts
  (.load (.mul (.local (gpow 2)) (.constant (ofK (gpow 3)))) 1) (.local (gpow 4)))
#guard !(offsetEvidence.any (checkTermEq offsetFacts
  (.load (.mul (.local (gpow 2)) (.constant (ofK (gpow 4)))) 1) (.local (gpow 4))))

end LeanVmSecurityTests.GuestCongruenceSearch
