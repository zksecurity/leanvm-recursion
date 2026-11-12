/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Derive
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Derive

/-! Complement division derives nonzero denominators only from exact original instruction relations. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestDivisionComplement
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The challenge and actual quotient are independent demanded frame reads. -/
def challenge : Term := .local (gpow 2)

/-- The source denominator is the actual challenge times a nonzero generator factor. -/
def denominator : Term := .local (gpow 3)

/-- The advised quotient is constrained by multiplication, rather than accepted as an inverse hint. -/
def quotient : Term := .local (gpow 4)

/-- Both equations are needed to exclude a zero denominator. -/
def facts : List Equation := [⟨.mul quotient denominator, .add (.constant 1) challenge⟩,
  ⟨denominator, .mul challenge (.constant 1)⟩]

/-- A complement certificate retains the original multiplication and factor equations. -/
def proof : NonzeroProof := .complement denominator quotient challenge (.constant 1)
  (.premise 0) (.premise 1) (.constant 1)

#guard proof.check facts == some denominator
#guard (proof.check facts.tail).isNone
#guard (proof.check (facts.take 1)).isNone
#guard (proof.check [facts[0], ⟨denominator, .mul challenge (.constant 0)⟩]).isNone
#guard ((NonzeroProof.complement denominator (.local (gpow 5)) challenge (.constant 1)
  (.premise 0) (.premise 1) (.constant 1)).check facts).isNone
#guard (Derive.divisionNonzero facts (Derive.searchIndex facts (Derive.defined facts))
  (.add (.constant 1) challenge) denominator quotient).isSome
#guard (Derive.divisionNonzero (facts.take 1) (Derive.searchIndex (facts.take 1) (Derive.defined (facts.take 1)))
  (.add (.constant 1) challenge) denominator quotient).isNone

/-- A caller-established pointer group equation excludes zero at the exact numerator base. -/
def pointerFacts : List Equation := [⟨.pow challenge (2 ^ 64 - 1), .constant 1⟩,
  ⟨.mul quotient denominator, .mul challenge (.constant (ofK g))⟩]

#guard ((NonzeroProof.multiply (.constant 1) (.constant (ofK g))).check []).isSome
#guard ((NonzeroProof.multiply (.constant 0) (.constant (ofK g))).check []).isNone
#guard (Derive.divisionNonzero pointerFacts (Derive.searchIndex pointerFacts (Derive.defined pointerFacts))
  (.mul challenge (.constant (ofK g))) denominator quotient).isSome
#guard (Derive.divisionNonzero pointerFacts.tail (Derive.searchIndex pointerFacts.tail (Derive.defined pointerFacts.tail))
  (.mul challenge (.constant (ofK g))) denominator quotient).isNone

/-- Expanding an actual challenge alias must retain the original complement before reassociation. -/
def aliasedFacts : List Equation := facts ++ [⟨challenge, .add (.local (gpow 6)) (.local (gpow 7))⟩]

#guard (Derive.divisionNonzero aliasedFacts (Derive.searchIndex aliasedFacts (Derive.defined aliasedFacts))
  (.add (.constant 1) challenge) denominator quotient).isSome

/-- An accessed pointer product excludes zero in its original aliased counter factor. -/
def accessedProduct : List Equation := [⟨.pow denominator (2 ^ 64 - 1), .constant 1⟩,
  ⟨denominator, .mul (.local (gpow 8)) (.pow challenge 7)⟩]

#guard (Derive.nonzero accessedProduct challenge).isSome
#guard (Derive.nonzero accessedProduct.tail challenge).isNone

end LeanVmSecurityTests.GuestDivisionComplement
