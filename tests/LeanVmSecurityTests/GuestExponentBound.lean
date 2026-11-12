/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ExponentBoundSynthesis
public meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ExponentBoundSynthesis

/-! Finite exponent certificates retain both original bit assertions and the strict source arm count. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestExponentBound
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- A checked bit chooses the unit or its stated generator power. -/
def factor (offset exponent : Nat) : Term :=
  .add (.constant 1) (.mul (.local (gpow offset)) (.constant (1 + ofK (gpow exponent))))

/-- Each bit is constrained independently, and the original selector is their weighted product. -/
def facts : List Equation := [
  ⟨.mul (.local (gpow 2)) (.local (gpow 2)), .local (gpow 2)⟩,
  ⟨.mul (.local (gpow 3)) (.local (gpow 3)), .local (gpow 3)⟩,
  ⟨.local (gpow 4), .mul (factor 2 1) (factor 3 2)⟩]

/-- Exact weighted bit products retain all four possible original exponents. -/
def evidence : ExponentBound.Evidence := .equal (.premise 2)
  (.multiply (.choice (.local (gpow 2)) 1 (.premise 0)) (.choice (.local (gpow 3)) 2 (.premise 1)))

#guard ExponentBound.check facts (.local (gpow 4)) 4 evidence
#guard !ExponentBound.check facts (.local (gpow 4)) 3 evidence
#guard !ExponentBound.check facts (.local (gpow 5)) 4 evidence
#guard !ExponentBound.check (facts.set 1 ⟨.local (gpow 3), .constant 0⟩) (.local (gpow 4)) 4 evidence
#guard ExponentBound.check facts (.pow (factor 2 1) 3) 4
  (.power (.choice (.local (gpow 2)) 1 (.premise 0)) 3)
#guard !ExponentBound.check [] (.pow (factor 2 1) 3) 4
  (.power (.choice (.local (gpow 2)) 1 (.premise 0)) 3)
#guard ExponentBound.check [] (.constant (ofK (gpow 7))) 8 (.constant 7)
#guard !ExponentBound.check [] (.constant (ofK (gpow 7))) 7 (.constant 7)
#guard (ExponentBoundSynthesis.candidate facts (.local (gpow 4)) 4).isSome

/-- A strict source range retains both actual memory reads and the exact complement product. -/
def rangeFacts : List Equation := [
  ⟨.load (.local (gpow 2)) 1, .local (gpow 4)⟩,
  ⟨.load (.local (gpow 3)) 1, .local (gpow 5)⟩,
  ⟨.mul (.mul (.local (gpow 2)) (.local (gpow 3))) (.constant (ofK g)),
    .constant (ofK (gpow 8))⟩]

#guard (ExponentBoundSynthesis.candidate rangeFacts (.local (gpow 2)) 8).isSome
#guard (ExponentBoundSynthesis.candidate (rangeFacts.eraseIdx 0) (.local (gpow 2)) 8).isNone
#guard (ExponentBoundSynthesis.candidate (rangeFacts.eraseIdx 1) (.local (gpow 2)) 8).isNone
#guard (ExponentBoundSynthesis.candidate (rangeFacts.eraseIdx 2) (.local (gpow 2)) 8).isNone
#guard (ExponentBoundSynthesis.candidate rangeFacts (.local (gpow 2)) 7).isNone

/-- Split windows combine independently checked smaller ranges through the original stored product. -/
def splitFacts : List Equation := [
  ⟨.load (.local (gpow 2)) 1, .local (gpow 4)⟩,
  ⟨.load (.local (gpow 3)) 1, .local (gpow 5)⟩,
  ⟨.mul (.mul (.local (gpow 2)) (.local (gpow 3))) (.constant (ofK g)),
    .constant (ofK (gpow 2))⟩,
  ⟨.load (.local (gpow 6)) 1, .local (gpow 8)⟩,
  ⟨.load (.local (gpow 7)) 1, .local (gpow 9)⟩,
  ⟨.mul (.mul (.local (gpow 6)) (.local (gpow 7))) (.constant (ofK g)),
    .constant (ofK (gpow 2))⟩,
  ⟨.local (gpow 10), .mul (.local (gpow 6)) (.local (gpow 6))⟩,
  ⟨.local (gpow 11), .mul (.local (gpow 2)) (.local (gpow 10))⟩]

#guard (ExponentBoundSynthesis.candidate splitFacts (.local (gpow 11)) 4).isSome
#guard (ExponentBoundSynthesis.candidate splitFacts (.local (gpow 11)) 3).isNone
#guard (ExponentBoundSynthesis.candidate (splitFacts.eraseIdx 3) (.local (gpow 11)) 4).isNone


/-- Finite counter selection keeps the original value and checks every refined branch. -/
def finiteFacts : List Equation :=
  [⟨FiniteRoots.term (.local (gpow 2)) 0 2, .constant 0⟩]

/-- Each branch derives the actual counter from its exact selected literal equation. -/
def finiteEvidence : ExponentBound.Evidence :=
  .finiteCases (.local (gpow 2)) 2 (.local (gpow 2)) 2
    (.roots (.local (gpow 2)) 2 (.premise 0))
    (fun i => .equal (.premise 1) (.constant i.val))

#guard ExponentBound.check finiteFacts (.local (gpow 2)) 2 finiteEvidence
#guard !ExponentBound.check [] (.local (gpow 2)) 2 finiteEvidence
#guard !ExponentBound.check finiteFacts (.local (gpow 2)) 1 finiteEvidence
#guard !ExponentBound.check finiteFacts (.local (gpow 3)) 2 finiteEvidence
#guard !ExponentBound.check finiteFacts (.local (gpow 2)) 2
  (.finiteCases (.local (gpow 2)) 2 (.local (gpow 2)) 2
    (.roots (.local (gpow 2)) 2 (.premise 0))
    (fun _ => .equal (.premise 1) (.constant 0)))

/-- A copied frame retains the original accessed cell and its finite selector bound. -/
def copiedRootFacts : List Equation := [
  ⟨.local (gpow 9), .frame (gpow 100)⟩,
  ⟨.load (.local (gpow 3)) (gpow 7), .local (gpow 104)⟩,
  ⟨FiniteRoots.term (.load (.local (gpow 3)) (gpow 7)) 0 4, .constant 0⟩]

/-- Both source indexing and helper-frame copies denote the same actually accessed selector. -/
def copiedRootTarget : Term := .load (.local (gpow 9)) (gpow 4)

#guard (ExponentBoundSynthesis.candidate copiedRootFacts copiedRootTarget 4).any fun proof =>
  ExponentBound.check copiedRootFacts copiedRootTarget 4 proof
#guard (ExponentBoundSynthesis.candidate (copiedRootFacts.eraseIdx 0) copiedRootTarget 4).isNone
#guard (ExponentBoundSynthesis.candidate (copiedRootFacts.eraseIdx 1) copiedRootTarget 4).isNone
#guard (ExponentBoundSynthesis.candidate (copiedRootFacts.eraseIdx 2) copiedRootTarget 4).isNone
#guard (ExponentBoundSynthesis.candidate copiedRootFacts copiedRootTarget 3).isNone

end LeanVmSecurityTests.GuestExponentBound
