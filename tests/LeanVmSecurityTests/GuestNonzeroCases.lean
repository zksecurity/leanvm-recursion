/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.NonzeroCasesSynthesis
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.NonzeroCasesSynthesis

/-! Finite divisor proofs retain the exact selector range and every nonzero table cell. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestNonzeroCases
open LeanVmSecurity.Field LeanVmSecurity.Recursion.Translation.Dsl

/-- The selected divisor is read from the original runtime table address. -/
def divisor : Term := .load (.mul (.constant (ofK (gpow 10))) (.local (gpow 2))) 1

/-- Both possible original selector values have independently fixed nonzero cells. -/
def facts : List Equation := [
  ⟨FiniteRoots.term (.local (gpow 2)) 0 2, .constant 0⟩,
  ⟨.load (.constant (ofK (gpow 10))) 1, .constant 7⟩,
  ⟨.load (.constant (ofK (gpow 11))) 1, .constant 9⟩]

#guard (NonzeroCasesSynthesis.candidate facts divisor).any (fun proof => proof.check facts == some divisor)
#guard (NonzeroCasesSynthesis.candidate facts.tail divisor).isNone
#guard (NonzeroCasesSynthesis.candidate (facts.take 2) divisor).isNone
#guard (NonzeroCasesSynthesis.candidate (facts.set 2 ⟨.load (.constant (ofK (gpow 11))) 1, .constant 0⟩) divisor).isNone
#guard ((NonzeroProof.cases (.local (gpow 2)) 2 (.premise 0) divisor (fun _ => .constant 7)).check facts).isNone

/-- A constrained product transfers finite lookup nonzeroness to its exact denominator. -/
def quotientFacts : List Equation := facts ++ [⟨.mul (.local (gpow 20)) (.local (gpow 21)), divisor⟩]

#guard (NonzeroCasesSynthesis.division quotientFacts (Derive.searchIndex quotientFacts (Derive.defined quotientFacts))
  divisor (.local (gpow 21)) (.local (gpow 20))).any (fun proof => proof.check quotientFacts == some (.local (gpow 21)))
#guard (NonzeroCasesSynthesis.division facts (Derive.searchIndex facts (Derive.defined facts))
  divisor (.local (gpow 21)) (.local (gpow 20))).isNone

/-- A selected branch excludes the uninitialized zero-selector case through an exact nonzero condition. -/
def branchFacts : List Equation := [
  ⟨FiniteRoots.term (.local (gpow 2)) 0 2, .constant 0⟩,
  ⟨.pow (.add (.local (gpow 2)) (.constant 1)) (2 ^ 192 - 1), .constant 1⟩,
  ⟨.load (.constant (ofK (gpow 11))) 1, .constant 9⟩]

#guard (NonzeroCasesSynthesis.candidate branchFacts divisor).any (fun proof => proof.check branchFacts == some divisor)
#guard (NonzeroCasesSynthesis.candidate (branchFacts.eraseIdx 1) divisor).isNone
#guard ((NonzeroProof.absurd divisor 0 0 (.constant 0)).check branchFacts).isNone
#guard ((NonzeroProof.absurd divisor 0 1 (.constant 0)).check branchFacts).isNone

/-- An exact long copy chain ends at an independently initialized nonzero literal. -/
def aliasFacts : List Equation := (List.range 20).map (fun i =>
  ⟨.local (gpow (i + 2)), .local (gpow (i + 3))⟩) ++ [⟨.local (gpow 22), .constant 7⟩]

#guard (NonzeroCasesSynthesis.direct aliasFacts (Derive.searchIndex aliasFacts (Derive.defined aliasFacts))
  (.local (gpow 2))).any (fun proof => proof.check aliasFacts == some (.local (gpow 2)))
#guard (NonzeroCasesSynthesis.direct (aliasFacts.take 20)
  (Derive.searchIndex (aliasFacts.take 20) (Derive.defined (aliasFacts.take 20))) (.local (gpow 2))).isNone

/-- An actual side-table write excludes a selector whose initialized side differs from the written value. -/
def sideFacts : List Equation := [
  ⟨FiniteRoots.term (.local (gpow 2)) 0 2, .constant 0⟩,
  ⟨.load (.constant (ofK (gpow 20))) 1, .constant 1⟩,
  ⟨.load (.mul (.constant (ofK (gpow 20))) (.local (gpow 2))) 1, .local (gpow 5)⟩,
  ⟨.local (gpow 5), .constant 0⟩,
  ⟨.load (.constant (ofK (gpow 11))) 1, .constant 9⟩]

#guard (NonzeroCasesSynthesis.candidate sideFacts divisor).any (fun proof => proof.check sideFacts == some divisor)
#guard (NonzeroCasesSynthesis.candidate (sideFacts.eraseIdx 1) divisor).isNone
#guard (NonzeroCasesSynthesis.candidate (sideFacts.eraseIdx 2) divisor).isNone
#guard (NonzeroCasesSynthesis.candidate (sideFacts.eraseIdx 3) divisor).isNone

end LeanVmSecurityTests.GuestNonzeroCases
