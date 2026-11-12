/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.BranchFacts
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.EquationCasesSynthesis
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.BranchFacts
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.EquationCasesSynthesis

/-! Finite invariant cases require the exact original selector range and every refined lookup. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestInvariantCases
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The selector is the actual read of its declared frame cell. -/
def selector : Term := .local (gpow 2)

/-- Both initialized lookup cells retain their exact physical addresses. -/
def lookup (value : Term) : Term := .load (.mul (.constant (ofK (gpow 10))) value) 1

/-- The finite input range and both lookup cells establish the complete table behavior. -/
def facts : List Equation := [⟨FiniteRoots.term selector 0 2, .constant 0⟩,
  ⟨lookup (.constant 1), .constant (ofK g)⟩,
  ⟨lookup (.constant (ofK g)), .constant 1⟩]

/-- The output remains one of the same two actual roots. -/
def invariant : Equation := ⟨FiniteRoots.term (lookup selector) 0 2, .constant 0⟩

#guard (EquationCasesSynthesis.candidate facts (Derive.searchIndex facts (Derive.defined facts)) invariant).isSome
#guard (EquationCasesSynthesis.candidate facts.tail (Derive.searchIndex facts.tail (Derive.defined facts.tail)) invariant).isNone
#guard (EquationCasesSynthesis.candidate (facts.take 2) (Derive.searchIndex (facts.take 2) (Derive.defined (facts.take 2))) invariant).isNone
#guard (EquationCasesSynthesis.candidate facts (Derive.searchIndex facts (Derive.defined facts))
  ⟨FiniteRoots.term (lookup (.local (gpow 3))) 0 2, .constant 0⟩).isNone

/-- A branch join exports only exact equations with complete arm-specific evidence. -/
def common : Equation := ⟨selector, .constant 0⟩

#guard BranchFacts.check [common] [common] [.equality (.premise 0)]
#guard !(BranchFacts.check [] [common] [.equality (.premise 0)])
#guard !(BranchFacts.check [common] [⟨.local (gpow 3), .constant 0⟩] [.equality (.premise 0)])
#guard !(BranchFacts.check [common] [common] [])
#guard !(BranchFacts.check [common] [] [.equality (.premise 0)])

end LeanVmSecurityTests.GuestInvariantCases
