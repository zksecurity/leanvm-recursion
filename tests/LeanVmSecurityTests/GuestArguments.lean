/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ArgumentSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.BaseTransport
public import LeanVmSecurityTests.GuestDivision
public meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractSynthesis
public meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ArgumentSynthesis
public meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.BaseTransport
public meta import LeanVmSecurityTests.GuestDivision

/-! Call argument certificates reject changed quotients, zero divisors and advice arguments without demanded reads. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestArguments
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The quotient uses the instruction's actual destination and its independently constrained reciprocal. -/
def quotient : ArgumentEvidence := .division (.local (gpow 3)) (.premise 0) GuestDivision.nonzero

#guard (quotient.check ⟨[], []⟩ GuestDivision.map GuestDivision.reciprocal
  (.fieldDiv (.lit 1) (.var "y"))).isSome
#guard (quotient.check ⟨[], []⟩ GuestDivision.map GuestDivision.reciprocal
  (.fieldDiv (.lit 0) (.var "y"))).isNone
#guard ((ArgumentEvidence.division (.local (gpow 4)) (.premise 0) GuestDivision.nonzero).check
  ⟨[], []⟩ GuestDivision.map GuestDivision.reciprocal (.fieldDiv (.lit 1) (.var "y"))).isNone
#guard (quotient.check ⟨[], []⟩ GuestDivision.map [⟨.mul (.local (gpow 3)) (.local (gpow 2)), .constant 0⟩]
  (.fieldDiv (.lit 0) (.var "y"))).isNone
#guard (ArgumentSynthesis.expression ⟨[], []⟩ GuestDivision.map GuestDivision.reciprocal
  (.fieldDiv (.lit 1) (.var "y"))).isSome
#guard (ArgumentSynthesis.expression ⟨[], []⟩ GuestDivision.map []
  (.fieldDiv (.lit 0) (.var "y"))).isNone
#guard (ArgumentSynthesis.expression ⟨[], []⟩ [] [] (.fieldDiv (.lit 7) (.lit 1))).isSome
#guard (ArgumentSynthesis.expression ⟨[], []⟩ [] [] (.fieldDiv (.lit 0) (.lit 0))).isNone

#guard (ArgumentSynthesis.expression ⟨[], []⟩ GuestDivision.map GuestDivision.reciprocal
  (.mul (.fieldDiv (.lit 1) (.var "y")) (.lit 7))).isSome
#guard (ArgumentSynthesis.expression ⟨[], []⟩ GuestDivision.map GuestDivision.reciprocal
  (.add (.lit 7) (.fieldDiv (.lit 1) (.var "y")))).isSome
#guard (ArgumentSynthesis.expression ⟨[], []⟩ GuestDivision.map []
  (.mul (.fieldDiv (.lit 1) (.var "y")) (.lit 7))).isNone

/-- A scalar hint's arguments are evaluated but its advised result carries no correctness condition. -/
def hinted : Stmt := .let_ 1 "h" (.call "hint_log2_ceil" [.var "y", .lit 34, .lit 0])

#guard (checkFrameStep ⟨[], []⟩ GuestDivision.map GuestDivision.reciprocal hinted
  (.hintLog 4 [.computed (.scalar (.right (.operand 1 (.left (.premise 0))))), .computed (.scalar (.constant (literal 34))), .computed (.scalar (.constant 0))])).isSome
#guard (checkFrameStep ⟨[], []⟩ GuestDivision.map [] hinted
  (.hintLog 4 [.computed (.scalar (.right (.operand 1 (.left (.premise 0))))), .computed (.scalar (.constant (literal 34))), .computed (.scalar (.constant 0))])).isNone
#guard (checkFrameStep ⟨[], []⟩ GuestDivision.map GuestDivision.reciprocal hinted (.hintLog 4 [])).isNone

/-- Lexical advice operands preserve existing values without demanding an unread hinted pointer. -/
def lexicalHint : FrameClause := .hintLog 4 [.lexical, .computed (.scalar (.constant (literal 34))),
  .computed (.scalar (.constant 0))]

#guard (checkFrameStep ⟨[], []⟩ GuestDivision.map [] hinted lexicalHint).isSome
#guard (checkFrameStep ⟨[], []⟩ [] [] hinted lexicalHint).isNone
#guard (checkAdviceArgument ⟨[], []⟩ GuestDivision.map [] (.index (.var "y") (.lit 0)) .lexical) == false

#guard checkAdviceArgument ⟨[], []⟩ GuestDivision.map [] (.slice (.var "y") (.lit 0) (.lit 4)) .lexicalSlice
#guard !checkAdviceArgument ⟨[], []⟩ GuestDivision.map [] (.slice (.var "absent") (.lit 0) (.lit 4)) .lexicalSlice
#guard !checkAdviceArgument ⟨[], []⟩ GuestDivision.map [] (.slice (.var "y") (.lit 4) (.lit 0)) .lexicalSlice
#guard !checkAdviceArgument ⟨[], []⟩ GuestDivision.map [] (.slice (.index (.var "y") (.lit 0)) (.lit 0) (.lit 4)) .lexicalSlice
#guard (checkFrameStep ⟨[], []⟩ GuestDivision.map []
  (.hintWitness 7 (.slice (.var "y") (.lit 0) (.lit 4)) "stream") (.advice .lexicalSlice)).isSome

/-- Composite base-field pointers retain all operand membership premises. -/
def scaled : Term := .mul (.add (.local (gpow 2)) (.constant 1)) (.frame g)

#guard (ContractSynthesis.base [.local (gpow 2)] scaled).any fun proof => checkBase [.local (gpow 2)] scaled proof
#guard (ContractSynthesis.base [] scaled).isNone

/-- A loop bound inherits base-field membership from the actual jump comparison. -/
def stopMembership : BaseTransport.Certificate :=
  let defined := EqualityProof.operand 1 (.right (.premise 0))
  ⟨.add (.local (gpow 3)) (.constant 1), .local (gpow 2), .add (.premise 0) (.constant 1),
    .trans (.add (.premise 0) (.constant 1))
      (.trans (.addSwap (.constant 1) defined (.constant 1))
        (.trans (.add (.constantAdd 1 1) defined) (.zeroAdd defined)))⟩

/-- The comparison equation is established by the real condition-building instruction. -/
def comparison : List Equation := [⟨.local (gpow 3), .add (.constant 1) (.local (gpow 2))⟩]

#guard BaseTransport.check comparison [.local (gpow 3)] stopMembership
#guard !BaseTransport.check [] [.local (gpow 3)] stopMembership
#guard !BaseTransport.check comparison [] stopMembership
#guard !BaseTransport.check comparison [.local (gpow 3)] { stopMembership with target := .local (gpow 4) }

end LeanVmSecurityTests.GuestArguments
