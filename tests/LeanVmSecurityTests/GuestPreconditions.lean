/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PreconditionSynthesis
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PreconditionSynthesis

/-! Callee requirements preserve exact frame rebasing, finite bounds and complete caller evidence. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestPreconditions
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The actual advised callee frame retains its exact caller cell. -/
def frame : Term := .local (gpow 20)

/-- A required scalar equality is stated at the original callee ABI offset. -/
def equation : Equation := ⟨.local (gpow 2), .constant 7⟩

/-- The caller observes the exact indirect transfer into that callee frame. -/
def facts : List Equation := [⟨.load frame (gpow 2), .constant 7⟩]

#guard Preconditions.check facts frame [equation] [.equality (.premise 0)]
#guard !(Preconditions.check facts frame [equation] [])
#guard !(Preconditions.check facts frame [] [.equality (.premise 0)])
#guard !(Preconditions.check facts (.local (gpow 21)) [equation] [.equality (.premise 0)])
#guard !(Preconditions.check facts frame [⟨.local (gpow 3), .constant 7⟩] [.equality (.premise 0)])
#guard (PreconditionSynthesis.derive facts frame equation).isSome

/-- A single checked bit chooses exponent zero or exponent three. -/
def choice : Term := .add (.constant 1) (.mul (.local (gpow 10)) (.constant (1 + ofK (gpow 3))))

/-- Idempotency is an actual original instruction equation. -/
def bitFacts : List Equation := [⟨.mul (.local (gpow 10)) (.local (gpow 10)), .local (gpow 10)⟩]

#guard (Preconditions.Evidence.range choice 4 (.choice (.local (gpow 10)) 3 (.premise 0))).check bitFacts |>.isSome
#guard (Preconditions.Evidence.range choice 3 (.choice (.local (gpow 10)) 3 (.premise 0))).check bitFacts |>.isNone
#guard (Preconditions.Evidence.range choice 4 (.choice (.local (gpow 10)) 3 (.premise 0))).check [] |>.isNone

/-- An exact finite-root assumption supplies the corresponding bound at the same original source operand. -/
def rootFacts : List Equation := [⟨FiniteRoots.term (.local (gpow 10)) 0 4, .constant 0⟩]

#guard (ExponentBoundSynthesis.candidate rootFacts (.local (gpow 10)) 4).isSome
#guard (ExponentBoundSynthesis.candidate rootFacts (.local (gpow 10)) 5).isSome
#guard (ExponentBoundSynthesis.candidate rootFacts (.local (gpow 10)) 3).isNone
#guard (ExponentBoundSynthesis.candidate rootFacts (.local (gpow 11)) 4).isNone
#guard (FiniteRoots.decode (FiniteRoots.term (.local (gpow 10)) 0 4)).isSome
#guard (FiniteRoots.decode (FiniteRoots.term (.local (gpow 10)) 1 4)).isNone

/-- Root transport requires the actual complete pointer equality and preserves the exact finite set. -/
def aliasedRoots : List Equation := rootFacts ++ [⟨.local (gpow 11), .local (gpow 10)⟩]

#guard (Derive.equality aliasedRoots (FiniteRoots.term (.local (gpow 11)) 0 4) (.constant 0)).isSome
#guard (Derive.equality rootFacts (FiniteRoots.term (.local (gpow 11)) 0 4) (.constant 0)).isNone
#guard (Derive.equality aliasedRoots (FiniteRoots.term (.local (gpow 11)) 1 4) (.constant 0)).isNone

#guard (Derive.equality [] (FiniteRoots.term (.constant (ofK (gpow 3))) 0 4) (.constant 0)).isSome
#guard (Derive.equality [] (FiniteRoots.term (.constant (ofK (gpow 3))) 0 3) (.constant 0)).isNone
#guard !(checkTermEq [] (FiniteRoots.term (.local (gpow 10)) 0 4) (.constant 0)
  (.constantRoots (ofK (gpow 3)) 0 4))


/-- Copied occurrence windows keep their original root interval among unrelated window assumptions. -/
def occurrenceRoots : List Equation :=
  (List.range 12).map (fun i => ⟨FiniteRoots.term (.load (.local (gpow 30)) (gpow i)) 0 4, .constant 0⟩) ++
    [⟨.load (.local (gpow 31)) (gpow 2), .local (gpow 30)⟩]

#guard (Derive.equality occurrenceRoots
  (FiniteRoots.term (.load (.load (.local (gpow 31)) (gpow 2)) (gpow 9)) 0 4) (.constant 0)).isSome
#guard (Derive.equality (occurrenceRoots.take 12)
  (FiniteRoots.term (.load (.load (.local (gpow 31)) (gpow 2)) (gpow 9)) 0 4) (.constant 0)).isNone
#guard (Derive.equality occurrenceRoots
  (FiniteRoots.term (.load (.load (.local (gpow 31)) (gpow 2)) (gpow 9)) 0 3) (.constant 0)).isNone


/-- Runtime query indexing retains both counter multiplications before copying the exact window pointer into a callee. -/
def counterScaledRoots : List Equation := [
  ⟨FiniteRoots.term (.load (.load (.local (gpow 6)) (gpow 2)) 1) 0 4, .constant 0⟩,
  ⟨.local (gpow 2), .constant (ofK g)⟩,
  ⟨.mul (.local (gpow 6)) (.local (gpow 2)), .local (gpow 11)⟩,
  ⟨.mul (.local (gpow 11)) (.local (gpow 2)), .local (gpow 12)⟩,
  ⟨.load (.local (gpow 12)) 1, .local (gpow 14)⟩,
  ⟨.load (.local (gpow 20)) (gpow 4), .local (gpow 14)⟩]

/-- The window requirement refers to the actual advised callee frame and its original ABI offset. -/
def counterScaledRequirement : Equation :=
  ⟨FiniteRoots.term (.load (.load (.local (gpow 20)) (gpow 4)) 1) 0 4, .constant 0⟩

#guard (PreconditionSynthesis.established counterScaledRoots counterScaledRequirement).isSome
#guard (PreconditionSynthesis.established (counterScaledRoots.eraseIdx 1) counterScaledRequirement).isNone
#guard (PreconditionSynthesis.established (counterScaledRoots.eraseIdx 3) counterScaledRequirement).isNone
#guard (PreconditionSynthesis.established (counterScaledRoots.eraseIdx 5) counterScaledRequirement).isNone

/-- Input range postconditions name the checked original scalar parameter even when it is not returned. -/
def boundedInput : Func := ⟨"bounded_input", [⟨"value", .runtime .scalar⟩], [],
  [.assertLt 1 (.var "value") (.const 11), .return_ 2 []], false⟩

#guard (PreconditionSynthesis.exported ⟨[boundedInput], []⟩ [("value", ⟨none, .scalar 2⟩)] "bounded_input").map
  (fun equation => equation.left == FiniteRoots.term (.local (gpow 2)) 0 11 && equation.right == .constant 0) == [true]
#guard (PreconditionSynthesis.exported ⟨[boundedInput], []⟩ [] "bounded_input").isEmpty

/-- Return range postconditions use the exact result ABI cell instead of the body's local alias. -/
def boundedReturn : Func := ⟨"bounded_return", [], [.scalar],
  [.assertLt 1 (.var "local") (.const 17), .return_ 2 [.var "local"]], false⟩

#guard (PreconditionSynthesis.exported ⟨[boundedReturn], []⟩ [] "bounded_return").map
  (fun equation => equation.left == FiniteRoots.term (.local (gpow 2)) 0 17 && equation.right == .constant 0) == [true]

/-- Column contracts bind every distinct structural source and adjustment to its original input allocation. -/
def columnAst : Ast := ⟨[], [⟨"COL_KAPPA_SRC", [(1, 0, 0), (2, 0, 0), (1, 0, 0)]⟩,
  ⟨"COL_KAPPA_ADJ", [(0, 0, 0), (3, 0, 0), (0, 0, 0)]⟩]⟩

/-- The selector consumer requires the same checked structural bounds the placement producer exports. -/
def columnMap : FrameMap := [("kappa_base", ⟨none, .scalar 2⟩)]

#guard (PreconditionSynthesis.columnBounds columnAst columnMap 34).length == 2
#guard (PreconditionSynthesis.columnBounds columnAst columnMap 34).all fun equation =>
  (PreconditionSynthesis.established [] equation).isNone
#guard (PreconditionSynthesis.required columnAst columnMap "check_opening_terminal").length == 2
#guard (PreconditionSynthesis.exported columnAst columnMap "certify_placement").length == 2
#guard (PreconditionSynthesis.columnBounds columnAst [] 34).isEmpty

/-- A coverage access and an independently checked gap preserve the original pointer's group order. -/
def factoredPointer : List Equation :=
  [AddressPowers.equation (.mul (.local (gpow 2)) (.local (gpow 3))),
   AddressPowers.equation (.local (gpow 3)),
   ⟨.local (gpow 4), .local (gpow 4)⟩]

/-- Conditional pointer requirements use only factors justified by actual accesses. -/
def conditionalPointer : Equation := AddressPowers.whenNonempty (.local (gpow 2)) (.local (gpow 4))

#guard (PreconditionSynthesis.established factoredPointer conditionalPointer).isSome
#guard (PreconditionSynthesis.established (factoredPointer.eraseIdx 0) conditionalPointer).isNone
#guard (PreconditionSynthesis.established (factoredPointer.eraseIdx 1) conditionalPointer).isNone
#guard (PreconditionSynthesis.established
  (AddressPowers.equation (.mul (.local (gpow 3)) (.local (gpow 2))) :: factoredPointer.drop 1)
  conditionalPointer).isSome

/-- A copied bit-select coefficient is resolved once before its exact bounded certificate is checked. -/
def copiedChoice : Term := .add (.constant 1) (.mul (.local (gpow 10)) (.local (gpow 11)))

/-- Both the idempotent selector and the copied literal remain original checked equations. -/
def copiedChoiceFacts : List Equation := bitFacts ++
  [⟨.local (gpow 11), .constant (1 + ofK (gpow 3))⟩]

#guard (ExponentBoundSynthesis.candidate copiedChoiceFacts copiedChoice 4).isSome
#guard (ExponentBoundSynthesis.candidate copiedChoiceFacts copiedChoice 3).isNone
#guard (ExponentBoundSynthesis.candidate (copiedChoiceFacts.drop 1) copiedChoice 4).isNone
#guard (ExponentBoundSynthesis.candidate bitFacts copiedChoice 4).isNone
#guard ExponentBoundSynthesis.literalExponent 0 1 == none
#guard ExponentBoundSynthesis.literalExponent 4 (ofK (gpow 3)) == some 3

end LeanVmSecurityTests.GuestPreconditions
