/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RuntimeCalls
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Synthesis
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Synthesis

/-! Division certificates require nonzero evidence even when the quotient multiplication is satisfied. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestDivision
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The actual multiplication constraint fixes a reciprocal and proves its denominator nonzero. -/
def reciprocal : List Equation := [⟨.mul (.local (gpow 3)) (.local (gpow 2)), .constant 1⟩]

/-- The represented denominator is read from its exact source ABI cell. -/
def map : FrameMap := [("y", ⟨none, .scalar 2⟩)]

/-- Nonzeroness follows from the constrained product being one, independently of witness generation. -/
def nonzero : NonzeroProof := .right (.equal (.premise 0) (.constant 1))

#guard (Division.check ⟨[], []⟩ map reciprocal (.lit 1) (.var "y") ⟨none, .scalar 3⟩ (.premise 0) nonzero).isSome
#guard (checkFrameStep ⟨[], []⟩ map reciprocal (.let_ 1 "q" (.fieldDiv (.lit 1) (.var "y")))
  (.division ⟨none, .scalar 3⟩ (.premise 0) nonzero)).isSome
#guard !(Division.check ⟨[], []⟩ map reciprocal (.lit 1) (.var "y") ⟨none, .scalar 4⟩ (.premise 0) nonzero).isSome
#guard !(Division.check ⟨[], []⟩ map reciprocal (.lit 1) (.var "y") ⟨some 1, .scalar 3⟩ (.premise 0) nonzero).isSome
#guard !(Division.checkTerms [⟨.mul (.local (gpow 3)) (.local (gpow 2)), .constant 0⟩]
  (.constant 0) (.local (gpow 2)) (.local (gpow 3)) (.premise 0)
  (.right (.equal (.premise 0) (.constant 0))))
#guard (executeWith (fun _ => some 0) ⟨1, 1⟩ (.mulNative 1 1 1)).isSome

/-- A successful multiplication constraint alone does not justify the source's strict zero-division rule. -/
theorem zero_division_rejected (ast : Ast) (read : K → Option E) (env : Env) (value : E) :
    ¬ Eval ast read env (.fieldDiv (.lit 0) (.lit 0)) (.scalar value) := by
  intro evaluation
  cases evaluation with
  | fieldDiv _ denominator nonzero =>
    cases denominator with
    | lit => exact nonzero rfl
    | intOnly _ impossible =>
      rcases impossible with ⟨a, b, same | same | same⟩ <;> cases same
  | intOnly _ impossible =>
    rcases impossible with ⟨a, b, same | same | same⟩ <;> cases same

#guard checkTermEq reciprocal (.pow (.local (gpow 3)) 0) (.constant 1)
  (.powZero (.operand 0 (.left (.premise 0))))
#guard checkTermEq reciprocal (.pow (.local (gpow 3)) 1) (.local (gpow 3))
  (.powOne (.operand 0 (.left (.premise 0))))
#guard checkTermEq reciprocal (.pow (.local (gpow 3)) 4)
  (.mul (.pow (.local (gpow 3)) 2) (.pow (.local (gpow 3)) 2))
  (.powEven (.operand 0 (.left (.premise 0))) 2)
#guard checkTermEq reciprocal (.pow (.local (gpow 3)) 5)
  (.mul (.pow (.local (gpow 3)) 4) (.local (gpow 3)))
  (.powOdd (.operand 0 (.left (.premise 0))) 2)
#guard !checkTermEq reciprocal (.pow (.local (gpow 4)) 0) (.constant 1)
  (.powZero (.operand 0 (.left (.premise 0))))
#guard checkTermEq reciprocal (.load (.frame 1) (gpow 3)) (.local (gpow 3))
  (.loadFrame 1 (gpow 3) (.operand 0 (.left (.premise 0))))
#guard !checkTermEq reciprocal (.load (.frame 1) (gpow 4)) (.local (gpow 4))
  (.loadFrame 1 (gpow 4) (.operand 0 (.left (.premise 0))))

/-- A quotient stored in a stack cell retains its original multiplication and denominator proof. -/
def storeMap : FrameMap := ("out", ⟨none, .stack 3 1⟩) :: map

/-- The source stores its reciprocal directly without an intermediate let. -/
def store : Stmt := .store 1 (.var "out") (.lit 0) (.fieldDiv (.lit 1) (.var "y"))

#guard (checkFrameStep ⟨[], []⟩ storeMap reciprocal store (.storeDivision (.premise 0) nonzero)).isSome
#guard (checkFrameStep ⟨[], []⟩ (("out", ⟨none, .stack 4 1⟩) :: map) reciprocal store
  (.storeDivision (.premise 0) nonzero)).isNone
#guard (checkFrameStep ⟨[], []⟩ storeMap [] store (.storeDivision (.premise 0) nonzero)).isNone
#guard (checkFrameStep ⟨[], []⟩ storeMap reciprocal store
  (.storeDivision (.premise 0) (.constant 0))).isNone

/-- A divided heap index uses its actual quotient and exact final write. -/
def indexFacts : List Equation := reciprocal ++
  [⟨.load (.mul (.constant (ofK g)) (.local (gpow 3))) 1, .constant (literal 7)⟩]

/-- The source index's reciprocal retains its independent denominator evidence. -/
def indexProof : ArgumentEvidence := .division (.local (gpow 3)) (.premise 0) nonzero

/-- The store retains the original source quotient as its heap index. -/
def indexedStore : Stmt := .store 1 .gen (.fieldDiv (.lit 1) (.var "y")) (.lit 7)

#guard (checkFrameStep ⟨[], []⟩ map indexFacts indexedStore
  (.argumentStore .encoded indexProof .encoded (.premise 1))).isSome
#guard (checkFrameStep ⟨[], []⟩ map reciprocal indexedStore
  (.argumentStore .encoded indexProof .encoded (.premise 1))).isNone
#guard (checkFrameStep ⟨[], []⟩ map indexFacts (.store 1 .gen (.fieldDiv (.lit 1) (.var "y")) (.lit 8))
  (.argumentStore .encoded indexProof .encoded (.premise 1))).isNone
#guard (checkFrameStep ⟨[], []⟩ map indexFacts indexedStore
  (.argumentStore .encoded (.division (.local (gpow 3)) (.premise 0) (.constant 0)) .encoded (.premise 1))).isNone

/-- A nested heap lookup retains its strict quotient index inside the original scalar sum. -/
def nestedRead : Expr := .add (.lit 2) (.index .gen (.fieldDiv (.lit 1) (.var "y")))

/-- The actual scalar constraint names the exact nested read and destination. -/
def nestedFacts : List Equation := indexFacts ++ [⟨.local (gpow 6),
  .add (.constant (literal 2)) (.load (.mul (.constant (ofK g)) (.local (gpow 3))) 1)⟩]

/-- Every operand keeps independent original expression evidence. -/
def nestedArgument : ArgumentEvidence := .add .encoded (.heapIndex .encoded indexProof)

/-- The value transfer retains the complete original sum at its physical destination. -/
def nestedClause : FrameClause := .argumentBinding ⟨none, .scalar 6⟩ nestedArgument (.scalar (.symm (.premise 2)))

#guard (checkFrameStep ⟨[], []⟩ map nestedFacts (.let_ 1 "result" nestedRead) nestedClause).isSome
#guard (checkFrameStep ⟨[], []⟩ map indexFacts (.let_ 1 "result" nestedRead) nestedClause).isNone
#guard (checkFrameStep ⟨[], []⟩ map nestedFacts
  (.let_ 1 "result" (.add (.lit 3) (.index .gen (.fieldDiv (.lit 1) (.var "y"))))) nestedClause).isNone
#guard (checkFrameStep ⟨[], []⟩ map nestedFacts
  (.let_ 1 "result" (.add (.lit 2) (.index (.gpow 2) (.fieldDiv (.lit 1) (.var "y"))))) nestedClause).isNone
#guard (checkFrameStep ⟨[], []⟩ map nestedFacts (.let_ 1 "result" nestedRead)
  (.argumentBinding ⟨none, .scalar 7⟩ nestedArgument (.scalar (.symm (.premise 2))))).isNone
#guard (Synthesis.clause ⟨[], []⟩ nestedFacts map (.let_ 1 "result" nestedRead) ⟨1, [⟨none, .scalar 6⟩]⟩).any
  (fun clause => (checkFrameStep ⟨[], []⟩ map nestedFacts (.let_ 1 "result" nestedRead) clause).isSome)

/-- Equal constrained reciprocals retain the exact quotient used by the later authenticated heap read. -/
def copiedReciprocal : List Equation :=
  ⟨.mul (.local (gpow 4)) (.local (gpow 2)), .constant 1⟩ :: nestedFacts

#guard (Synthesis.clause ⟨[], []⟩ copiedReciprocal map (.let_ 1 "result" nestedRead) ⟨1, [⟨none, .scalar 6⟩]⟩).any
  (fun clause => (checkFrameStep ⟨[], []⟩ map copiedReciprocal (.let_ 1 "result" nestedRead) clause).isSome)
#guard !(Synthesis.clause ⟨[], []⟩ copiedReciprocal map
  (.let_ 1 "result" (.add (.lit 3) (.index .gen (.fieldDiv (.lit 1) (.var "y")))) )
  ⟨1, [⟨none, .scalar 6⟩]⟩).isSome

end LeanVmSecurityTests.GuestDivision
