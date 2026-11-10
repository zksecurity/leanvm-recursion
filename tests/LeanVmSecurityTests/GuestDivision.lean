/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RuntimeCalls
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RuntimeCalls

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

end LeanVmSecurityTests.GuestDivision
