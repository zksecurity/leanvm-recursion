/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ArgumentSynthesis
public import LeanVmSecurityTests.GuestDivision
public meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractSynthesis
public meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ArgumentSynthesis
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
#guard (ContractSynthesis.argument ⟨[], []⟩ GuestDivision.map GuestDivision.reciprocal
  (.fieldDiv (.lit 1) (.var "y")) (.scalar (.local (gpow 3)))).isSome
#guard (ContractSynthesis.argument ⟨[], []⟩ GuestDivision.map []
  (.fieldDiv (.lit 0) (.var "y")) (.scalar (.local (gpow 3)))).isNone
#guard (ArgumentSynthesis.expression ⟨[], []⟩ [] [] (.fieldDiv (.lit 7) (.lit 1))).isSome
#guard (ArgumentSynthesis.expression ⟨[], []⟩ [] [] (.fieldDiv (.lit 0) (.lit 0))).isNone

/-- A scalar hint's arguments are evaluated but its advised result carries no correctness condition. -/
def hinted : Stmt := .let_ 1 "h" (.call "hint_log2_ceil" [.var "y", .lit 34, .lit 0])

#guard (checkFrameStep ⟨[], []⟩ GuestDivision.map GuestDivision.reciprocal hinted
  (.hintLog 4 [.scalar (.right (.operand 1 (.left (.premise 0)))), .scalar (.constant (literal 34)), .scalar (.constant 0)])).isSome
#guard (checkFrameStep ⟨[], []⟩ GuestDivision.map [] hinted
  (.hintLog 4 [.scalar (.right (.operand 1 (.left (.premise 0)))), .scalar (.constant (literal 34)), .scalar (.constant 0)])).isNone
#guard (checkFrameStep ⟨[], []⟩ GuestDivision.map GuestDivision.reciprocal hinted (.hintLog 4 [])).isNone

end LeanVmSecurityTests.GuestArguments
