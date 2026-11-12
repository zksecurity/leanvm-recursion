/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Inconsistent
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Inconsistent

/-! An unreachable path requires an exact contradiction from its original premises. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestInconsistent
open LeanVmSecurity.Field LeanVmSecurity.Recursion.Translation.Dsl

/-- The two equations cannot both hold at the same actual scalar read. -/
def facts : List Equation := [⟨.local (gpow 2), .constant 0⟩, ⟨.local (gpow 2), .constant 1⟩]

/-- Both original equations are retained in the exact literal contradiction. -/
def evidence : Inconsistent.Evidence := ⟨0, 1, .trans (.symm (.premise 0)) (.premise 1)⟩

#guard Inconsistent.check facts evidence
#guard !Inconsistent.check facts.tail evidence
#guard !Inconsistent.check (facts.take 1) evidence
#guard !Inconsistent.check facts {evidence with right := 0}
#guard !Inconsistent.check facts {evidence with equality := .constant 0}
#guard !Inconsistent.check [facts[0], ⟨.local (gpow 3), .constant 1⟩] evidence

end LeanVmSecurityTests.GuestInconsistent
