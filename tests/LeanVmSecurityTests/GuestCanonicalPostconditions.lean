/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PreconditionSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Postconditions
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PreconditionSynthesis
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Postconditions

/-! Canonical return equations require the actual cubic reduction and both independently checked base-field operands. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestCanonicalPostconditions
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The exact canonicality check relates the input and low limb to a base-field quotient by the tower generator. -/
def premises : List Equation :=
  [⟨.add (.local (gpow 2)) (.local (gpow 4)), .local (gpow 3)⟩,
   ⟨.mul (.local (gpow 3)) (.constant (1 + y ^ 2)), .local (gpow 5)⟩,
   ⟨.limb (.local (gpow 4)) 1, .constant 0⟩,
   ⟨.limb (.local (gpow 4)) 2, .constant 0⟩,
   ⟨.limb (.local (gpow 5)) 1, .constant 0⟩,
   ⟨.limb (.local (gpow 5)) 2, .constant 0⟩]

/-- The exported top coefficient is checked at the exact original input cell. -/
def result : Equation := ⟨.limb (.local (gpow 2)) 2, .constant 0⟩

#guard (PreconditionSynthesis.established premises result).any fun evidence =>
  Postconditions.check premises [result] [evidence]
#guard (PreconditionSynthesis.established (premises.eraseIdx 4) result).isNone
#guard (PreconditionSynthesis.established (premises.eraseIdx 3) result).isNone
#guard (PreconditionSynthesis.established premises ⟨.limb (.local (gpow 6)) 2, .constant 0⟩).isNone

end LeanVmSecurityTests.GuestCanonicalPostconditions
