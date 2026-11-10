/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.AddressFacts
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RuntimeCalls

/-! Zero-result XOR consequences require both the actual sum and its established zero result. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestZeroSums
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- An executed XOR reads both source operands and stores a result pinned to zero. -/
def premises : List Equation := [⟨.add (.local (gpow 2)) (.local (gpow 3)), .local (gpow 4)⟩,
  ⟨.local (gpow 4), .constant 0⟩]

example : checkTermEq (addressClosure premises) (.local (gpow 2)) (.local (gpow 3)) (.premise 2) = true := by decide +kernel
example : checkTermEq (addressClosure (premises.take 1)) (.local (gpow 2)) (.local (gpow 3)) (.premise 1) = false := by decide +kernel
example : checkTermEq (addressClosure [premises[0], ⟨.local (gpow 5), .constant 0⟩])
    (.local (gpow 2)) (.local (gpow 3)) (.premise 2) = false := by decide +kernel
example : checkTermEq (addressClosure [premises[0], ⟨.local (gpow 4), .constant 1⟩])
    (.local (gpow 2)) (.local (gpow 3)) (.premise 2) = false := by decide +kernel
example : checkTermEq (addressClosure premises) (.local (gpow 2)) (.local (gpow 5)) (.premise 2) = false := by decide +kernel

end LeanVmSecurityTests.GuestZeroSums
