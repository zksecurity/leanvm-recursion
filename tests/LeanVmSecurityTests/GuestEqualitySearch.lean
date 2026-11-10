/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Derive
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Derive

/-! Equality synthesis stops at the requested endpoint without unfolding write-once Boolean pins into cycles. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestEqualitySearch
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- Reading and squaring the same write-once cell gives two instruction paths to the identical value. -/
def premises : List Equation := [
  ⟨.load (.local (gpow 4)) 1, .local (gpow 128)⟩,
  ⟨.mul (.local (gpow 128)) (.local (gpow 128)), .local (gpow 256)⟩,
  ⟨.load (.local (gpow 4)) 1, .local (gpow 256)⟩]

/-- An exponent-zero index is the original pointer multiplied by the literal one. -/
def target : Term := .load (.mul (.local (gpow 4)) (.constant 1)) 1

/-- Source Booleanity writes the square back to the exact original physical cell. -/
def source : Term := .mul (.local (gpow 128)) (.local (gpow 128))

#guard match Derive.equality premises target source with
  | some proof => checkTermEq premises target source proof
  | none => false
#guard (Derive.equality premises (.load (.local (gpow 4)) g) source).isNone
#guard (Derive.reflexive [] (.mul (.constant 2) (.local 1))).isNone

/-- Captured pointers and actual indexed accesses are independently established in the helper frame. -/
def captures : List Equation := [
  ⟨.load (.local g) (gpow 8), .local (gpow 3)⟩,
  ⟨.load (.local g) (gpow 9), .local (gpow 4)⟩,
  ⟨.mul (.local (gpow 3)) (.local (gpow 2)), .local (gpow 5)⟩,
  ⟨.mul (.local (gpow 4)) (.local (gpow 2)), .local (gpow 6)⟩,
  ⟨.load (.local (gpow 5)) 1, .local (gpow 7)⟩,
  ⟨.load (.local (gpow 6)) 1, .local (gpow 7)⟩]

/-- The source pointer retains its enclosing frame base and its exact original offset. -/
def capturedRead (offset : Nat) : Term :=
  .load (.mul (.load (.load (.frame 1) g) (gpow offset)) (.local (gpow 2))) 1

#guard match Derive.equality captures (capturedRead 8) (capturedRead 9) with
  | some proof => checkTermEq captures (capturedRead 8) (capturedRead 9) proof
  | none => false

end LeanVmSecurityTests.GuestEqualitySearch
