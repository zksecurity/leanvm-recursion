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

#guard match Derive.equality (addressClosure captures) (capturedRead 8) (capturedRead 9) with
  | some proof => checkTermEq (addressClosure captures) (capturedRead 8) (capturedRead 9) proof
  | none => false

/-- Instruction aliases bind two heap reads and the sum stored in the destination. -/
def sumPremises : List Equation := [
  ⟨.load (.local (gpow 2)) 1, .local (gpow 4)⟩,
  ⟨.load (.local (gpow 3)) 1, .local (gpow 5)⟩,
  ⟨.add (.local (gpow 4)) (.local (gpow 5)), .local (gpow 6)⟩]

/-- The source sum retains its two original heap operands. -/
def sumSource : Term := .add (.load (.local (gpow 2)) 1) (.load (.local (gpow 3)) 1)

/-- Successful search must prove the requested endpoints, including the final destination alias. -/
def checkedSum (facts : List Equation) (left right : Term) : Bool :=
  match Derive.equality facts left right with
  | none => false
  | some proof => checkTermEq facts left right proof

#guard checkedSum sumPremises sumSource (.local (gpow 6))
#guard checkedSum sumPremises (.local (gpow 6)) sumSource
#guard !(checkedSum sumPremises.tail sumSource (.local (gpow 6)))
#guard !(checkedSum sumPremises sumSource (.local (gpow 7)))

/-- Compiler scalar aliases preserve their literal unit factor inside a source multiplication. -/
def scaledPremises : List Equation := sumPremises.take 2 ++
  [⟨.add (.mul (.local (gpow 4)) (.constant (literal 2))) (.local (gpow 5)), .local (gpow 6)⟩]

/-- The original expression keeps the computed alias and enclosing scalar arithmetic. -/
def scaledSource : Term := .add
  (.mul (.mul (.local (gpow 4)) (.constant 1)) (.constant (literal 2))) (.local (gpow 5))

#guard checkedSum scaledPremises scaledSource (.local (gpow 6))
#guard !(checkedSum scaledPremises scaledSource (.local (gpow 7)))

/-- Capturing an already scaled pointer checks the complete caller expression against its helper copy. -/
def scaledCapture : List Equation := [
  ⟨.mul (.load (.local g) (gpow 8)) (.constant (ofK (gpow 4))), .local (gpow 3)⟩,
  ⟨.mul (.local (gpow 3)) (.local (gpow 2)), .local (gpow 5)⟩,
  ⟨.load (.local (gpow 5)) 1, .local (gpow 7)⟩]

/-- Source indexing retains the original enclosing pointer, scaling and loop counter. -/
def scaledCaptureRead : Term := .load
  (.mul (.mul (.load (.load (.frame 1) g) (gpow 8)) (.constant (ofK (gpow 4)))) (.local (gpow 2))) 1

#guard checkedSum (addressClosure scaledCapture) scaledCaptureRead (.local (gpow 7))
#guard !(checkedSum (addressClosure scaledCapture.tail) scaledCaptureRead (.local (gpow 7)))

end LeanVmSecurityTests.GuestEqualitySearch
