/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Synthesis
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Synthesis

/-! Inequalities and division depend on actual inverse constraints rather than witness-generator assumptions. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestInequality
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The inverse equation establishes that the difference from one is actually nonzero. -/
def premises : List Equation := [
  ⟨.local (gpow 4), .constant 1⟩,
  ⟨.local (gpow 5), .add (.local (gpow 2)) (.constant 1)⟩,
  ⟨.mul (.local (gpow 5)) (.local (gpow 3)), .local (gpow 4)⟩]

/-- The assertion reads the original scalar at its exact source frame location. -/
def map : FrameMap := [("x", ⟨none, .scalar 2⟩)]

/-- Acceptance requires both synthesized evidence and the independent source-step check. -/
def accepted (facts : List Equation) (statement : Stmt) : Bool :=
  match Synthesis.clause ⟨[], []⟩ facts map statement ⟨7, []⟩ with
  | some clause => (checkFrameStep ⟨[], []⟩ map facts statement clause).isSome
  | none => false

#guard accepted premises (.assertNe 7 (.var "x") (.lit 1))
#guard !(accepted (premises.take 2) (.assertNe 7 (.var "x") (.lit 1)))
#guard !(accepted premises (.assertNe 7 (.var "x") (.var "x")))
#guard !(checkFrameStep ⟨[], []⟩ map premises (.assertNe 7 (.var "x") (.lit 1))
  (.inequality (.constant 1))).isSome

/-- A checked inverse certifies the original nonzero assertion through the compiler's zero-XOR alias. -/
def zeroAliasFacts : List Equation := [
  ⟨.local (gpow 4), .add (.local (gpow 2)) (.constant 0)⟩,
  ⟨.mul (.local (gpow 4)) (.local (gpow 3)), .constant 1⟩]

#guard accepted zeroAliasFacts (.assertNe 7 (.var "x") (.lit 0))
#guard !(accepted (zeroAliasFacts.take 1) (.assertNe 7 (.var "x") (.lit 0)))

/-- A numerator may be zero when an independently constrained inverse establishes a nonzero denominator. -/
def divisionFacts : List Equation := [
  ⟨.mul (.local (gpow 5)) (.local (gpow 3)), .local (gpow 2)⟩,
  ⟨.mul (.local (gpow 4)) (.local (gpow 3)), .constant 1⟩]

/-- Quotient synthesis binds the actual destination after checking the independent denominator evidence. -/
def divisionAccepted (facts : List Equation) : Bool := Id.run do
  let env : FrameMap := [("a", ⟨none, .scalar 2⟩), ("b", ⟨none, .scalar 3⟩)]
  let statement := Stmt.let_ 8 "q" (.fieldDiv (.var "a") (.var "b"))
  let some clause := Synthesis.clause ⟨[], []⟩ facts env statement ⟨8, [⟨none, .scalar 5⟩]⟩ | return false
  return (checkFrameStep ⟨[], []⟩ env facts statement clause).isSome

#guard divisionAccepted divisionFacts
#guard !(divisionAccepted (divisionFacts.take 1))

/-- Scalar expression builtins retain their intrinsic evaluation rather than requiring a source function. -/
def builtinBody : List Stmt := [
  .let_ 9 "pointer" (.call "addr" [.var "buffer"]), .return_ 10 [.var "pointer"]]

/-- A pure physical buffer address is valid without reading the allocated run. -/
def builtinAccepted : Bool := Id.run do
  let env : FrameMap := [("buffer", ⟨none, .stack 2 0⟩)]
  let hints : List Synthesis.Hint := [⟨9, [⟨none, .address none 0 none⟩]⟩]
  -- The exported physical address must agree with the source buffer's actual frame base.
  let facts : List Equation := [⟨.frame (gpow 2), .constant (ofK 1)⟩]
  let some (certificate, _, _) := Synthesis.body ⟨[], []⟩ facts 10 env builtinBody hints | return false
  return (checkStaticBody ⟨[], []⟩ facts env builtinBody certificate).isSome

#guard builtinAccepted

/-- The product destination is pinned after its inverse constraint at the same immutable cell. -/
def pinnedInverse : List Equation := [
  ⟨.local (gpow 4), .add (.local (gpow 2)) (.constant 0)⟩,
  ⟨.mul (.local (gpow 4)) (.local (gpow 3)), .local (gpow 7)⟩,
  ⟨.local (gpow 7), .constant 1⟩]

#guard accepted pinnedInverse (.assertNe 7 (.var "x") (.lit 0))
#guard !(accepted (pinnedInverse.take 2) (.assertNe 7 (.var "x") (.lit 0)))
#guard !(accepted (pinnedInverse.set 2 ⟨.local (gpow 7), .constant 0⟩) (.assertNe 7 (.var "x") (.lit 0)))

end LeanVmSecurityTests.GuestInequality
