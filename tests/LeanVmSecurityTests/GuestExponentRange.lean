/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.MemorySynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RangeArgumentSynthesis
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.MemorySynthesis
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RangeArgumentSynthesis

/-! Exponent assertions require both actual reads and the exact complement product. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestExponentRange
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- A scalar source argument is bound to its precise ABI cell. -/
def map : FrameMap := [("x", ⟨none, .scalar 2⟩)]

/-- The complement is addressable and its product with the argument is pinned to g to the fifteenth power. -/
def premises : List Equation := [
  ⟨.load (.local (gpow 2)) 1, .local (gpow 4)⟩,
  ⟨.mul (.local (gpow 2)) (.local (gpow 3)), .constant (ofK (gpow 15))⟩,
  ⟨.load (.local (gpow 3)) 1, .local (gpow 5)⟩]

/-- Synthesis and independent source checking must both agree on the asserted bound. -/
def accepted (facts : List Equation) (upper : Nat) : Bool :=
  let statement := Stmt.assertLt 1 (.var "x") (.const upper)
  match MemorySynthesis.exponentRange ⟨[], []⟩ facts map statement with
  | none => false
  | some evidence => ExponentRange.checkStatement ⟨[], []⟩ map facts statement evidence

#guard accepted premises 16
#guard !(accepted (premises.take 2) 16)
#guard !(accepted premises.tail 16)
#guard !(accepted premises 15)
#guard !(accepted premises (2 ^ 64 - 1))

/-- A constant factor can commute only when the other operand is actually defined. -/
def product : List Equation := [⟨.mul (.local (gpow 2)) (.local (gpow 3)), .local (gpow 4)⟩]

#guard checkTermEq product (.mul (.constant (ofK g)) (.local (gpow 2)))
  (.mul (.local (gpow 2)) (.constant (ofK g)))
  (.mulComm (.constant (ofK g)) (.operand 0 (.premise 0)))
#guard !(checkTermEq product (.mul (.constant (ofK g)) (.local (gpow 9)))
  (.mul (.local (gpow 9)) (.constant (ofK g)))
  (.mulComm (.constant (ofK g)) (.operand 0 (.premise 0))))

/-- A complete emitted range constrains both pointers before returning through the actual saved ABI. -/
def raw : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction := #[
  .set 4 32768 0 0, .deref 2 0 5 .cell, .mul 2 3 4,
  .deref 3 0 6 .cell, .set 7 1 0 0, .jump 7 0 1]

/-- The source assertion and bare return cover the entire function. -/
def helper : Compiler.Function :=
  ⟨⟨"range", [⟨"x", .runtime .scalar⟩], [],
    [.assertLt 1 (.var "x") (.const 16), .return_ 2 []], false⟩,
    0, 6, 8, [("x", 2, 1)], 1, 0⟩

/-- Complete-range synthesis always invokes the independent checker. -/
def rangeAccepted (program : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction)
    (source : Compiler.Function) : Bool :=
  (MemorySynthesis.range ⟨[], []⟩ program source [⟨1, []⟩]).isSome

#guard rangeAccepted raw helper
#guard !(rangeAccepted (raw.set! 3 (.set 6 0 0 0)) helper)
#guard !(rangeAccepted (raw.set! 2 (.mul 3 3 4)) helper)
#guard !(rangeAccepted (raw.set! 5 (.jump 7 1 0)) helper)
#guard !(rangeAccepted raw { helper with source := { helper.source with body :=
  [.assertLt 1 (.var "x") (.const 15), .return_ 2 []] } })

/-- A runtime upper bound retains its exact source cell and the compiler's inverse-scaled product. -/
def runtimeMap : FrameMap := ("upper", ⟨none, .scalar 5⟩) :: map

/-- Both range reads and the actual shared multiplication result remain explicit. -/
def runtimeFacts : List Equation := [
  ⟨.local (gpow 6), .constant (ofK g⁻¹)⟩,
  ⟨.local (gpow 4), .mul (.local (gpow 5)) (.local (gpow 6))⟩,
  ⟨.load (.local (gpow 2)) 1, .local (gpow 7)⟩,
  ⟨.local (gpow 4), .mul (.local (gpow 2)) (.local (gpow 3))⟩,
  ⟨.load (.local (gpow 3)) 1, .local (gpow 8)⟩]

/-- A synthesized runtime assertion must pass the unchanged complete argument checker. -/
def runtimeAccepted (facts : List Equation) : Bool :=
  let statement := Stmt.assertLt 1 (.var "x") (.runtime (.var "upper"))
  (RangeArgumentSynthesis.candidate ⟨[], []⟩ facts runtimeMap statement).any
    (RangeArgument.check ⟨[], []⟩ runtimeMap facts statement)

#guard runtimeAccepted runtimeFacts
#guard !runtimeAccepted (runtimeFacts.eraseIdx 2)
#guard !runtimeAccepted (runtimeFacts.eraseIdx 4)
#guard !runtimeAccepted (runtimeFacts.set 0 ⟨.local (gpow 6), .constant 0⟩)
#guard !runtimeAccepted (runtimeFacts.set 1 ⟨.local (gpow 4), .local (gpow 5)⟩)

/-- Enclosing-frame bounds keep their exact pointer path while scalar copies supply their actual reads. -/
def anchoredRuntimeMap : FrameMap := [("upper", ⟨none, .anchoredScalar [1] 5⟩)] ++ map

/-- The published parent cell is bound to the exact copied upper value. -/
def anchoredRuntimeFacts : List Equation := runtimeFacts ++
  [⟨.load (.local g) (gpow 5), .local (gpow 5)⟩]

#guard (RangeArgumentSynthesis.candidate ⟨[], []⟩ anchoredRuntimeFacts anchoredRuntimeMap
  (.assertLt 1 (.var "x") (.runtime (.var "upper")))).isSome
#guard (RangeArgumentSynthesis.candidate ⟨[], []⟩ runtimeFacts anchoredRuntimeMap
  (.assertLt 1 (.var "x") (.runtime (.var "upper")))).isNone

end LeanVmSecurityTests.GuestExponentRange
