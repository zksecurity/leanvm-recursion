/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceRange

/-! Nested membership traces retain caller scope, exact result aliases and the final saved-register return. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestSourceFlow
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open Dsl

/-- The inline source body checks both runtime operands and returns its first argument. -/
def callee : Func := ⟨"pick", [⟨"a", .runtime .scalar⟩, ⟨"b", .runtime .scalar⟩], [.scalar],
  [.call 1 "assert_in_k" [.var "a", .var "b"], .return_ 2 [.var "a"]], true⟩

/-- A caller binds the inline result while preserving its independent original variables. -/
def caller : Func := ⟨"caller", [⟨"x", .runtime .scalar⟩, ⟨"y", .runtime .scalar⟩], [],
  [.let_ 3 "r" (.call "pick" [.var "x", .var "y"]), .return_ 4 []], false⟩

/-- The source contains exactly the named inline template and caller. -/
def ast : Ast := ⟨[callee, caller], []⟩

/-- Actual instructions pin the membership condition, demand both operands and return through the saved registers. -/
def raw : Array Pinned.RawInstruction := #[.set 4 0 0 0, .jump 4 2 3, .set 5 1 0 0, .jump 5 0 1]

/-- The caller environment uses the exact two consecutive runtime argument cells. -/
def map : FrameMap := [("x", ⟨none, .scalar 2⟩), ("y", ⟨none, .scalar 3⟩)]

/-- The membership evidence uses only the pinned zero and the actual demanded jump reads. -/
def membership : MembershipCertificate := ⟨[], 4, 2, 3, .premise 0, .premise 2, .premise 3⟩

/-- The nested callee consumes its actual membership edge and retains a defined scalar return. -/
def invocation : SourceFlow.Certificate := .membership membership
  (.consume [.setConstant (gpow 5) 1] (.finish (.returned [.scalar (.left (.premise 2))])))

/-- A complete caller trace checks the result alias and restores its caller lexical scope. -/
def trace : SourceFlow.Certificate := .consume [.setConstant (gpow 4) 0]
  (.inlineBind [.lexical, .lexical] invocation [⟨none, .scalar 2⟩] [.scalar (.left (.premise 2))]
    (.finish (.returned [])))

/-- The compiler range binds the exact runtime parameter layout and complete final return slot. -/
def home : Compiler.Function := ⟨caller, 0, 4, 6, [("x", 2, 1), ("y", 3, 1)], 2, 0⟩

/-- The complete range evidence fixes the actual unconditional return condition. -/
def certificate : SourceRange.Certificate := ⟨trace, [], 5, .premise 10, []⟩

example : (SourceFlow.check ast raw #[] #[] 0 map [] [] caller.body trace).isSome = true := by decide +kernel
example : (SourceRange.check ast raw home #[] #[] map [] [] certificate).isSome = true := by decide +kernel
example : (SourceRange.check ast (raw.set! 1 (.jump 4 3 2)) home #[] #[] map [] [] certificate).isSome = false := by decide +kernel
example : (SourceRange.check ast (raw.set! 3 (.jump 5 1 0)) home #[] #[] map [] [] certificate).isSome = false := by decide +kernel
example : (SourceRange.check ast raw { home with size := 3 } #[] #[] map [] [] certificate).isSome = false := by decide +kernel
example : (SourceRange.check ast raw home #[] #[] map [] [] { certificate with condition := 4 }).isSome = false := by decide +kernel
example : (SourceFlow.check ast raw #[] #[] 0 map [] [] caller.body (.consume [.setConstant (gpow 4) 0]
  (.inlineBind [.lexical, .lexical] invocation [⟨none, .scalar 3⟩] [.scalar (.left (.premise 2))]
    (.finish (.returned []))))).isSome = false := by decide +kernel
example : (SourceFlow.check ast raw #[] #[] 0 map [] [] caller.body (.consume [.setConstant (gpow 4) 0]
  (.inlineBind [.lexical, .lexical] invocation [⟨some 7, .scalar 2⟩] [.scalar (.left (.premise 2))]
    (.finish (.returned []))))).isSome = false := by decide +kernel
example : (SourceFlow.check ⟨[{ callee with inline := false }, caller], []⟩ raw #[] #[] 0 map [] [] caller.body trace).isSome = false := by decide +kernel

/-- The complete body exports the actual return-condition cell proved by its original instructions. -/
def postconditions : List Equation := [⟨.local (gpow 5), .constant 1⟩]

/-- The independent proof refers to the complete trace's established instruction relation. -/
def exported : SourceRange.Certificate := { certificate with postconditions := [.equality (.premise 10)] }

example : (SourceRange.check ast raw home #[] #[] map [] postconditions exported).isSome = true := by decide +kernel
example : (SourceRange.check ast raw home #[] #[] map [] postconditions certificate).isSome = false := by decide +kernel
example : (SourceRange.check ast raw home #[] #[] map [] [⟨.local (gpow 6), .constant 1⟩] exported).isSome = false := by decide +kernel
example : (SourceRange.check ast raw home #[] #[] map [] [⟨.local (gpow 5), .constant 0⟩] exported).isSome = false := by decide +kernel
example : (SourceRange.check ast raw home #[] #[] map [] postconditions
  { exported with postconditions := [.equality (.premise 10), .equality (.constant 1)] }).isSome = false := by decide +kernel

/-- A result-free source function can finish at the end of its body. -/
def implicitSource : Func := ⟨"implicit", [], [], [], false⟩

/-- The implicit return still consumes the complete actual unconditional ABI jump. -/
def implicitRaw : Array Pinned.RawInstruction := #[.set 2 1 0 0, .jump 2 0 1]

/-- Compiler metadata retains the result-free body without inserting source statements. -/
def implicitHome : Compiler.Function := ⟨implicitSource, 0, 2, 3, [], 0, 0⟩

/-- The empty source suffix falls through only after the original VM prefix. -/
def implicitCertificate : SourceRange.Certificate :=
  ⟨.consume [.setConstant (gpow 2) 1] .done, [], 2, .premise 0, []⟩

example : (SourceRange.check ⟨[implicitSource], []⟩ implicitRaw implicitHome #[] #[] [] [] []
    implicitCertificate).isSome = true := by decide +kernel
example : (SourceRange.check ⟨[implicitSource], []⟩ implicitRaw
    {implicitHome with source := {implicitSource with returns := [.scalar]}, returnCells := 1}
    #[] #[] [] [] [] implicitCertificate).isSome = false := by decide +kernel
example : (SourceRange.check ⟨[implicitSource], []⟩ implicitRaw
    {implicitHome with source := {implicitSource with body := [.assertEq 1 (.lit 0) (.lit 1)]}}
    #[] #[] [] [] [] implicitCertificate).isSome = false := by decide +kernel
example : (SourceRange.check ⟨[implicitSource], []⟩ (implicitRaw.set! 1 (.jump 2 1 0))
    implicitHome #[] #[] [] [] [] implicitCertificate).isSome = false := by decide +kernel

end LeanVmSecurityTests.GuestSourceFlow
