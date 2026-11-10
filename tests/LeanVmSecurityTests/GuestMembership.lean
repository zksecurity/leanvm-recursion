/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FlowPinned
public import LeanVmSecurity.Recursion.Guest.Translation.Program
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FlowPinned
meta import LeanVmSecurity.Recursion.Guest.Translation.Program

/-! Untaken membership jumps must bind the actual zero condition and both exact source operands. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestMembership
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open Dsl

/-- A literal-zero setup precedes the actual base-field membership jump. -/
def raw : Array Pinned.RawInstruction := #[.set 4 0 0 0, .jump 4 2 3]

/-- The source operands are the exact two cells demanded by the untaken jump. -/
def map : FrameMap := [("x", ⟨none, .scalar 2⟩), ("y", ⟨none, .scalar 3⟩)]

/-- The membership rule retains the source intrinsic and argument order. -/
def statement : Stmt := .call 1 "assert_in_k" [.var "x", .var "y"]

/-- Premise zero pins the condition and premises two and three are the demanded operand reads. -/
def certificate : MembershipCertificate := ⟨[.setConstant (gpow 4) 0], 4, 2, 3,
  .premise 0, .premise 2, .premise 3⟩

example : checkMembership ⟨[], []⟩ raw 0 map [] [] statement certificate = true := by decide +kernel
example : checkMembership ⟨[], []⟩ raw 0 map [] [] statement { certificate with condition := 5 } = false := by decide +kernel
example : checkMembership ⟨[], []⟩ raw 0 map [] [] statement { certificate with destination := 3 } = false := by decide +kernel
example : checkMembership ⟨[], []⟩ raw 0 map [] [] statement { certificate with left := .premise 3 } = false := by decide +kernel
example : checkMembership ⟨[], []⟩ #[.set 4 1 0 0, .jump 4 2 3] 0 map [] [] statement
    { certificate with code := [.setConstant (gpow 4) 1] } = false := by decide +kernel
example : checkMembership ⟨[], []⟩ raw 0 map [] [] (.call 1 "assert_in_k" [.var "y", .var "x"])
    certificate = false := by decide +kernel

#guard match Pinned.parsed with
  | some raw => FlowPinned.accepted raw
  | none => false
#guard match Pinned.parsed with
  | some raw => !(FlowPinned.accepted (raw.set! (CompilerData.function1.entry + 4) (.jump 8 7 4)))
  | none => false
#guard match Pinned.parsed with
  | some raw => !(FlowPinned.accepted (raw.set! (CompilerData.function1.entry + 7) (.jump 9 1 0)))
  | none => false

end LeanVmSecurityTests.GuestMembership
