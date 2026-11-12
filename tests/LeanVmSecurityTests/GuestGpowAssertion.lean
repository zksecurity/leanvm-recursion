/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Synthesis
public meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Synthesis

/-! Generator-power assertions require an actual defined indirect read of the exact original source scalar. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestGpowAssertion
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The original source pointer retains its exact physical caller cell. -/
def map : FrameMap := [("gap", ⟨none, .scalar 2⟩)]

/-- The source assertion consumes one exact generator-power operand. -/
def statement : Stmt := .call 7 "assert_gpow" [.var "gap"]

/-- The actual guest instruction demands a defined read through the source pointer. -/
def facts : List Equation := [⟨.load (.local (gpow 2)) 1, .local (gpow 3)⟩]

#guard (GpowAssertion.check ⟨[], []⟩ map facts statement (.premise 0)).isSome
#guard (checkFrameStep ⟨[], []⟩ map facts statement (.gpow (.premise 0))) == some map
#guard (Synthesis.clause ⟨[], []⟩ facts map statement ⟨7, []⟩).isSome
#guard (GpowAssertion.check ⟨[], []⟩ map [] statement (.premise 0)).isNone
#guard (GpowAssertion.check ⟨[], []⟩ map [⟨.local (gpow 2), .local (gpow 2)⟩]
  statement (.premise 0)).isNone
#guard (GpowAssertion.check ⟨[], []⟩ [("gap", ⟨none, .scalar 4⟩)] facts
  statement (.premise 0)).isNone
#guard (GpowAssertion.check ⟨[], []⟩ map facts
  (.call 7 "hint_decompose_bits" [.var "gap"]) (.premise 0)).isNone
#guard (GpowAssertion.check ⟨[], []⟩ map facts
  (.call 7 "assert_gpow" [.var "gap", .var "gap"]) (.premise 0)).isNone

end LeanVmSecurityTests.GuestGpowAssertion
