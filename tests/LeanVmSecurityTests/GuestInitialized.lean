/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Synthesis
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Synthesis

/-! Source initialized lists retain their exact physical run and every demanded initializer. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestInitialized
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- A source initialized list contains a literal and a demanded scalar input. -/
def statement : Stmt := .let_ 7 "buffer" (.listLit [.lit 7, .var "x"])

/-- The original scalar input has its exact independent frame binding. -/
def map : FrameMap := [("x", ⟨none, .scalar 2⟩)]

/-- Each actual initialized cell has its original stored value. -/
def facts : List Equation := [⟨.local (gpow 10), .constant (literal 7)⟩,
  ⟨.local (gpow 11), .local (gpow 2)⟩]

/-- Candidate generation must pass the existing independent physical-store checker. -/
def accepts (premises : List Equation) (offset width : Nat) : Bool :=
  ((Synthesis.clause ⟨[], []⟩ premises map statement ⟨7, [⟨none, .stack offset width⟩]⟩).bind
    (checkFrameStep ⟨[], []⟩ map premises statement)).isSome

#guard accepts facts 10 2
#guard !accepts [] 10 2
#guard !accepts facts.tail 10 2
#guard !accepts (facts.take 1) 10 2
#guard !accepts facts 11 2
#guard !accepts facts 10 1
#guard !accepts [facts[0], ⟨.local (gpow 11), .local (gpow 3)⟩] 10 2

end LeanVmSecurityTests.GuestInitialized
