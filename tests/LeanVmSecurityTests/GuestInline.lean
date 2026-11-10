/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Control
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Control

/-! Inline certificates check source specialization, exact physical aliases and lexical scope restoration. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestInline
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The inline template asserts its runtime value and exact Const instantiation. -/
def ast : Ast := ⟨[⟨"check", [⟨"y", .runtime .scalar⟩, ⟨"n", .const⟩], [],
  [.assertEq 1 (.var "y") (.lit 7), .assertEq 2 (.var "n") (.lit 3),
   .let_ 3 "y" (.lit 0), .return_ 4 []], true⟩], []⟩

/-- The caller's runtime value is tied to its actual frame cell by an instruction equality. -/
def premises : List Equation := [⟨.local (gpow 2), .constant (literal 7)⟩]

/-- The caller keeps its exact runtime scalar and absent integer reading. -/
def map : FrameMap := [("y", ⟨none, .scalar 2⟩)]

/-- An inline call must restore its caller's binding after the callee shadows the same name. -/
def body : List Stmt := [.call 5 "check" [.var "y", .lit 3], .return_ 6 [.var "y"]]

/-- Every callee assertion, local binding and source return is checked before the caller continues. -/
def certificate : StaticCertificate := .inlineCall
  [.runtime (.scalar 2) (.scalar (.left (.premise 0))), .const]
  (.step (.assertion (.premise 0)) (.step (.assertion (.constant (literal 3)))
    (.step (.binding ⟨some 0, .constant (0, 0, 0)⟩ (.scalar (.constant 0))) (.returned []))))
  (.returned [.scalar (.left (.premise 0))])

#guard (checkStaticBody ast premises map body certificate).isSome
#guard !(checkStaticBody ast premises map [.call 5 "check" [.var "y", .lit 2], .return_ 6 [.var "y"]] certificate).isSome
#guard !(checkStaticBody ast premises map [.call 5 "check" [.var "y"], .return_ 6 [.var "y"]] certificate).isSome
#guard !(checkStaticBody ast premises [("y", ⟨none, .scalar 3⟩)] body certificate).isSome
#guard match checkStaticBody ast premises map body certificate with
  | some values => decide (values = [.scalar (.local (gpow 2))])
  | none => false

end LeanVmSecurityTests.GuestInline
