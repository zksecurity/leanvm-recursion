/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.InlineContexts

/-! Nested inline-call certificates retain the original arithmetic path and every surrounding operand. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestInlineContexts
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The inline template returns its exact runtime argument. -/
def ast : Ast := ⟨[⟨"identity", [⟨"x", .runtime .scalar⟩], [.scalar], [.return_ 1 [.var "x"]], true⟩], []⟩

/-- The caller input and result are fixed by actual instruction equalities. -/
def premises : List Equation := [⟨.local (gpow 2), .constant (literal 7)⟩,
  ⟨.mul (.add (.constant (literal 1)) (.local (gpow 2))) (.constant (literal 3)), .local (gpow 3)⟩]

/-- The original source expression contains a call under two arithmetic operands. -/
def expression : Expr := .mul (.add (.lit 1) (.call "identity" [.var "y"])) (.lit 3)

/-- The certified path retains both outer source operators and their evaluation order. -/
def context : ScalarContext := .mulLeft (.addRight .hole)

/-- The complete inline source body returns the exact aliased input. -/
def callee : StaticCertificate := .returned [.scalar (.left (.premise 0))]

example : (checkContextInline ast premises [("y", ⟨none, .scalar 2⟩)] context [.lexical] callee
  ⟨none, .scalar 3⟩ (.scalar (.premise 1)) (.let_ 2 "z" expression)).isSome = true := by decide +kernel
example : (checkContextInline ast premises [("y", ⟨none, .scalar 2⟩)] (.mulRight (.addRight .hole)) [.lexical] callee
  ⟨none, .scalar 3⟩ (.scalar (.premise 1)) (.let_ 2 "z" expression)).isSome = false := by decide +kernel
example : (checkContextInline ast premises [("y", ⟨none, .scalar 2⟩)] context [.lexical] callee
  ⟨none, .scalar 4⟩ (.scalar (.premise 1)) (.let_ 2 "z" expression)).isSome = false := by decide +kernel
example : (checkContextInline ast premises [("y", ⟨none, .scalar 2⟩)] context [.lexical] callee
  ⟨some 7, .scalar 3⟩ (.scalar (.premise 1)) (.let_ 2 "z" expression)).isSome = false := by decide +kernel
example : (checkContextInline ast premises [("y", ⟨none, .scalar 2⟩)] context [.lexical] callee
  ⟨none, .scalar 3⟩ (.scalar (.premise 1))
  (.let_ 2 "z" (.mul (.add (.lit 2) (.call "identity" [.var "y"])) (.lit 3)))).isSome = false := by decide +kernel

end LeanVmSecurityTests.GuestInlineContexts
