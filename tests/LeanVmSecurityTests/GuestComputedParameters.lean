/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Synthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Anchors
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Synthesis

/-! Computed inline arguments preserve exact symbolic values and unused enclosing aliases. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestComputedParameters
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The caller keeps an enclosing physical buffer and one runtime scalar. -/
def caller : FrameMap := [("buffer", ⟨none, .anchoredStack [7] 12 3⟩), ("x", ⟨none, .scalar 4⟩)]

/-- Actual instruction facts establish both reads used by a computed product. -/
def premises : List Equation := [⟨.local (gpow 4), .local (gpow 4)⟩]

/-- The product remains a symbolic expression in the caller's active frame. -/
def product : Term := .mul (.local (gpow 4)) (.constant (literal 2))

/-- Every consumed scalar operand has a checked definedness derivation. -/
def computed : InlineParameterEvidence := .runtime (.computed product)
  (.scalar (.mul (.premise 0) (.constant (literal 2))))

#guard (checkInlineParameters ⟨[], []⟩ caller premises [⟨"p", .runtime .scalar⟩]
  [.mul (.var "x") (.lit 2)] [computed]).isSome
#guard !(checkInlineParameters ⟨[], []⟩ caller premises [⟨"p", .runtime .scalar⟩]
  [.mul (.var "x") (.lit 3)] [computed]).isSome
#guard !(checkInlineParameters ⟨[], []⟩ caller [] [⟨"p", .runtime .scalar⟩]
  [.mul (.var "x") (.lit 2)] [computed]).isSome
#guard (checkInlineParameters ⟨[], []⟩ caller [] [⟨"p", .runtime .scalar⟩]
  [.var "buffer"] [.lexical]).isSome
#guard !(checkInlineParameters ⟨[], []⟩ caller [] [⟨"p", .runtime .scalar⟩]
  [.var "missing"] [.lexical]).isSome
#guard !(checkInlineParameters ⟨[], []⟩ caller [] [⟨"p", .runtime .scalar⟩]
  [.lit 0] [.lexical]).isSome
#guard !(Compiler.FrameBinding.check 100 ⟨none, .computed product⟩)

/-- A computed argument follows the exact saved frame used by every original operand. -/
theorem anchored (read : K → Option E) (fp parent : K)
    (resolved : Compiler.resolveFrame read fp (Compiler.frameTerm [7]) = some parent) :
    ((Compiler.Location.computed product).anchor [7]).eval read fp =
      (Compiler.Location.computed product).eval read parent :=
  Compiler.Location.anchor_eval _ read fp parent [7] resolved

end LeanVmSecurityTests.GuestComputedParameters
