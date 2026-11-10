/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Control
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Control

/-! Inline result certificates reject altered arity, metadata and destination locations. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestInlineResults
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- Two inline templates return either one value or a complete pair. -/
def ast : Ast := ⟨[
  ⟨"identity", [⟨"x", .runtime .scalar⟩], [.scalar], [.return_ 1 [.var "x"]], true⟩,
  ⟨"pair", [⟨"x", .runtime .scalar⟩], [.scalar, .scalar], [.return_ 2 [.var "x", .lit 4]], true⟩], []⟩

/-- Every caller input and copied result is established by an actual equality premise. -/
def premises : List Equation := [⟨.local (gpow 2), .constant (literal 7)⟩,
  ⟨.local (gpow 3), .constant (literal 7)⟩, ⟨.local (gpow 4), .constant (literal 4)⟩]

/-- The caller's original binding is retained while returned values acquire checked locations. -/
def map : FrameMap := [("y", ⟨none, .scalar 2⟩)]

/-- The inline argument aliases the caller's exact runtime cell. -/
def parameters : List InlineParameterEvidence := [.runtime (.scalar 2) (.scalar (.left (.premise 0)))]

/-- A pair return binds both exact result locations and evaluates the caller's complete return. -/
def pair : StaticCertificate := .inlineBind parameters
  (.returned [.scalar (.left (.premise 0)), .scalar (.constant (literal 4))])
  [⟨none, .scalar 3⟩, ⟨none, .scalar 4⟩]
  [.scalar (.trans (.premise 0) (.symm (.premise 1))), .scalar (.symm (.premise 2))]
  (.returned [.scalar (.left (.premise 1)), .scalar (.left (.premise 2))])

/-- Scalar-call results use the same exact-location rule as tuple components. -/
def single : StaticCertificate := .inlineBind parameters
  (.returned [.scalar (.left (.premise 0))]) [⟨none, .scalar 3⟩]
  [.scalar (.trans (.premise 0) (.symm (.premise 1)))]
  (.returned [.scalar (.left (.premise 1))])

#guard (checkStaticBody ast premises map [.letTuple 3 ["a", "b"] "pair" [.var "y"],
  .return_ 4 [.var "a", .var "b"]] pair).isSome
#guard (checkStaticBody ast premises map [.let_ 3 "a" (.call "identity" [.var "y"]),
  .return_ 4 [.var "a"]] single).isSome
#guard !(checkStaticBody ast premises map [.letTuple 3 ["a"] "pair" [.var "y"],
  .return_ 4 [.var "a"]] pair).isSome
#guard !(checkStaticBody ast premises map [.let_ 3 "a" (.call "pair" [.var "y"]),
  .return_ 4 [.var "a"]] pair).isSome
#guard !(checkInlineResults premises map ["a"] [.scalar (.local (gpow 2))]
  [⟨some 7, .scalar 3⟩] [.scalar (.trans (.premise 0) (.symm (.premise 1)))]).isSome
#guard !(checkInlineResults premises map ["a"] [.scalar (.local (gpow 2))]
  [⟨none, .scalar 4⟩] [.scalar (.trans (.premise 0) (.symm (.premise 1)))]).isSome

#guard (checkInlineParameters ast [("buffer", ⟨none, .stack 8 2⟩)] []
  [⟨"p", .runtime (.stackBuf 2)⟩] [.var "buffer"] [.runtime (.stack 8 2) .pure]).isSome
#guard !(checkInlineParameters ast [("buffer", ⟨none, .stack 8 2⟩)] []
  [⟨"p", .runtime (.stackBuf 2)⟩] [.var "buffer"] [.runtime (.stack 9 2) .pure]).isSome
#guard !(checkInlineParameters ast [("buffer", ⟨none, .stack 8 2⟩)] []
  [⟨"p", .runtime (.stackBuf 3)⟩] [.var "buffer"] [.runtime (.stack 8 2) .pure]).isSome
#guard !(checkInlineResults [] [] ["p"] [.buffer (gpow 8) 2] [⟨none, .stack 9 2⟩] [.pure]).isSome

end LeanVmSecurityTests.GuestInlineResults
