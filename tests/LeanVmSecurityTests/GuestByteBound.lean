/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ByteBoundSynthesis
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ByteBoundSynthesis

/-! Counter-width regressions retain full table contents, exact selectors and every unused upper byte. -/

set_option autoImplicit false
@[expose] section
namespace LeanVmSecurityTests.GuestByteBound
open LeanVmSecurity.Field LeanVmSecurity.Recursion.Translation.Dsl

/-- One exact two-entry table suffices to exercise variable byte lookup and Horner scaling. -/
def table : Term := .constant (ofK (gpow 100))

/-- Every source byte lookup retains its actual independently constrained selector. -/
def byte (i : Nat) : Term := .load (.mul table (.local (gpow (2 + i)))) 1

/-- The counter contains four variable bytes with their original little-endian polynomial weights. -/
def counter : Term := .add (byte 0) (.mul (.add (byte 1)
  (.mul (.add (byte 2) (.mul (byte 3) (.constant (ofK (gpow 8)))))
    (.constant (ofK (gpow 8))))) (.constant (ofK (gpow 8))))

/-- Selector bounds and exact table contents are the only hypotheses supplied to width search. -/
def facts : List Equation :=
  [⟨.load table 1, .constant (ofK (K.ofBits 0))⟩,
   ⟨.load table g, .constant (ofK (K.ofBits 255))⟩] ++
  (List.range 4).map (fun i => ⟨FiniteRoots.term (.local (gpow (2 + i))) 0 2, .constant 0⟩) ++
  (List.range 4).map (fun i => ⟨byte i, byte i⟩)

/- Four independently selected bytes reconstruct a counter with all upper ninety-six bits zero. -/
#guard (ByteBoundSynthesis.candidate facts counter).any (fun proof => proof.check facts == some counter)

/- A source byte with bit thirty-two set cannot supply a four-byte counter. -/
#guard (ByteBound.Evidence.literal (ofK (K.ofBits 0x100000000))).check [] = none

/- Nonzero second coefficients cannot hide outside the selected source length. -/
#guard (ByteBound.Evidence.literal (E.ofLimbs 0 1 0)).check [] = none

/- A missing table entry leaves an actual variable source byte unproved. -/
#guard (ByteBoundSynthesis.candidate facts.tail counter).isSome = false

/- A selector without its checked finite range cannot borrow the byte table's bound. -/
#guard (ByteBoundSynthesis.candidate (facts.take 2) (byte 0)).isSome = false

end LeanVmSecurityTests.GuestByteBound
