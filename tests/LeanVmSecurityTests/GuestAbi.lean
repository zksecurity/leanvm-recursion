/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Abi
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Abi

/-! Checked call parameters and return tuples reject ABI mutations and unavailable scalar premises. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestAbi
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- Two consecutive copy constraints bind exact caller and callee cells. -/
def copies : List Equation := [⟨.local (gpow 2), .local (gpow 6)⟩, ⟨.local (gpow 3), .local (gpow 7)⟩]

#guard checkTransfer copies (.stackBuf 2) (.buffer (gpow 2) 2) (.buffer (gpow 6) 2)
  (.buffer [.premise 0, .premise 1])
#guard !checkTransfer copies (.stackBuf 2) (.buffer (gpow 2) 2) (.buffer (gpow 6) 2)
  (.buffer [.premise 0])
#guard !checkTransfer copies (.stackBuf 2) (.buffer (gpow 2) 2) (.buffer (gpow 7) 2)
  (.buffer [.premise 0, .premise 1])
#guard !checkTransfer copies (.stackBuf 3) (.buffer (gpow 2) 2) (.buffer (gpow 6) 2)
  (.buffer [.premise 0, .premise 1])
#guard checkTransfer [] (.stackBuf 0) (.buffer 0 0) (.buffer 1 0) (.buffer [])
#guard (checkParameters ⟨[], []⟩ [("x", ⟨none, .scalar 2⟩)] copies
  [⟨"value", .runtime .scalar⟩] [.var "x"] [.runtime (.scalar 6) (.scalar (.premise 0))]).isSome
#guard (checkParameters ⟨[], []⟩ [("x", ⟨none, .scalar 2⟩)] copies
  [⟨"value", .runtime .scalar⟩] [.var "x"] [.runtime (.scalar 7) (.scalar (.premise 0))]).isNone
#guard (checkParameters ⟨[], []⟩ [] [] [⟨"N", .const⟩] [.lit 3] [.const]).isSome
#guard (checkParameters ⟨[], []⟩ [] [] [⟨"N", .const⟩] [.gen] [.const]).isSome
#guard (checkParameters ⟨[], []⟩ [] [] [⟨"N", .const⟩] [.lit 3, .lit 4] [.const]).isNone
#guard !checkTransfers copies [.scalar] [.scalar (.local (gpow 2))] [] []
#guard !checkTransfers copies [.scalar] [.scalar (.local (gpow 2))] [.scalar (.local (gpow 6))]
  [.scalar (.symm (.premise 0))]
#guard checkTransfers copies [.scalar] [.scalar (.local (gpow 2))] [.scalar (.local (gpow 6))]
  [.scalar (.premise 0)]

end LeanVmSecurityTests.GuestAbi
