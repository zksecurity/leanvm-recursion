/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.OccurrenceData
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.OccurrenceData

/-! Numeric occurrence decoding rejects malformed descriptors and preserves exact source order. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestOccurrenceData
open LeanVmSecurity.Recursion.Translation.Dsl
open OccurrenceData

#guard match flow "1 7 1 5 1 1 0 2 1 8 2 3 0 0" with
  | some [.node 7 1 5 [⟨some 0, .scalar 2⟩] [.node 8 2 3 [] []]] => true
  | _ => false
#guard (flow "1 7 1 5 1 1 0 2 1 8 2 3 0").isNone
#guard (flow "0 1").isNone
#guard (flow "0 x").isNone
#guard (flow "1 7 1 5 1 0 99 0").isNone
#guard match frame ["pointer"] "1 0 3 1 4 1 2 0" with
  | some [("pointer", ⟨none, .address (some 0) 4 (some (2, 0))⟩)] => true
  | _ => false
#guard (frame [] "1 0 0 0").isNone
#guard (frame ["pointer"] "1 0 3 1 4 2").isNone
#guard match hints "2 4 0 5 1 0 1 8 0" with
  | some [⟨4, []⟩, ⟨5, [⟨none, .stack 8 0⟩]⟩] => true
  | _ => false

end LeanVmSecurityTests.GuestOccurrenceData
