/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Slice
public import LeanVmSecurity.Semantics.Executable
meta import LeanVmSecurity.Recursion.Guest.Translation.Slice
meta import LeanVmSecurity.Semantics.Executable

/-! Deployed-bytecode acceptance and malicious-advice rejection for the canonical packing slice. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestTranslation
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Recursion.Translation

/-- A complete checker frame with arbitrary input and low-limb advice and a fixed sentinel return. -/
def checkerImage (word low : E) : MemImage 4 := fun i =>
  match i.val with
  | 0 => ofK (gpow (2 ^ 19 - 1))
  | 1 => 1
  | 2 => word
  | 4 => low
  | 5 => word + low
  | 6 => towerInv
  | 7 => (word + low) * towerInv
  | 9 => 1
  | _ => 0

/-- Exact address hints cover all fetched instructions and all touched memory cells. -/
def addresses : List Nat := List.range 10 ++ (List.range 8).map (17401 + ·) ++ [2 ^ 19 - 1]

#guard runToHalt Pinned.program (checkerImage (E.ofLimbs 3 5 0) (ofK 3)) addresses 8
  ⟨gpow 17401, 1⟩ = .ok 8
#guard (runToHalt Pinned.program (checkerImage (E.ofLimbs 3 5 0) (ofK 4)) addresses 8
  ⟨gpow 17401, 1⟩).toOption.isNone
#guard (runToHalt Pinned.program (checkerImage (E.ofLimbs 3 5 1) (ofK 3)) addresses 8
  ⟨gpow 17401, 1⟩).toOption.isNone
#guard (runToHalt Pinned.program (checkerImage (E.ofLimbs 3 5 0) tower) addresses 8
  ⟨gpow 17401, 1⟩).toOption.isNone
#guard (runToHalt Pinned.program (checkerImage (E.ofLimbs 3 5 0) (ofK 3)) addresses 7
  ⟨gpow 17401, 1⟩).toOption.isNone
#guard Pinned.rawInstruction [3, 0, 0, 0, 3] |>.isNone
#guard Pinned.rawInstruction [5, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0] |>.isNone

end LeanVmSecurityTests.GuestTranslation
