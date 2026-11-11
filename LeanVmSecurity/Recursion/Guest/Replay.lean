/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Semantics.AddressLookup

/-! Chronological replay of the fixed-image instruction relation. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Check every transition and retain its pre-state, stopping at the complete final register pair. -/
def replay {κ : Nat} (prog : Program) (image : MemImage κ) :
    Nat → Regs K → Except CheckError (List (Regs K))
  | fuel, regs =>
    if regs = Regs.final prog then .ok []
    else match fuel with
      | 0 => .error .fuelExhausted
      | fuel + 1 => match stepIndexed prog image regs with
        | none => .error .invalidStep
        | some next => (replay prog image fuel next).map (regs :: ·)

end LeanVmSecurity.Recursion.GuestReader
