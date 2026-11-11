/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-! Total decoding of fixed-width compiler metadata into typed witness destinations. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestLayout

/-- One compiler-resolved witness destination at its exact instruction. -/
structure WitnessSite where
  /-- Instruction carrying the zero-cycle hint. -/
  pc : Nat
  /-- Whether the frame cell contains a heap pointer. -/
  heap : Bool
  /-- Frame offset of the data or heap pointer. -/
  offset : Nat
  /-- Offset within the destination allocation. -/
  start : Nat
  /-- Number of extension cells. -/
  size : Nat

/-- Unpack 81-bit records: four 20-bit natural fields and a one-bit heap flag.
    The generator checks every field's range before packing, and records retain emission order. -/
def unpackSites : Nat → Nat → List WitnessSite
  | 0, _ => []
  | count + 1, packed =>
      ⟨packed % 1048576, (packed / 1048576) % 2 == 1,
        (packed / 2097152) % 1048576, (packed / 2199023255552) % 1048576,
        (packed / 2305843009213693952) % 1048576⟩ ::
      unpackSites count (packed / 2417851639229258349412352)

/-- Each declared record contributes exactly one typed destination. -/
theorem unpackSites_length (count packed : Nat) : (unpackSites count packed).length = count := by
  induction count generalizing packed with
  | zero => rfl
  | succ count ih => exact congrArg Nat.succ (ih _)

end LeanVmSecurity.Recursion.GuestLayout
