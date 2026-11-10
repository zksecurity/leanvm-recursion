/-
Copyright (c) 2026 leanEthereum.
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Program
public import LeanVmSecurity.Recursion.Guest.Translation.Packing
public meta import LeanVmSecurity.Semantics.Instruction
public meta import LeanVmSecurity.Recursion.Guest.Translation.Program
public meta import LeanVmSecurity.Recursion.Guest.Translation.Packing

/-! Checked bindings from the full deployed program to the packing slice. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- The complete standalone `assert_canonical` body, including its ABI return. -/
def assertCode : Vector Instr 8 := #v[
  .xor (gpow 2) (gpow 4) (gpow 5),
  .setConstant (gpow 6) towerInv,
  .mulNative (gpow 5) (gpow 6) (gpow 7),
  .setConstant (gpow 8) 0,
  .jump (gpow 8) (gpow 4) (gpow 7),
  .setConstant (gpow 3) 0,
  .setConstant (gpow 9) 1,
  .jump (gpow 9) (gpow 0) (gpow 1)]

/-- The first inlined `canonical_limbs` check in `verify_tables`. -/
def canonicalCode : Vector Instr 3 := #v[
  .xor (gpow 8) (gpow 5957) (gpow 5958),
  .mulNative (gpow 5958) (gpow 2139) (gpow 5959),
  .jump (gpow 285) (gpow 5957) (gpow 5959)]

/-- The first inlined `pack64x2` check and output in `verify_sub`. -/
def packCode : Vector Instr 5 := #v[
  .setConstant (gpow 64) 0,
  .jump (gpow 64) (gpow 60) (gpow 61),
  .setConstant (gpow 65) tower,
  .mulNative (gpow 65) (gpow 61) (gpow 66),
  .xor (gpow 60) (gpow 66) (gpow 21)]

/-- Every instruction in all three slices equals the instruction at its compiler-resolved deployed PC. -/
theorem bindings_checked :
    (∀ i : Fin 8, Pinned.program.code ⟨17401 + i.val, by change 17401 + i.val < 2 ^ 19; omega⟩ = assertCode[i.val]) ∧
    (∀ i : Fin 3, Pinned.program.code ⟨23420 + i.val, by change 23420 + i.val < 2 ^ 19; omega⟩ = canonicalCode[i.val]) ∧
    (∀ i : Fin 5, Pinned.program.code ⟨58056 + i.val, by change 58056 + i.val < 2 ^ 19; omega⟩ = packCode[i.val]) := by
  native_decide

/-- Fetch the standalone packing check at each certified compiler PC. -/
theorem fetch_assert (i : Fin 8) :
    Pinned.program.fetch (gpow (17401 + i.val)) = some assertCode[i.val] := by
  rw [Program.fetch_gpow Pinned.program ⟨17401 + i.val, by change 17401 + i.val < 2 ^ 19; omega⟩, bindings_checked.1 i]

/-- Fetch the inlined decomposition at each certified compiler PC. -/
theorem fetch_canonical (i : Fin 3) :
    Pinned.program.fetch (gpow (23420 + i.val)) = some canonicalCode[i.val] := by
  rw [Program.fetch_gpow Pinned.program ⟨23420 + i.val, by change 23420 + i.val < 2 ^ 19; omega⟩, bindings_checked.2.1 i]

/-- Fetch the inlined two-lane packing at each certified compiler PC. -/
theorem fetch_pack (i : Fin 5) :
    Pinned.program.fetch (gpow (58056 + i.val)) = some packCode[i.val] := by
  rw [Program.fetch_gpow Pinned.program ⟨58056 + i.val, by change 58056 + i.val < 2 ^ 19; omega⟩, bindings_checked.2.2 i]

end LeanVmSecurity.Recursion.Translation
