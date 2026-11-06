/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Instance.Parameters

/-! Kernel-checked non-vacuity of the concrete physical parameter constructor. -/

@[expose] public section

namespace LeanVmSecurityTests.Instance

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Protocol LeanVmSecurity.Instance

/-- One final bytecode instruction at the minimum bytecode size. -/
def smallProgram : Program := ⟨0, by decide, fun _ => .setConstant 1 0⟩

/-- Empty executed prefixes with the mandatory minimum physical memory and Keccak padding. -/
def smallLayout : Layout := ⟨fun _ => 0, 16⟩

/-- The minimum layout satisfies every verifier-announced row and memory cap. -/
theorem smallLayout_valid : smallLayout.Valid := by
  refine ⟨fun _ => Nat.zero_le _, by decide, by decide⟩

/-- Zero public input words. -/
def smallInput : PublicInput := ⟨fun _ => 0⟩

/-- A concrete bundle with all structural, encoding and decoder proofs checked by the kernel. -/
noncomputable def smallParameters :
    LeanVmSecurity.Compose.Parameters smallProgram smallInput
      (stackVars smallProgram smallLayout) (packs smallLayout) :=
  parameters smallLayout smallProgram smallInput smallLayout_valid (standardChoices (fun _ _ => 256))

example : Nonempty (LeanVmSecurity.Compose.Parameters smallProgram smallInput
    (stackVars smallProgram smallLayout) (packs smallLayout)) := ⟨smallParameters⟩

end LeanVmSecurityTests.Instance
