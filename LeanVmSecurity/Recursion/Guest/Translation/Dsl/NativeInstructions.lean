/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Program
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.NativeArithmetic

/-! The exact raw instruction decoder compiles generator offsets through certified word powers. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.NativeInstructions
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open Translation.Pinned

/-- Decode the original instruction grammar under the certified generator-power compiler rule. -/
def instruction : RawInstruction → Instr
  | .xor a b c => .xor (gpow a) (gpow b) (gpow c)
  | .mul a b c => .mulNative (gpow a) (gpow b) (gpow c)
  | .set o c0 c1 c2 => .setConstant (gpow o) (E.ofLimbs (K.ofBits c0) (K.ofBits c1) (K.ofBits c2))
  | .deref o1 o2 o3 mode => .deref (gpow o1) (gpow o2) (gpow o3) mode
  | .jump oc od of => .jump (gpow oc) (gpow od) (gpow of)
  | .keccak m0 m1 m2 m3 tail b8 cap out oi oo =>
    .keccak ![gpow m0, gpow m1, gpow m2, gpow m3] (gpow tail) (gpow b8)
      (gpow cap) (gpow out) oi oo

/-- Every compiled decoded instruction is definitionally the original specification instruction. -/
@[csimp] theorem instruction_eq : RawInstruction.instruction = instruction := by
  funext raw
  cases raw <;> rfl

end LeanVmSecurity.Recursion.Translation.Dsl.NativeInstructions
