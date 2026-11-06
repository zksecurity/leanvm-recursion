/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.NativeInstructionRefinement
public import LeanVmSecurity.Prover.Fast.NativeStack

/-! Scalar Keccak agreement and the direct emitter's logical-row specification. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast.Native
open LeanVmSecurity.Field LeanVmSecurity.Semantics BF64

/-- The native middle-state kernel has exactly the specification's twenty-five round-twelve lanes. -/
theorem middleState_eq (state : KeccakState) :
    (fun i : Fin 25 => (middleState (Array.ofFn state))[i.val]!) =
      LeanVmSecurity.Arithmetization.keccakMiddle state :=
  Fast.middle_eq state

/-- A bounded direct stack store is exactly the certified packed word store. -/
theorem store_packed (a : Packed.Buffer n) (hf : 8 * n < USize.size) (i : Fin n) (value : Word) :
    (store ⟨a.val.bytes, by rw [a.val.byteSize, a.property]; exact hf⟩
      (i.val.toUSize * 8) value).data = (Packed.write a i value).val.bytes := by
  rw [← writeWord_eq a i value hf]
  unfold store
  dsimp only
  split
  · rfl
  · next h =>
    exfalso
    apply h
    rw [byteOffset_eq i hf]
    have hs := a.val.byteSize
    rw [a.property] at hs
    have := i.isLt
    omega

/-- Direct stores retain the exact byte length of the preallocated stack. -/
theorem store_size (bytes : Bytes) (offset : USize) (value : Word) :
    (store bytes offset value).data.size = bytes.data.size := by
  unfold store
  dsimp only
  split
  · simp only [ByteArray.size_usetUInt32LE]
  · rfl

/-- Filling a column retains the exact preallocated stack length. -/
theorem column_size (f : Nat → Word) (count : Nat) (offset : USize) (bytes : Bytes) :
    (column f count offset bytes).data.size = bytes.data.size := by
  induction count generalizing offset bytes with
  | zero => rfl
  | succ count ih => rw [column, ih, store_size]

/-- Logical-row emission into the same final placements, excluding virtual Keccak outputs. -/
def emitArray (machine : Machine n) (step : WordStep) (offsets : Array USize) (index : USize)
    (bytes : Bytes) : Bytes := Id.run do
  let expanded := row machine step
  let width := match step.instruction with
    | .keccak .. => 90
    | _ => expanded.size
  let mut bytes := bytes
  for c in [0:width] do
    bytes := emit offsets index bytes c expanded[c]!
  return bytes

attribute [local irreducible] emit

set_option maxRecDepth 4096 in
/-- Fused scalar emission writes exactly the physical prefix of the native logical row. -/
theorem emitRow_eq (machine : Machine n) (step : WordStep) (offsets : Array USize) (index : USize)
    (bytes : Bytes) : emitRow machine step offsets index bytes = emitArray machine step offsets index bytes := by
  cases step with
  | mk pc fp instruction counts cells bc =>
    cases instruction <;>
      simp only [emitRow, emitArray, row,
        Std.Legacy.Range.forIn_eq_forIn_range', List.range'_succ, List.range'_zero,
        Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
        List.forIn_cons, List.forIn_nil, pure_bind, Id.run_pure,
        Id.run_bind] <;> rfl

end LeanVmSecurity.Prover.Fast.Native
