/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.Scalar
public import CompStark.Sumcheck.PackedFold
public import CompStark.Sumcheck.IndexFold
/-! Addressable packed extension state for the bus product-tree descent. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open CompStark.Sumcheck

/-- An addressable scalar table with contiguous machine-word coordinate planes. -/
structure ScalarBuffer where
  /-- Number of stored extension scalars. -/
  length : Nat
  /-- Three packed coordinate planes. -/
  data : PackedScalars length
  /-- Every native byte offset is representable. -/
  bounded : 8 * length < USize.size

/-- Logical coordinate order of packed bus state. -/
def ScalarBuffer.toArray (buffer : ScalarBuffer) : Array Scalar :=
  buffer.data.toArray buffer.bounded

/-- Logical and packed state have the same length. -/
@[simp] theorem ScalarBuffer.size_toArray (buffer : ScalarBuffer) :
    buffer.toArray.size = buffer.length := PackedScalars.size_toArray ..

/-- Materialize addressable bus state, rejecting an unrepresentable native allocation. -/
def ScalarBuffer.ofArray (values : Array Scalar) : Except String ScalarBuffer :=
  if hn : 8 * values.size < USize.size then
    .ok ⟨values.size, PackedScalars.ofArray values hn, hn⟩
  else .error "bus scalar buffer exceeds the native address space"

/-- Every successful conversion preserves the complete logical scalar table. -/
theorem ScalarBuffer.ofArray_refines (values : Array Scalar) (buffer : ScalarBuffer)
    (h : ScalarBuffer.ofArray values = .ok buffer) : buffer.toArray = values := by
  unfold ScalarBuffer.ofArray at h
  split at h
  · cases h
    exact PackedScalars.toArray_ofArray ..
  · cases h

/-- Padded scalar reads use native indices throughout the arithmetic kernel. -/
@[inline] def ScalarBuffer.getD (buffer : ScalarBuffer) (i : USize) (padding : Scalar) : Scalar :=
  buffer.data.getD buffer.bounded i padding

/-- Native padded reads are exactly optional logical-array reads. -/
theorem ScalarBuffer.getD_refines (buffer : ScalarBuffer) (i : USize) (padding : Scalar) :
    buffer.getD i padding = (buffer.toArray[i.toNat]?).getD padding :=
  PackedScalars.getD_eq ..

/-- Fold adjacent four-column row pairs without unpacking either input or output. -/
def ScalarBuffer.foldChildren (buffer : ScalarBuffer) (r : Prepared) : ScalarBuffer :=
  have hp : 2 * (buffer.length / 8) * 4 ≤ buffer.length := by omega
  ⟨buffer.length / 8 * 4,
    foldPacked r (buffer.length / 8) 4 buffer.length buffer.data buffer.bounded hp,
    by have := buffer.bounded; omega⟩

/-- Four-column child restriction specializes native pair addressing before filling the output. -/
def ScalarBuffer.foldChildrenFour (buffer : ScalarBuffer) (r : Prepared) : ScalarBuffer :=
  have hp : 2 * (buffer.length / 8) * 4 ≤ buffer.length := by omega
  have hn : 8 * (buffer.length / 8 * 4) < USize.size := by have := buffer.bounded; omega
  ⟨buffer.length / 8 * 4,
    fillScalars (buffer.length / 8 * 4) hn fun i hi =>
      let low := 2 * i - i % 4
      let high := low + 4
      r.interpolate
        (buffer.data.read low (by
          change (2 * i - i % (4 : Nat).toUSize).toNat < buffer.length
          rw [(packedPairIndices (buffer.length / 8) 4 buffer.length buffer.bounded hp i hi).1]
          have := pairIndex_lt (buffer.length / 8) 4 ⟨i.toNat, hi⟩
          dsimp only at *; omega) buffer.bounded)
        (buffer.data.read high (by
          change (2 * i - i % (4 : Nat).toUSize + (4 : Nat).toUSize).toNat < buffer.length
          rw [(packedPairIndices (buffer.length / 8) 4 buffer.length buffer.bounded hp i hi).2]
          have := pairIndex_lt (buffer.length / 8) 4 ⟨i.toNat, hi⟩
          dsimp only at *; omega) buffer.bounded), hn⟩

/-- Fixed-width native addressing preserves the complete packed child fold. -/
@[csimp] theorem ScalarBuffer.foldChildren_code :
    ScalarBuffer.foldChildren = ScalarBuffer.foldChildrenFour := rfl

/-- Packed child restriction has exactly the scalar fold's logical table. -/
theorem ScalarBuffer.foldChildren_refines (buffer : ScalarBuffer) (r : Prepared) :
    (buffer.foldChildren r).toArray =
      (fold r (buffer.length / 8) 4
        (Vector.ofFn fun i => buffer.toArray[i.val]!)).toArray :=
  foldPacked_toArray r (buffer.length / 8) 4 buffer.length buffer.data buffer.bounded (by omega)

/-- A child offset has its exact machine value inside an addressable equality table. -/
theorem childOffset (count : Nat) (hn : 8 * count < USize.size)
    (i : USize) (hi : i.toNat < count) (c : Fin 8) :
    (8 * i + c.val.toUSize).toNat = 8 * i.toNat + c.val := by
  have hs : 2 ^ System.Platform.numBits = USize.size := rfl
  have h8 : (8 : USize).toNat = 8 := USize.toNat_ofNat_of_lt' (lt_of_lt_of_le (by decide) USize.le_size)
  have hc : c.val.toUSize.toNat = c.val := USize.toNat_ofNat_of_lt' (by have := c.isLt; omega)
  have hm : (8 * i).toNat = 8 * i.toNat := by
    rw [USize.toNat_mul, h8, hs, Nat.mod_eq_of_lt (by omega)]
  rw [USize.toNat_add, hm, hc, hs, Nat.mod_eq_of_lt (by have := c.isLt; omega)]

end LeanVmSecurity.Prover.Bus
