/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.PcsTransport
public import LeanVmSecurity.Prover.Fast.NativePackedExt
public import Mathlib.Data.List.OfFn

/-! Exact production leaf framing by contiguous packed-byte slices. -/
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.Prover.PcsNative
open LeanVmSecurity.Field BF64

/-- Removing high bits before narrowing to a byte preserves the byte. -/
theorem byte_unmask (x : UInt64) : (x &&& 255).toUInt8 = x.toUInt8 := by
  apply UInt8.toNat_inj.mp
  change (x.toNat &&& (2^8-1)) % 2^8 = x.toNat % 2^8
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

/-- A packed field word serializes to the eight bytes retained in the source buffer. -/
theorem packed_wordBytes (buffer : Packed.Buffer n) (i : Fin n) :
    Commit.wordBytes (Packed.read buffer i).toField =
      List.ofFn fun k : Fin 8 => buffer.val.bytes[8*i.val+k.val]! := by
  change List.ofFn (fun k : Fin 8 =>
    (((Packed.read buffer i).val >>> (8*k.val).toUInt64) &&& 255).toUInt8) = _
  simp only [byte_unmask]
  congr 1
  funext k
  exact Fast.Native.packed_read_byte buffer i k

/-- Frame a complete leaf by copying its contiguous packed bytes. -/
def packedMerkleRow (buffer : Packed.Buffer n) (start count : Nat)
    (bound : start+count ≤ n) (fits : 8*count < USize.size) : CompStark.Keccak.Merkle.Row :=
  let bytes := buffer.val.bytes.extract (8*start) (8*(start+count))
  have size : bytes.size = 8*count := by
    have source : buffer.val.bytes.size = 8*n :=
      buffer.val.byteSize.trans (congrArg (8*·) buffer.property)
    simp only [bytes, ByteArray.size_extract, source]
    rw [Nat.min_eq_left (by omega)]
    omega
  ⟨bytes, by rw [size]; exact fits, by rw [size]; omega⟩

/-- Packed slicing preserves the exact mathematical little-endian field-word leaf image. -/
theorem packedMerkleRow_eq (buffer : Packed.Buffer n) (start count : Nat)
    (bound : start+count ≤ n) (fits : 8*count < USize.size) :
    packedMerkleRow buffer start count bound fits =
      PcsTransport.merkleRow ((List.finRange count).map fun i =>
        (Packed.read buffer ⟨start+i.val, by have := i.isLt; omega⟩).toField)
        (by simpa only [List.length_map, List.length_finRange] using fits) := by
  have source : buffer.val.bytes.size = 8*n :=
    buffer.val.byteSize.trans (congrArg (8*·) buffer.property)
  have grouped : List.ofFn (fun i : Fin (count*8) => buffer.val.bytes[8*start+i.val]!) =
      List.flatten (List.ofFn fun i : Fin count => List.ofFn fun k : Fin 8 =>
        buffer.val.bytes[8*(start+i.val)+k.val]!) := by
    rw [List.ofFn_mul]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    apply congrArg List.ofFn
    funext k
    dsimp only
    congr 1
    omega
  have row_ext (a b : CompStark.Keccak.Merkle.Row) (same : a.bytes = b.bytes) : a = b := by
    cases a
    cases b
    cases same
    rfl
  apply row_ext
  change buffer.val.bytes.extract (8*start) (8*(start+count)) =
    Commit.leafBytes ((List.finRange count).map fun i =>
      (Packed.read buffer ⟨start+i.val, by have := i.isLt; omega⟩).toField)
  unfold Commit.leafBytes
  simp only [List.finRange, List.flatMap_def, List.map_ofFn, Function.comp_def, packed_wordBytes]
  rw [← grouped]
  apply ByteArray.ext
  apply Array.ext
  · simp only [ByteArray.size_data, ByteArray.size_extract, source, List.size_toArray, List.length_ofFn]
    rw [Nat.min_eq_left (by omega)]
    omega
  · intro j hj hk
    change (buffer.val.bytes.extract (8*start) (8*(start+count)))[j] = _
    rw [ByteArray.getElem_extract]
    simp only [List.getElem_toArray, List.getElem_ofFn]
    rw [getElem!_pos buffer.val.bytes (8*start+j) (by have := ByteArray.getElem_extract_aux hj; omega)]

end LeanVmSecurity.Prover.PcsNative
