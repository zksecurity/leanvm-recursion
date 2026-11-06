/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.NativeColumnRefinement

/-! Word-indexed read equations for the native builder's preallocated bytes. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast.Native
open BF64

/-- Read a physical word by its numeric coordinate in the builder's packed byte buffer. -/
def wordAt (bytes : Bytes) (index : Nat) : Word :=
  ⟨(bytes.data.getUInt32LE! (8 * index)).toUInt64 |||
    ((bytes.data.getUInt32LE! (8 * index + 4)).toUInt64 <<< 32)⟩

/-- Reading native bytes agrees with the packed carrier's certified read. -/
theorem wordAt_asBytes (buffer : Packed.Buffer n) (fits : 8 * n < USize.size) (i : Fin n) :
    wordAt (asBytes buffer fits) i.val = Packed.read buffer i := rfl

/-- Every aligned native byte buffer is its fixed-length packed interpretation. -/
theorem asBytes_repack (bytes : Bytes) (size : bytes.data.size = 8 * n) :
    asBytes (⟨⟨n, bytes.data, size⟩, rfl⟩ : Packed.Buffer n)
      (by rw [← size]; exact bytes.fits) = bytes := by
  apply Bytes.ext_data
  rfl

/-- Native stores change exactly their one aligned physical word. -/
theorem wordAt_store (bytes : Bytes) (size : bytes.data.size = 8 * n) (i j : Fin n) (value : Word) :
    wordAt (store bytes (i.val.toUSize * 8) value) j.val =
      if i = j then value else wordAt bytes j.val := by
  let buffer : Packed.Buffer n := ⟨⟨n, bytes.data, size⟩, rfl⟩
  have fits : 8 * n < USize.size := by rw [← size]; exact bytes.fits
  have represented : asBytes buffer fits = bytes := asBytes_repack bytes size
  rw [← represented, store_asBytes, wordAt_asBytes, Packed.read_write, wordAt_asBytes]

/-- Complete column filling preserves the preallocated buffer length. -/
theorem writeColumn_size (bytes : Bytes) (start count : Nat) (f : Nat → Word) :
    (writeColumn bytes start count f).data.size = bytes.data.size := column_size _ _ _ _

/-- A column fill writes exactly its requested rows and retains every other physical word. -/
theorem wordAt_writeColumn (bytes : Bytes) (size : bytes.data.size = 8 * n)
    (start count : Nat) (bound : start + count ≤ n) (f : Nat → Word) (j : Fin n) :
    wordAt (writeColumn bytes start count f) j.val =
      if start ≤ j.val ∧ j.val < start + count then f (j.val - start) else wordAt bytes j.val := by
  let buffer : Packed.Buffer n := ⟨⟨n, bytes.data, size⟩, rfl⟩
  have fits : 8 * n < USize.size := by rw [← size]; exact bytes.fits
  have represented : asBytes buffer fits = bytes := asBytes_repack bytes size
  rw [← represented, writeColumn_asBytes buffer fits start count bound f, wordAt_asBytes,
    read_writeColumnBuffer buffer start count bound f j, wordAt_asBytes]

/-- Routed row emission changes exactly its named physical word and retains every other word. -/
theorem wordAt_emit (bytes : Bytes) (size : bytes.data.size = 8 * n)
    (offsets : Array USize) (column start index : Nat) (routed : offsets[column]! = (8 * start).toUSize)
    (inside : start + index < n) (value : Word) (j : Fin n) :
    wordAt (emit offsets index.toUSize bytes column value) j.val =
      if start + index = j.val then value else wordAt bytes j.val := by
  simp only [emit, routed, offset_add]
  simpa only [Fin.ext_iff] using wordAt_store bytes size ⟨start + index, inside⟩ j value

/-- Routed row emission preserves the preallocated byte count. -/
theorem emit_size (offsets : Array USize) (index : USize) (bytes : Bytes) (column : Nat) (value : Word) :
    (emit offsets index bytes column value).data.size = bytes.data.size := store_size _ _ _

/-- The preallocated committed buffer starts with the canonical zero word at every coordinate. -/
theorem wordAt_zeros (capacity : Nat) (fits : (ByteArray.zeros (8 * capacity)).size < USize.size)
    (index : Nat) : wordAt ⟨ByteArray.zeros (8 * capacity), fits⟩ index = ⟨0⟩ := by
  have defaultByte : (default : UInt8) = 0 := rfl
  have zeroRead (p : Prop) [Decidable p] : (if p then some (0 : UInt8) else none).getD 0 = 0 := by
    split <;> rfl
  unfold wordAt
  simp [ByteArray.zeros_eq, ByteArray.getUInt32LE!, ByteArray.get!, ByteArray.size, Array.getElem!_eq_getD,
    Array.getD_eq_getD_getElem?, Array.getElem?_replicate, defaultByte, zeroRead]

end LeanVmSecurity.Prover.Fast.Native
