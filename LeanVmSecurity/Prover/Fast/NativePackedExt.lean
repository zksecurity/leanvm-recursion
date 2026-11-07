/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.NativeColumnRefinement

/-! Byte identity from the complete indexed words of packed buffers. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast.Native
open BF64

/-- Extract one byte from the little-endian packing of eight bytes. -/
theorem unpack_eight (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (k : Fin 8) :
    (((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)).toUInt64 |||
      ((b4.toUInt32 ||| (b5.toUInt32 <<< 8) ||| (b6.toUInt32 <<< 16) ||| (b7.toUInt32 <<< 24)).toUInt64 <<< 32))
      >>> UInt64.ofNat (8 * k.val)).toUInt8 = #[b0, b1, b2, b3, b4, b5, b6, b7][k.val]! := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  fin_cases k <;> interval_cases i <;>
    simp only [Nat.reduceMul,
      UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or,
      UInt32.toBitVec_toUInt64, UInt32.toBitVec_or, UInt8.toBitVec_toUInt32,
      UInt32.toBitVec_shiftLeft, UInt64.toBitVec_shiftLeft,
      BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.toNat_umod] <;>
    simp [BitVec.getLsbD_of_ge]

/-- Each byte of an allocated packed word is recovered from that word's scalar coordinate. -/
theorem packed_read_byte (buffer : Packed.Buffer n) (i : Fin n) (k : Fin 8) :
    ((Packed.read buffer i).val >>> UInt64.ofNat (8 * k.val)).toUInt8 =
      buffer.val.bytes[8 * i.val + k.val]! := by
  have size : buffer.val.bytes.size = 8 * n := buffer.val.byteSize.trans (congrArg (8 * ·) buffer.property)
  simp only [Packed.read, Packed.get, ByteArray.getUInt32LE, ByteArray.getUInt32LE!,
    show 8 * i.val + 4 ≤ buffer.val.bytes.size by have := i.isLt; omega,
    show 8 * i.val + 4 + 4 ≤ buffer.val.bytes.size by have := i.isLt; omega, ↓reduceIte]
  rw [unpack_eight]
  fin_cases k <;> simp only [Nat.reduceAdd, List.getElem!_toArray, List.getElem!_cons_zero,
    List.getElem!_cons_succ, ByteArray.get!_eq_getElem!, Nat.add_assoc, Nat.add_zero]

/-- Complete indexed word equality implies byte-for-byte equality of fixed-length packed buffers. -/
theorem packed_bytes_ext (a b : Packed.Buffer n) (equal : ∀ i : Fin n, Packed.read a i = Packed.read b i) :
    a.val.bytes = b.val.bytes := by
  have sizes : a.val.bytes.size = b.val.bytes.size := by
    rw [a.val.byteSize, b.val.byteSize, a.property, b.property]
  apply ByteArray.ext
  apply Array.ext
  · exact sizes
  · intro j ha hb
    have hn : j < 8 * n := by
      change j < a.val.bytes.size at ha
      rwa [a.val.byteSize, a.property] at ha
    let i : Fin n := ⟨j / 8, by omega⟩
    let k : Fin 8 := ⟨j % 8, Nat.mod_lt _ (by decide)⟩
    have atByte := congrArg (fun word : Word => (word.val >>> UInt64.ofNat (8 * k.val)).toUInt8) (equal i)
    rw [packed_read_byte a i k, packed_read_byte b i k] at atByte
    have address : 8 * i.val + k.val = j := by dsimp only [i, k]; omega
    rw [address, getElem!_pos a.val.bytes j (by exact ha), getElem!_pos b.val.bytes j (by exact hb)] at atByte
    exact atByte

end LeanVmSecurity.Prover.Fast.Native
