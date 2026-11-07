/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CompPoly.Fields.Binary.BF64.Packed
public import CompPoly.Data.ByteArray.Packed

/-! Contiguous packed buffer filling with a scalar tail-recursive loop. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast
open BF64

/-- Allocate packed zero words through the certified block-copy zero fill. -/
def zeros (n : Nat) : Packed.Buffer n :=
  ⟨⟨n, ByteArray.zeros (8 * n), ByteArray.size_zeros _⟩, rfl⟩

/-- Block-copy allocation is exactly the canonical packed zero buffer. -/
@[simp] theorem zeros_eq (n : Nat) : zeros n = ⟨Packed.zeros n, rfl⟩ := by
  simp only [zeros, Packed.zeros, ByteArray.zeros_eq]

/-- Byte offsets in a bounded packed buffer fit machine-size indexing exactly. -/
theorem byteOffset_eq (i : Fin n) (h : 8 * n < USize.size) :
    (i.val.toUSize * 8).toNat = 8 * i.val := by
  rw [USize.toNat_mul, USize.toNat_ofNat_of_lt' (by have := i.isLt; omega)]
  have h8 : (8 : USize).toNat = 8 :=
    USize.toNat_ofNat_of_lt' (lt_of_lt_of_le (by decide) USize.le_size)
  rw [h8]
  change i.val * 8 % USize.size = 8 * i.val
  rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]
  omega

/-- Load a packed word with a machine-size byte offset and erased bounds proofs. -/
@[inline] def readWord (a : Packed.Buffer n) (i : Fin n) (h : 8 * n < USize.size) : Word :=
  let off := i.val.toUSize * 8
  let ho := byteOffset_eq i h
  let lo := a.val.bytes.ugetUInt32LE off (by have := a.val.byteSize; rw [a.property] at this; rw [ho]; have := i.isLt; omega)
  let hi := a.val.bytes.ugetUInt32LE (off + 4) (by
    have h4 : (4 : USize).toNat = 4 := USize.toNat_ofNat_of_lt' (lt_of_lt_of_le (by decide) USize.le_size)
    rw [USize.toNat_add, ho, h4]
    change (8 * i.val + 4) % USize.size + 4 ≤ a.val.bytes.size
    rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]
    have := a.val.byteSize; rw [a.property] at this; have := i.isLt; omega)
  ⟨lo.toUInt64 ||| (hi.toUInt64 <<< 32)⟩

/-- Machine-size loads are precisely the canonical packed load. -/
@[simp] theorem readWord_eq (a : Packed.Buffer n) (i : Fin n) (h : 8 * n < USize.size) :
    readWord a i h = Packed.read a i := by
  have h4 : (4 : USize).toNat = 4 := USize.toNat_ofNat_of_lt' (lt_of_lt_of_le (by decide) USize.le_size)
  simp only [readWord, Packed.read, Packed.get, ByteArray.ugetUInt32LE,
    ByteArray.getUInt32LE, byteOffset_eq i h, USize.toNat_add, h4]
  change 8 * n < 2 ^ System.Platform.numBits at h
  rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]

/-- Store a packed word with machine-size offsets, retaining the buffer length. -/
@[inline] def writeWord (a : Packed.Buffer n) (i : Fin n) (value : Word) (h : 8 * n < USize.size) : Packed.Buffer n :=
  let off := i.val.toUSize * 8
  let ho := byteOffset_eq i h
  let lo := a.val.bytes.usetUInt32LE off value.val.toUInt32 (by have := a.val.byteSize; rw [a.property] at this; rw [ho]; have := i.isLt; omega)
  let bytes := lo.usetUInt32LE (off + 4) (value.val >>> 32).toUInt32 (by
    have h4 : (4 : USize).toNat = 4 := USize.toNat_ofNat_of_lt' (lt_of_lt_of_le (by decide) USize.le_size)
    rw [USize.toNat_add, ho, h4]
    change (8 * i.val + 4) % USize.size + 4 ≤ lo.size
    rw [Nat.mod_eq_of_lt (by have := i.isLt; omega), ByteArray.size_usetUInt32LE]
    have := a.val.byteSize; rw [a.property] at this; have := i.isLt; omega)
  ⟨{ a.val with
      bytes := bytes
      byteSize := by
        simp only [bytes, lo, ByteArray.size_usetUInt32LE]
        exact a.val.byteSize }, a.property⟩

/-- Machine-size stores are precisely the canonical packed store. -/
@[simp] theorem writeWord_eq (a : Packed.Buffer n) (i : Fin n) (v : Word) (h : 8 * n < USize.size) :
    writeWord a i v h = Packed.write a i v := by
  have h4 : (4 : USize).toNat = 4 := USize.toNat_ofNat_of_lt' (lt_of_lt_of_le (by decide) USize.le_size)
  apply Subtype.ext
  apply (Packed.mk.injEq _ _ _ _ _ _).mpr
  refine ⟨rfl, ?_⟩
  simp only [ByteArray.usetUInt32LE,
    byteOffset_eq i h, USize.toNat_add, h4]
  change 8 * n < 2 ^ System.Platform.numBits at h
  rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]

/-- Fill a contiguous region of a preallocated word buffer without creating intermediate arrays. -/
def fillFrom (f : Fin n → Word) : (remaining start : Nat) →
    start + remaining ≤ n → Packed.Buffer n → Packed.Buffer n
  | 0, _, _, buffer => buffer
  | remaining + 1, start, h, buffer =>
    fillFrom f remaining (start + 1) (by omega)
      (Packed.write buffer ⟨start, by omega⟩ (f ⟨start, by omega⟩))

/-- Contiguous filling changes precisely its half-open index interval. -/
theorem read_fillFrom (f : Fin n → Word) (remaining start : Nat) (h : start + remaining ≤ n)
    (buffer : Packed.Buffer n) (j : Fin n) :
    Packed.read (fillFrom f remaining start h buffer) j =
      if start ≤ j.val ∧ j.val < start + remaining then f j else Packed.read buffer j := by
  induction remaining generalizing start buffer with
  | zero => simp only [fillFrom, Nat.add_zero, show ¬ (start ≤ j.val ∧ j.val < start) by omega, ite_false]
  | succ remaining ih =>
    rw [fillFrom, ih, Packed.read_write]
    by_cases he : start = j.val
    · have hfin : (⟨start, by omega⟩ : Fin n) = j := Fin.ext he
      simp only [hfin, ite_true]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    · have hfin : (⟨start, by omega⟩ : Fin n) ≠ j := fun h => he (congrArg Fin.val h)
      rw [ite_eq_right hfin]
      have hr : (start + 1 ≤ j.val ∧ j.val < start + 1 + remaining) ↔
          (start ≤ j.val ∧ j.val < start + (remaining + 1)) := by omega
      simp only [hr]

/-- Allocate and fill a packed buffer in one sequential pass. -/
def fill (n : Nat) (f : Fin n → Word) : Packed.Buffer n :=
  fillFrom f n 0 (by omega) (zeros n)

/-- Every word of a filled packed buffer is exactly its requested coordinate. -/
@[simp] theorem read_fill (n : Nat) (f : Fin n → Word) (j : Fin n) :
    Packed.read (fill n f) j = f j := by
  rw [fill, read_fillFrom, ite_eq_left (by have := j.isLt; omega)]

end LeanVmSecurity.Prover.Fast
