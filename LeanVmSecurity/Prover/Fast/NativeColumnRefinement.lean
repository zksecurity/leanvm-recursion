/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.NativeStackRefinement

/-! Complete packed-column writes, with exact padding and disjoint-region preservation. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast.Native
open BF64

/-- Interpret a fixed-length packed buffer as a bounded direct-builder byte buffer. -/
def asBytes (buffer : Packed.Buffer n) (fits : 8 * n < USize.size) : Bytes :=
  ⟨buffer.val.bytes, by rw [buffer.val.byteSize, buffer.property]; exact fits⟩

/-- The direct builder's buffer is determined by its bytes. -/
theorem Bytes.ext_data {a b : Bytes} (equal : a.data = b.data) : a = b := by
  cases a
  cases b
  cases equal
  rfl

/-- Bounded native stores implement the exact packed write, including all untouched bytes. -/
theorem store_asBytes (buffer : Packed.Buffer n) (fits : 8 * n < USize.size) (i : Fin n) (value : Word) :
    store (asBytes buffer fits) (i.val.toUSize * 8) value = asBytes (Packed.write buffer i value) fits :=
  Bytes.ext_data (store_packed buffer fits i value)

/-- A complete column's canonical packed-write schedule in increasing address order. -/
def columnBuffer (f : Nat → Word) : (count start : Nat) → start + count ≤ n → Packed.Buffer n → Packed.Buffer n
  | 0, _, _, buffer => buffer
  | count + 1, start, bound, buffer =>
    columnBuffer f count (start + 1) (by omega)
      (Packed.write buffer ⟨start, by omega⟩ (f count))

/-- Advancing a byte offset by one word agrees with incrementing its word index. -/
theorem offset_succ (start : Nat) : start.toUSize * 8 + 8 = (start + 1).toUSize * 8 := by
  change USize.ofNat start * USize.ofNat 8 + USize.ofNat 8 = USize.ofNat (start + 1) * USize.ofNat 8
  rw [← USize.ofNat_mul, ← USize.ofNat_add, ← USize.ofNat_mul]
  congr 1
  omega

/-- The complete native column loop is exactly its packed-write schedule. -/
theorem column_asBytes (f : Nat → Word) (count start : Nat) (bound : start + count ≤ n)
    (buffer : Packed.Buffer n) (fits : 8 * n < USize.size) :
    column f count (start.toUSize * 8) (asBytes buffer fits) =
      asBytes (columnBuffer f count start bound buffer) fits := by
  induction count generalizing start buffer with
  | zero => rfl
  | succ count ih =>
    rw [column, store_asBytes buffer fits ⟨start, by omega⟩, offset_succ, ih]
    rfl

/-- Column writes change precisely their half-open interval and preserve every other word. -/
theorem read_columnBuffer (f : Nat → Word) (count start : Nat) (bound : start + count ≤ n)
    (buffer : Packed.Buffer n) (j : Fin n) :
    Packed.read (columnBuffer f count start bound buffer) j =
      if start ≤ j.val ∧ j.val < start + count then f (count - 1 - (j.val - start))
      else Packed.read buffer j := by
  induction count generalizing start buffer with
  | zero =>
    simp only [columnBuffer, Nat.add_zero, show ¬ (start ≤ j.val ∧ j.val < start) by omega, ↓reduceIte]
  | succ count ih =>
    rw [columnBuffer, ih, Packed.read_write]
    by_cases here : start = j.val
    · have equal : (⟨start, by omega⟩ : Fin n) = j := Fin.ext here
      simp only [equal, ↓reduceIte, show ¬ (start + 1 ≤ j.val ∧ j.val < start + 1 + count) by omega,
        show start ≤ j.val ∧ j.val < start + (count + 1) by omega]
      rw [show count + 1 - 1 - (j.val - start) = count by omega]
      rfl
    · have different : (⟨start, by omega⟩ : Fin n) ≠ j := fun equal => here (congrArg Fin.val equal)
      rw [ite_eq_right different]
      by_cases inside : start + 1 ≤ j.val ∧ j.val < start + 1 + count
      · rw [ite_eq_left inside, ite_eq_left (show start ≤ j.val ∧ j.val < start + (count + 1) by omega)]
        congr 1
        omega
      · rw [ite_eq_right inside, ite_eq_right (show ¬ (start ≤ j.val ∧ j.val < start + (count + 1)) by omega)]

/-- The chronological column writer has exactly the packed schedule for its row values. -/
theorem writeColumn_asBytes (buffer : Packed.Buffer n) (fits : 8 * n < USize.size)
    (start count : Nat) (bound : start + count ≤ n) (f : Nat → Word) :
    writeColumn (asBytes buffer fits) start count f =
      asBytes (columnBuffer (fun i => f (count - 1 - i)) count start bound buffer) fits := by
  unfold writeColumn
  rw [Nat.mul_comm 8 start]
  change column (fun i => f (count - 1 - i)) count (USize.ofNat (start * 8)) _ = _
  rw [USize.ofNat_mul]
  exact column_asBytes _ count start bound buffer fits

/-- Every executed column row has its requested value; padding and disjoint pieces retain their bytes. -/
theorem read_writeColumnBuffer (buffer : Packed.Buffer n) (start count : Nat) (bound : start + count ≤ n)
    (f : Nat → Word) (j : Fin n) :
    Packed.read (columnBuffer (fun i => f (count - 1 - i)) count start bound buffer) j =
      if start ≤ j.val ∧ j.val < start + count then f (j.val - start) else Packed.read buffer j := by
  rw [read_columnBuffer]
  split
  · next inside => congr 1; omega
  · rfl

/-- A routed byte-column base and a scalar row index select the exact packed word offset. -/
theorem offset_add (start index : Nat) :
    (8 * start).toUSize + index.toUSize * 8 = (start + index).toUSize * 8 := by
  change USize.ofNat (8 * start) + USize.ofNat index * USize.ofNat 8 =
    USize.ofNat (start + index) * USize.ofNat 8
  rw [← USize.ofNat_mul, ← USize.ofNat_add, ← USize.ofNat_mul]
  congr 1
  omega

/-- Emitting one logical coordinate writes exactly its bounded physical word, retaining all other bytes. -/
theorem emit_asBytes (buffer : Packed.Buffer n) (fits : 8 * n < USize.size)
    (offsets : Array USize) (column start index : Nat) (routed : offsets[column]! = (8 * start).toUSize)
    (inside : start + index < n) (value : Word) :
    emit offsets index.toUSize (asBytes buffer fits) column value =
      asBytes (Packed.write buffer ⟨start + index, inside⟩ value) fits := by
  simp only [emit, routed, offset_add]
  exact store_asBytes buffer fits ⟨start + index, inside⟩ value

/-- A routed row coordinate changes exactly its one physical word. -/
theorem read_emit_word (buffer : Packed.Buffer n) (start index : Nat)
    (inside : start + index < n) (value : Word) (j : Fin n) :
    Packed.read (Packed.write buffer ⟨start + index, inside⟩ value) j =
      if start + index = j.val then value else Packed.read buffer j := by
  simp only [Packed.read_write, Fin.ext_iff]

end LeanVmSecurity.Prover.Fast.Native
