/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CompPoly.Fields.Binary.BF64.WordField
public import CompPoly.Fields.Binary.BF64.FixedMapProofs
public import CompPoly.Fields.Binary.BF64.WordExt3Dot
import Init.Data.ByteArray.Lemmas

/-! Contiguous extension tables and shared-scalar multiplication for GKR folds. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Keccak
open BF64

/-- Zero bytes allocated by doubling raw byte arrays, without a boxed intermediate array. -/
def zeroBytes (n : Nat) : ByteArray :=
  if _h : n = 0 then ByteArray.empty else
    let half := zeroBytes (n/2)
    let even := half ++ half
    if n%2 = 0 then even else even.push 0
termination_by n

/-- Raw zero allocation has exactly its requested byte length. -/
theorem zeroBytes_size (n : Nat) : (zeroBytes n).size = n := by
  rw [zeroBytes]
  split
  · rename_i h
    rw [ByteArray.size_empty, h]
  · rename_i h
    have ih := zeroBytes_size (n/2)
    split
    · simp only [ByteArray.size_append, ih]
      omega
    · simp only [ByteArray.size_push, ByteArray.size_append, ih]
      omega
termination_by n

/-- A fixed-length word buffer whose runtime representation is its byte array. -/
abbrev FixedWords (n : Nat) := {a : ByteArray // a.size = 8*n ∧ n < 2^29}

/-- Allocate a contiguous fixed-length word buffer bounded on both Lean target widths. -/
def zeroWords (n : Nat) (small : n < 2^29 := by omega) : FixedWords n :=
  ⟨zeroBytes (8*n), zeroBytes_size _, small⟩

/-- Machine byte offsets do not wrap for a word in a fixed buffer. -/
theorem wordOffsets (a : FixedWords n) (i : USize) (hi : i < n.toUSize) :
    (8*i).toNat = 8*i.toNat ∧ (8*i+4).toNat = 8*i.toNat+4 := by
  have hn : n < USize.size := lt_of_lt_of_le (lt_trans a.property.2 (by decide)) USize.le_size
  have hi : i.toNat < n := by
    simpa only [USize.lt_iff_toNat_lt, Nat.toUSize, USize.toNat_ofNat_of_lt' hn] using hi
  have h8 : (8 : USize).toNat = 8 := USize.toNat_ofNat_of_lt (n := 8) (lt_of_lt_of_le (by decide) USize.le_size)
  have h4 : (4 : USize).toNat = 4 := USize.toNat_ofNat_of_lt (n := 4) (lt_of_lt_of_le (by decide) USize.le_size)
  have hb : 8*i.toNat+4 < USize.size := by
    have := a.property.2
    have := USize.le_size
    omega
  have ho : (8*i).toNat = 8*i.toNat := by
    rw [USize.toNat_mul, h8]
    change (8*i.toNat) % USize.size = 8*i.toNat
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨ho, ?_⟩
  rw [USize.toNat_add, ho, h4]
  change (8*i.toNat+4) % USize.size = 8*i.toNat+4
  exact Nat.mod_eq_of_lt hb

/-- Load a scalar word whose machine coordinate is in bounds. -/
@[inline] def getUWord (a : FixedWords n) (i : USize) (h : i < n.toUSize) : UInt64 :=
    let bound := wordOffsets a i h
    (a.val.ugetUInt32LE (8*i) (by
      rw [bound.1, a.property.1]
      have hn : n < USize.size := lt_of_lt_of_le (lt_trans a.property.2 (by decide)) USize.le_size
      have : i.toNat < n := by simpa only [USize.lt_iff_toNat_lt, Nat.toUSize, USize.toNat_ofNat_of_lt' hn] using h
      omega)).toUInt64 |||
      ((a.val.ugetUInt32LE (8*i+4) (by
        rw [bound.2, a.property.1]
        have hn : n < USize.size := lt_of_lt_of_le (lt_trans a.property.2 (by decide)) USize.le_size
        have : i.toNat < n := by simpa only [USize.lt_iff_toNat_lt, Nat.toUSize, USize.toNat_ofNat_of_lt' hn] using h
        omega)).toUInt64 <<< 32)

/-- Load a scalar word using machine offsets and one machine bounds check. -/
@[inline] def readUWord (a : FixedWords n) (i : USize) : UInt64 :=
  if h : i < n.toUSize then getUWord a i h else 0

/-- Update a scalar word while retaining only the uniquely owned byte array at runtime. -/
@[inline] def writeUWord (a : FixedWords n) (i : USize) (v : UInt64) : FixedWords n :=
  if h : i < n.toUSize then
    have hn : n < USize.size := lt_of_lt_of_le (lt_trans a.property.2 (by decide)) USize.le_size
    have hi : i.toNat < n := by simpa only [USize.lt_iff_toNat_lt, Nat.toUSize, USize.toNat_ofNat_of_lt' hn] using h
    let bound := wordOffsets a i h
    let lower := a.val.usetUInt32LE (8*i) v.toUInt32 (by rw [bound.1, a.property.1]; omega)
    let bytes := lower.usetUInt32LE (8*i+4) (v >>> 32).toUInt32 (by
      simp only [lower, ByteArray.usetUInt32LE, ByteArray.size_setUInt32LE!]
      rw [bound.2, a.property.1]
      omega)
    ⟨bytes, by simp only [bytes, lower, ByteArray.usetUInt32LE, ByteArray.size_setUInt32LE!, a.property.1], a.property.2⟩
  else a

/-- Load a scalar at a protocol-level natural coordinate. -/
@[inline] def readWord (a : FixedWords n) (i : Nat) : UInt64 := readUWord a i.toUSize

/-- Update a scalar at a protocol-level natural coordinate. -/
@[inline] def writeWord (a : FixedWords n) (i : Nat) (v : UInt64) : FixedWords n := writeUWord a i.toUSize v

/-- Contiguous extension coefficients with an exact element count. -/
structure PackedE where
  /-- Number of extension elements. -/
  size : Nat
  /-- Constant, linear and quadratic words of each element. -/
  data : WordExt3.Buffer size

namespace PackedE

/-- Allocate a zero-filled extension table. -/
def zeros (n : Nat) : PackedE :=
  ⟨n, ⟨⟨3*n, zeroBytes (24*n), by rw [zeroBytes_size]; omega⟩, rfl⟩⟩

/-- The empty table is the default value used by checked-index panics. -/
instance : Inhabited PackedE := ⟨zeros 0⟩

/-- Load an extension element at a checked numeric coordinate. -/
@[inline] def get (a : PackedE) (i : Nat) : WordExt3 :=
  if h : i < a.size then WordExt3.read a.data ⟨i,h⟩ else panic! "extension table index"

/-- Store an extension element without boxing its three coefficient words. -/
@[inline] def set (a : PackedE) (i : Nat) (v : WordExt3) : PackedE :=
  if h : i < a.size then
    ⟨a.size, Packed.write (Packed.write (Packed.write a.data
      ⟨3*i, by omega⟩ v.c0) ⟨3*i+1, by omega⟩ v.c1) ⟨3*i+2, by omega⟩ v.c2⟩
  else panic! "extension table index"

/-- Materialize one immutable array at the packed-table boundary. -/
def ofArray (a : Array WordExt3) : PackedE :=
  ⟨a.size, WordExt3.ofFn a.size fun i => a[i.val]⟩

/-- Recover retained scalar values at a protocol boundary. -/
def toArray (a : PackedE) : Array WordExt3 := Array.ofFn fun i : Fin a.size => a.get i.val

end PackedE

/-- Prepare the certified byte-map format using the masked word product. -/
def prepareByteMap (a : Word) : Word.ByteMap :=
  ⟨Packed.ofFn 2048 fun i => Word.mulMasked a
    ⟨UInt64.ofNat (i.val%256) <<< UInt64.ofNat (8*(i.val/256))⟩⟩

/-- Masked preparation builds exactly the certified scalar map. -/
theorem prepareByteMap_eq (a : Word) : prepareByteMap a = Word.ByteMap.ofScalar a := by
  unfold prepareByteMap Word.ByteMap.ofScalar
  congr 2
  funext i
  apply Word.toField_injective
  rw [Word.toField_mulMasked, Word.toField_mul]

/-- A prepared lookup computes the masked word multiplication. -/
theorem prepareByteMap_mul (a b : Word) :
    (prepareByteMap a).mul b = Word.mulMasked a b := by
  apply Word.toField_injective
  rw [prepareByteMap_eq, Word.ByteMap.toField_mul, Word.toField_mulMasked]

/-- Six prepared base-field maps for a shared cubic-extension multiplier. -/
structure ExtensionMap where
  /-- Constant-coefficient multiplier. -/
  c0 : Word.ByteMap
  /-- Linear-coefficient multiplier. -/
  c1 : Word.ByteMap
  /-- Quadratic-coefficient multiplier. -/
  c2 : Word.ByteMap
  /-- Sum of constant and linear coefficients. -/
  c01 : Word.ByteMap
  /-- Sum of constant and quadratic coefficients. -/
  c02 : Word.ByteMap
  /-- Sum of linear and quadratic coefficients. -/
  c12 : Word.ByteMap

namespace ExtensionMap

/-- Prepare one multiplier outside its table traversal. -/
def prepare (a : WordExt3) : ExtensionMap :=
  ⟨prepareByteMap a.c0, prepareByteMap a.c1, prepareByteMap a.c2,
    prepareByteMap (Word.add a.c0 a.c1), prepareByteMap (Word.add a.c0 a.c2),
    prepareByteMap (Word.add a.c1 a.c2)⟩

/-- Apply the six-product extension formula using only prepared byte lookups. -/
@[inline] def mul (m : ExtensionMap) (b : WordExt3) : WordExt3 :=
  let p0 := m.c0.mul b.c0
  let p1 := m.c1.mul b.c1
  let p2 := m.c2.mul b.c2
  let p01 := Word.add (Word.add (m.c01.mul (Word.add b.c0 b.c1)) p0) p1
  let p02 := Word.add (Word.add (m.c02.mul (Word.add b.c0 b.c2)) p0) p2
  let p12 := Word.add (Word.add (m.c12.mul (Word.add b.c1 b.c2)) p1) p2
  ⟨Word.add p0 p12, Word.add (Word.add p01 p12) p2,
    Word.add (Word.add p02 p1) p2⟩

/-- The six prepared maps implement the certified extension product exactly. -/
theorem mul_prepare (a b : WordExt3) : (prepare a).mul b = WordExt3.mul a b := by
  simp only [prepare, mul, prepareByteMap_mul, WordExt3.mul]

end ExtensionMap

/-- One row-major coordinate interpolated with a prepared extension multiplier. -/
@[inline] def foldPackedCell (table : PackedE) (width : Nat) (map : ExtensionMap) (i : Nat) : WordExt3 :=
  let offset := 2*(i/width)*width+i%width
  let a := table.get offset
  WordExt3.add a (map.mul (WordExt3.add a (table.get (offset+width))))

/-- Fill the result in descending coordinate order with scalar loop state. -/
def foldPackedLoop (table : PackedE) (width : Nat) (map : ExtensionMap) : Nat → PackedE → PackedE
  | 0, out => out
  | n+1, out => foldPackedLoop table width map n (out.set n (foldPackedCell table width map n))

/-- Fold a row-major table by one challenge, preparing its multiplier once. -/
def foldPacked (table : PackedE) (width : Nat) (r : WordExt3) : PackedE :=
  let count := table.size/(2*width)*width
  foldPackedLoop table width (ExtensionMap.prepare r) count (PackedE.zeros count)

end LeanVmSecurity.Prover.Keccak
