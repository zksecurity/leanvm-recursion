/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.StatementEncoding
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SpongeWhole
public import CompStark.Keccak.Refines
import all CompStark.Keccak.Refines
import Mathlib.Tactic.IntervalCases

/-! The source sponge and the published byte hash use the identical permutation, absorption and padding. -/

set_option autoImplicit false
set_option maxRecDepth 4096
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.HashBytes
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- Byte-array lookup and source-list lookup have the same zero default. -/
private theorem byte_lookup (bytes : List UInt8) (i : Nat) :
    (⟨bytes.toArray⟩ : ByteArray)[i]! = bytes[i]?.getD 0 := by
  by_cases bound : i < bytes.length
  · rw [getElem!_pos _ _ (by simpa only [ByteArray.size, List.size_toArray] using bound),
      List.getElem?_eq_getElem bound, Option.getD_some]
    exact List.getElem_toArray ..
  · rw [getElem!_neg _ _ (by simpa only [ByteArray.size, List.size_toArray] using bound),
      List.getElem?_eq_none (by omega)]
    rfl

/-- Disjoint byte positions can be joined with either XOR or OR. -/
private theorem pack_bytes (a b c d e f g h : UInt8) :
    a.toUInt64 ^^^ (b.toUInt64 <<< 8) ^^^ (c.toUInt64 <<< 16) ^^^
      (d.toUInt64 <<< 24) ^^^ (e.toUInt64 <<< 32) ^^^ (f.toUInt64 <<< 40) ^^^
      (g.toUInt64 <<< 48) ^^^ (h.toUInt64 <<< 56) =
    a.toUInt64 ||| (b.toUInt64 <<< 8) ||| (c.toUInt64 <<< 16) |||
      (d.toUInt64 <<< 24) ||| (e.toUInt64 <<< 32) ||| (f.toUInt64 <<< 40) |||
      (g.toUInt64 <<< 48) ||| (h.toUInt64 <<< 56) := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  simp only [UInt64.toBitVec_xor, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt64, BitVec.shiftLeft_eq', BitVec.getLsbD_xor,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  interval_cases i <;> simp (disch := decide) [BitVec.getLsbD_of_ge]

/-- The verified array absorber's lane reader equals the source's eight-byte lane reader. -/
theorem readLane_eq (bytes : List UInt8) (offset : Nat) :
    CompStark.Keccak.readLane ⟨bytes.toArray⟩ offset = messageLane bytes offset := by
  simp only [CompStark.Keccak.readLane, byte_lookup, messageLane,
    show List.range 8 = [0,1,2,3,4,5,6,7] by decide, List.foldl_cons, List.foldl_nil,
    Nat.reduceMul, Nat.toUInt64_eq, show UInt64.ofNat 0 = 0 from rfl, UInt64.zero_or, UInt64.shiftLeft_zero]
  exact pack_bytes ..

/-- Serializing one canonical source cell emits exactly the reader's byte string. -/
theorem cell_serialized (cell : E) (canonical : IsCanonical128 cell) :
    GuestReader.cellBytes cell = .ok ⟨(Translation.Dsl.cellBytes cell).toArray⟩ := by
  have zero : cell.limb 2 = 0 := canonical
  simp only [GuestReader.cellBytes, zero, beq_self_eq_true, ↓reduceIte]
  rfl

/-- Serializing canonical source cells retains the complete list of source bytes. -/
theorem cells_serialized (cells : List E) (canonical : ∀ cell ∈ cells, IsCanonical128 cell) :
    (cells.foldlM (fun bytes cell => do return bytes ++ (← GuestReader.cellBytes cell))
      ByteArray.empty : Except String ByteArray) = .ok ⟨(cells.flatMap Translation.Dsl.cellBytes).toArray⟩ := by
  induction cells with
  | nil => rfl
  | cons cell cells ih =>
    rw [List.foldlM_cons, cell_serialized cell (canonical _ List.mem_cons_self)]
    change cells.foldlM _ (⟨(Translation.Dsl.cellBytes cell).toArray⟩ : ByteArray) = _
    rw [cellBytes_foldlM_prefix, ih (fun c h => canonical c (List.mem_cons_of_mem _ h))]
    change Except.ok ((⟨(Translation.Dsl.cellBytes cell).toArray⟩ : ByteArray) ++
      ⟨(cells.flatMap Translation.Dsl.cellBytes).toArray⟩) = _
    apply congrArg Except.ok
    apply ByteArray.ext
    simp only [ByteArray.data_append, List.flatMap_cons, List.append_toArray]

/-- Absorbing one rate block updates the same seventeen lanes in both state representations. -/
theorem absorbBlock_eq (bytes : List UInt8) (offset : Nat) (state : KeccakState) :
    CompStark.Keccak.absorbBlock ⟨bytes.toArray⟩ offset (Array.ofFn state) =
      Array.ofFn (fun i : Fin 25 => if i.val < 17 then
        state i ^^^ messageLane bytes (offset + 8 * i.val) else state i) := by
  have args := CompStark.Keccak.Sponge.absorbBlock_args
    (fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 => #[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24])
    (⟨bytes.toArray⟩ : ByteArray) offset (Array.ofFn state) (Array.size_ofFn ..)
  dsimp only at args
  rw [CompStark.Keccak.lanes_eq _ (by simp only
    [CompStark.Keccak.Sponge.size_absorbBlock, Array.size_ofFn])] at args
  rw [← args]
  apply Array.ext
  · simp only [Array.size_ofFn]; rfl
  · intro i hi hj
    have bound : i < 25 := by simpa only [Array.size_ofFn] using hj
    interval_cases i <;> simp [readLane_eq]

/-- The source permutation has exactly the byte hash's array representation. -/
theorem permutation_eq (state : KeccakState) :
    Array.ofFn (keccakState state) = VCVio.Algorithms.Keccak.f1600 (Array.ofFn state) := by
  apply Array.ext
  · rw [Array.size_ofFn, keccakArray_size]
  · intro i hi hj
    simp only [Array.getElem_ofFn, keccakState]
    exact getElem!_pos (VCVio.Algorithms.Keccak.f1600 (Array.ofFn state)) i hj

/-- The recursive source block traversal equals the byte absorber's chronological fold. -/
theorem blocks_eq (bytes : List UInt8) (blocks start : Nat) (state : KeccakState) :
    Array.ofFn (spongeBlocks bytes blocks (start * 136) state) =
      (List.range' start blocks).foldl (fun t j =>
        VCVio.Algorithms.Keccak.f1600
          (CompStark.Keccak.absorbBlock ⟨bytes.toArray⟩ (j * 136) t)) (Array.ofFn state) := by
  induction blocks generalizing start state with
  | zero => rfl
  | succ blocks ih =>
    rw [spongeBlocks, show start * 136 + 136 = (start + 1) * 136 by omega,
      ih, List.range'_succ, List.foldl_cons, permutation_eq, absorbBlock_eq]

/-- Whole-cell padding is exactly the byte hash's domain-separated padding. -/
theorem padded_eq (cells : List E) :
    CompStark.Keccak.Sponge.padded ⟨(cells.flatMap Translation.Dsl.cellBytes).toArray⟩ =
      ⟨(SpongeWhole.bytes cells).toArray⟩ := by
  have length := SpongeBytes.cellsBytes_length cells
  have different : 136 - (16 * cells.length) % 136 ≠ 1 := by omega
  have zeros : 136 - (16 * cells.length) % 136 - 2 =
      8 * (16 - (2 * cells.length) % 17 + 1) - 2 := by omega
  apply ByteArray.ext
  simp only [CompStark.Keccak.Sponge.padded, ByteArray.data_append, ByteArray.size,
    List.size_toArray, length, CompStark.Keccak.Sponge.padding, different,
    ↓reduceIte, zeros, SpongeWhole.bytes, SpongeWhole.padding, List.append_toArray]
  rfl

/-- Starting at zero, the source's complete padded blocks equal Keccak's absorber. -/
theorem absorb_eq (cells : List E) :
    Array.ofFn (spongeBlocks (SpongeWhole.bytes cells)
      (2 * cells.length / 17 + 1) 0 (fun _ => 0)) =
    VCVio.Algorithms.Keccak.absorb
      ⟨(cells.flatMap Translation.Dsl.cellBytes).toArray⟩ 136 1 := by
  rw [← CompStark.Keccak.absorb_eq, CompStark.Keccak.Sponge.absorb_fold, padded_eq]
  have count : (ByteArray.mk (cells.flatMap Translation.Dsl.cellBytes).toArray).size / 136 + 1 =
      2 * cells.length / 17 + 1 := by
    simp only [ByteArray.size, List.size_toArray, SpongeBytes.cellsBytes_length]
    omega
  have zero : Array.ofFn (fun _ : Fin 25 => (0 : UInt64)) = Array.replicate 25 0 := by
    apply Array.ext
    · rfl
    · intro i hi hj; simp only [Array.getElem_ofFn, Array.getElem_replicate]
  rw [count, ← zero]
  exact blocks_eq _ _ 0 _

/-- Reading one of the digest's four squeezed words recovers its original state lane. -/
theorem squeeze_word (state : KeccakState) (i : Fin 4) :
    Commit.readWord (VCVio.Algorithms.Keccak.squeeze (Array.ofFn state) 32) (8 * i.val) =
      state ⟨i.val, by omega⟩ := by
  apply Commit.word_eq_of_bytes
  intro j
  rw [Commit.readWord_byte]
  have extract (k : Nat) (bound : k < 32) :
      (VCVio.Algorithms.Keccak.squeeze (Array.ofFn state) 32)[k]! =
      (((Array.ofFn state)[k / 8]! >>> ((k % 8) * 8).toUInt64) &&& 255).toUInt8 := by
    rw [getElem!_pos (VCVio.Algorithms.Keccak.squeeze (Array.ofFn state) 32) k
      (by simpa only [VCVio.Algorithms.Keccak.squeeze_size] using bound)]
    exact Array.getElem_ofFn _
  rw [extract _ (by omega), show (8 * i.val + j.val) / 8 = i.val by omega,
    show (8 * i.val + j.val) % 8 = j.val by omega,
    getElem!_pos (Array.ofFn state) i.val (by simp only [Array.size_ofFn]; omega),
    Array.getElem_ofFn, Nat.mul_comm]

/-- The source sponge's first two cells are the byte hash's complete 256-bit digest. -/
theorem sponge_digest (cells : List E) :
    [sponge cells (some (16 * cells.length)) (fun _ => 0) 0,
     sponge cells (some (16 * cells.length)) (fun _ => 0) 1] =
    Commit.digestScalars (Commit.hash ⟨(cells.flatMap Translation.Dsl.cellBytes).toArray⟩) := by
  rw [SpongeWhole.sponge_eq]
  simp only [Commit.digestScalars, Commit.hash, VCVio.Algorithms.Keccak.keccak256]
  rw [← absorb_eq]
  change [stateToCells false _ 0, stateToCells false _ 1] =
    [E.ofLimbs (wordLane (Commit.readWord (VCVio.Algorithms.Keccak.squeeze _ 32) 0))
      (wordLane (Commit.readWord (VCVio.Algorithms.Keccak.squeeze _ 32) 8)) 0,
     E.ofLimbs (wordLane (Commit.readWord (VCVio.Algorithms.Keccak.squeeze _ 32) 16))
      (wordLane (Commit.readWord (VCVio.Algorithms.Keccak.squeeze _ 32) 24)) 0]
  have word := squeeze_word (spongeBlocks (SpongeWhole.bytes cells)
    (2 * cells.length / 17 + 1) 0 (fun _ => 0))
  have w0 := word ⟨0, by decide⟩
  have w1 := word ⟨1, by decide⟩
  have w2 := word ⟨2, by decide⟩
  have w3 := word ⟨3, by decide⟩
  dsimp only at w0 w1 w2 w3
  rw [w0, w1, w2, w3]
  rfl

/-- Canonical source cells serialize successfully and hash to the source's two output cells. -/
theorem canonical_digest (cells : List E)
    (canonical : ∀ cell ∈ cells, IsCanonical128 cell) :
    ∃ bytes : ByteArray,
      (cells.foldlM (fun bytes cell => do return bytes ++ (← GuestReader.cellBytes cell))
        ByteArray.empty : Except String ByteArray) = .ok bytes ∧
      [sponge cells (some (16 * cells.length)) (fun _ => 0) 0,
       sponge cells (some (16 * cells.length)) (fun _ => 0) 1] =
        Commit.digestScalars (Commit.hash bytes) :=
  ⟨⟨(cells.flatMap Translation.Dsl.cellBytes).toArray⟩,
    cells_serialized cells canonical, sponge_digest cells⟩

end LeanVmSecurity.Recursion.GuestReader.HashBytes
