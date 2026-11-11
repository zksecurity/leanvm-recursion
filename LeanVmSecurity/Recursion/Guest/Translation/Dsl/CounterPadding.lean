/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ByteBound
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SpongeWhole

/-! Byte-counted counter suffixes retain the compiler's exact domain padding and proved zero upper bits. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.CounterPadding
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A four-byte counter and domain suffix occupy exactly the remaining whole rate lanes. -/
def bytes (counter : E) (extra : Fin 17) : List UInt8 :=
  (cellBytes counter).take 4 ++ [1] ++ List.replicate (8 * extra.val + 2) 0 ++ [128]

/-- The counter's upper zero bits justify reconstructing its unmasked first physical lane. -/
theorem first_lane (counter : E) (within : ByteBound.Within32 counter) (last : Bool) :
    messageLane ((cellBytes counter).take 4 ++ [1, 0, 0, if last then 128 else 0]) 0 =
      laneWord (counter.limb 0) ^^^ 0x100000000 ^^^ (if last then 0x8000000000000000 else 0) := by
  have high (i : Nat) (lo : 32 ≤ i) (hi : i < 64) : (counter.limb 0).toBitVec.getLsbD i = false := by
    have zero := congrArg (fun w : BitVec 64 => w.getLsbD (i - 32)) within.2.2
    simpa [show 32 + (i - 32) = i by omega] using zero
  cases last <;>
    simp only [cellBytes, show List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] by decide, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide,
      List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero, List.append_assoc,
      List.cons_append, List.nil_append, messageLane, List.foldl_cons, List.foldl_nil,
      Nat.zero_add, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      Bool.false_eq_true, Bool.true_eq, Nat.reduceLT, Nat.reduceMod, Nat.reduceMul, ↓reduceIte] <;>
    rw [← UInt64.toBitVec_inj] <;>
    simp only [UInt64.toBitVec_or, UInt64.toBitVec_xor, UInt64.toBitVec_shiftLeft,
      UInt64.toBitVec_shiftRight, UInt64.toBitVec_and, UInt8.toBitVec_toUInt64,
      UInt64.toBitVec_toUInt8, laneWord] <;>
    apply BitVec.eq_of_getLsbD_eq_iff.mpr <;>
    intro i bound <;> interval_cases i <;> simp <;> exact high _ (by decide) (by decide)

/-- Counter padding identifies all first-lane bytes without reading beyond the four source bytes. -/
theorem bytes_first (counter : E) (extra : Fin 17) :
    messageLane (bytes counter extra) 0 =
      messageLane ((cellBytes counter).take 4 ++ [1, 0, 0, if extra.val = 0 then 128 else 0]) 0 := by
  apply SpongeBytes.messageLane_congr
  intro i bound
  have size : ((cellBytes counter).take 4).length = 4 := by
    rw [List.length_take, SpongeBytes.cellBytes_length]; decide
  simp only [Nat.zero_add]
  by_cases early : i < 4
  · simp only [bytes, List.append_assoc, List.getElem?_append, size, early, ↓reduceIte]
  · have lower : 4 ≤ i := by omega
    simp only [bytes, List.append_assoc]
    rw [List.getElem?_append_right (by rw [size]; exact lower), size]
    conv_rhs => rw [List.getElem?_append_right (by rw [size]; exact lower), size]
    by_cases last : extra.val = 0
    · simp only [last, Nat.mul_zero, Nat.zero_add, ↓reduceIte]
      rfl
    · simp only [last, ↓reduceIte]
      have padding : 8 * extra.val + 2 = 3 + (8 * extra.val - 1) := by omega
      rw [padding, List.replicate_add]
      interval_cases i <;> rfl

/-- After the counter and domain byte, only the terminal byte of the padding can be nonzero. -/
private theorem bytes_tail (counter : E) (extra : Fin 17) (index : Nat)
    (lower : 5 ≤ index) (upper : index < 8 * (extra.val + 1)) :
    (bytes counter extra)[index]? = some (if index = 8 * extra.val + 7 then 128 else 0) := by
  have size : ((cellBytes counter).take 4).length = 4 := by
    rw [List.length_take, SpongeBytes.cellBytes_length]; decide
  have header : ((cellBytes counter).take 4 ++ [1]).length = 5 := by
    simp only [List.length_append, size, List.length_cons, List.length_nil]
  have front : (((cellBytes counter).take 4 ++ [1]) ++ List.replicate (8 * extra.val + 2) 0).length =
      8 * extra.val + 7 := by
    rw [List.length_append, header, List.length_replicate]
    omega
  unfold bytes
  by_cases last : index = 8 * extra.val + 7
  · rw [List.getElem?_append_right (by rw [front]; omega), front, last, Nat.sub_self]
    simp only [List.getElem?_cons_zero, ↓reduceIte]
  · have inside : index < 8 * extra.val + 7 := by omega
    rw [List.getElem?_append_left (by rw [front]; exact inside),
      List.getElem?_append_right (by rw [header]; exact lower), header,
      List.getElem?_replicate_of_lt (by omega)]
    simp only [last, ↓reduceIte]

/-- Every partial-counter padding lane retains the original four bytes and both exact padding markers. -/
theorem lane (counter : E) (within : ByteBound.Within32 counter) (extra : Fin 17)
    (i : Fin (extra.val + 1)) :
    messageLane (bytes counter extra) (8 * i.val) =
      (if i.val = 0 then laneWord (counter.limb 0) ^^^ 0x100000000 else 0) ^^^
      (if i.val = extra.val then 0x8000000000000000 else 0) := by
  by_cases first : i.val = 0
  · rw [first, Nat.mul_zero, bytes_first]
    by_cases last : extra.val = 0
    · simpa only [last, ↓reduceIte] using first_lane counter within true
    · simpa only [last, Ne.symm last, Bool.false_eq_true, ↓reduceIte] using first_lane counter within false
  · have same : messageLane (bytes counter extra) (8 * i.val) =
        messageLane [0, 0, 0, 0, 0, 0, 0, if i.val = extra.val then 128 else 0] 0 := by
      apply SpongeBytes.messageLane_congr
      intro j bound
      rw [bytes_tail counter extra (8 * i.val + j) (by omega) (by have := i.isLt; omega)]
      have terminal : 8 * i.val + j = 8 * extra.val + 7 ↔ i.val = extra.val ∧ j = 7 := by
        have := i.isLt
        omega
      simp only [terminal]
      interval_cases j <;> simp only [Nat.zero_add, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Nat.reduceEqDiff, and_false, and_true, ↓reduceIte]
    rw [same]
    simp only [ite_eq_right first]
    by_cases last : i.val = extra.val
    · simp only [ite_eq_left last]
      decide +kernel
    · simp only [ite_eq_right last]
      decide +kernel

end LeanVmSecurity.Recursion.Translation.Dsl.CounterPadding
