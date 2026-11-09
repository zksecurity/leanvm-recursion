/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.PcsBasis
/-! Machine-indexed physical endpoint loads for projected lane messages and folds. -/
@[expose] public section
namespace LeanVmSecurity.Prover.PcsNative
open LeanVmSecurity.Field LeanVmSecurity.Protocol BF64 Bus CompStark.Pcs
set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
set_option maxHeartbeats 200000

/-- Machine address of the low endpoint in an interleaved matrix. -/
@[inline] def pairLowMachine (width i : USize) : USize := i+(i/width)*width

/-- Machine pair addressing preserves its natural offset without overflow. -/
theorem pairLowMachine_toNat (width i : USize) (safe : 2*i.toNat < USize.size) :
    (pairLowMachine width i).toNat = i.toNat+(i.toNat/width.toNat)*width.toNat := by
  have bounded := Nat.div_mul_le_self i.toNat width.toNat
  simp only [pairLowMachine, USize.toNat_add, USize.toNat_mul, USize.toNat_div]
  change (i.toNat+((i.toNat/width.toNat)*width.toNat)%USize.size)%USize.size = _
  rw [Nat.mod_eq_of_lt (show (i.toNat/width.toNat)*width.toNat < USize.size by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]

/-- Complete blocked pairs fit the retained input buffer. -/
theorem pairSpan_le (size width : Nat) : 2*(size/(2*width))*width ≤ size := by
  have := Nat.div_mul_le_self size (2*width)
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this

/-- Scalar pair indices identify the same low endpoint as the blocked matrix. -/
theorem pairLowNatural (width i : Nat) : i+(i/width)*width = 2*(i/width)*width+i%width := by
  have := Nat.mod_add_div i width
  rw [Nat.mul_comm width] at this
  simp only [Nat.mul_assoc]
  omega

/-- Machine offset for one endpoint, with its array and natural-coordinate bounds. -/
@[inline] def pairIndexMachine (size width : Nat) (_native : size < USize.size)
    (_widthNative : width < USize.size) (i : Fin (size/(2*width)*width)) (upper : Bool) : USize :=
  let lo := pairLowMachine width.toUSize i.val.toUSize
  if upper then lo+width.toUSize else lo

/-- Both machine endpoints equal the certified blocked-pair indices. -/
theorem pairIndexMachine_toNat (size width : Nat) (native : size < USize.size)
    (widthNative : width < USize.size) (i : Fin (size/(2*width)*width)) (upper : Bool) :
    (pairIndexMachine size width native widthNative i upper).toNat =
      if upper then (roundHigh (size/(2*width)) width i).val
      else (roundLow (size/(2*width)) width i).val := by
  have span := pairSpan_le size width
  have span' : 2*(size/(2*width)*width) ≤ size := by
    simpa only [Nat.mul_assoc] using span
  have ib := i.isLt
  have ilt : i.val < USize.size := by omega
  have iw := USize.toNat_ofNat_of_lt' ilt
  have ww := USize.toNat_ofNat_of_lt' widthNative
  have low := pairLowMachine_toNat width.toUSize i.val.toUSize (by rw [iw]; omega)
  rw [iw, ww, pairLowNatural] at low
  have hi := (CompStark.Sumcheck.pairIndex_lt (size/(2*width)) width i).2
  have highEq : (2*(i.val/width)+1)*width+i.val%width =
      2*(i.val/width)*width+i.val%width+width := by
    simp only [Nat.add_mul, Nat.one_mul]
    omega
  cases upper
  · simpa only [pairIndexMachine, Bool.false_eq_true, ite_false, roundLow] using low
  · change (pairLowMachine width.toUSize i.val.toUSize+width.toUSize).toNat = _
    rw [USize.toNat_add, low, ww]
    change (2*(i.val/width)*width+i.val%width+width)%USize.size = _
    rw [Nat.mod_eq_of_lt (by rw [← highEq]; omega)]
    exact highEq.symm

/-- Machine endpoints remain inside the physical input buffer. -/
theorem pairIndexMachine_lt (size width : Nat) (native : size < USize.size)
    (widthNative : width < USize.size) (i : Fin (size/(2*width)*width)) (upper : Bool) :
    (pairIndexMachine size width native widthNative i upper).toNat < size := by
  rw [pairIndexMachine_toNat]
  have span := pairSpan_le size width
  have pair := CompStark.Sumcheck.pairIndex_lt (size/(2*width)) width i
  cases upper <;> simp only [Bool.false_eq_true, ite_false, ite_true, roundHigh, roundLow] <;> omega

/-- Read a blocked endpoint through an unchecked machine load. -/
@[inline] def readPairMachine (values : Array Scalar) (size width : Nat)
    (fits : size ≤ values.size) (native : size < USize.size) (widthNative : width < USize.size)
    (i : Fin (size/(2*width)*width)) (upper : Bool) : Scalar :=
  values.uget (pairIndexMachine size width native widthNative i upper)
    (by have := pairIndexMachine_lt size width native widthNative i upper; omega)

/-- Machine reads preserve the complete array getter at either blocked endpoint. -/
theorem readPairMachine_eq (values : Array Scalar) (size width : Nat)
    (fits : size ≤ values.size) (native : size < USize.size) (widthNative : width < USize.size)
    (i : Fin (size/(2*width)*width)) (upper : Bool) :
    readPairMachine values size width fits native widthNative i upper =
      values[if upper then (roundHigh (size/(2*width)) width i).val
        else (roundLow (size/(2*width)) width i).val]! := by
  have bound := pairIndexMachine_lt size width native widthNative i upper
  simp only [readPairMachine, Array.uget, pairIndexMachine_toNat]
  rw [getElem!_pos _ _ (by rw [← pairIndexMachine_toNat size width native widthNative i upper]; omega)]

/-- Fused messages read both physical endpoints through native scalar indices. -/
def roundMachine (table weight : Array Scalar) (width : Nat) : Array Scalar :=
  if native : table.size < USize.size ∧ width < USize.size ∧ table.size ≤ weight.size then
    let rows := table.size/(2*width)
    (roundPairLoop (rows*width)
      (fun i => readPairMachine table table.size width (Nat.le_refl _) native.1 native.2.1 i false)
      (fun i => readPairMachine table table.size width (Nat.le_refl _) native.1 native.2.1 i true)
      (fun i => readPairMachine weight table.size width native.2.2 native.1 native.2.1 i false)
      (fun i => readPairMachine weight table.size width native.2.2 native.1 native.2.1 i true)
      (rows*width) (Nat.le_refl _) 0 0 0 0 0 0 0 0 0 0 0 0).toArray
  else roundScalar table weight width

/-- Native endpoint loads preserve both complete scalar-message outputs. -/
@[csimp] theorem roundScalar_machine : roundScalar = roundMachine := by
  funext table weight width
  unfold roundMachine
  split
  · simp only [readPairMachine_eq]
    rfl
  · rfl

/-- Fold physical lane rows with native endpoint indices and retained input storage. -/
def foldMatrixMachine (width : Nat) (values : Array Scalar) (r : Scalar) : Array Scalar :=
  if native : values.size < USize.size ∧ width < USize.size then
    let map := CompStark.Sumcheck.prepare r
    (Vector.ofFn fun i : Fin (values.size/(2*width)*width) =>
      map.interpolate
        (readPairMachine values values.size width (Nat.le_refl _) native.1 native.2 i false)
        (readPairMachine values values.size width (Nat.le_refl _) native.1 native.2 i true)).toArray
  else foldMatrixScalar width values r

/-- Native lane restriction preserves every scalar matrix coordinate. -/
@[csimp] theorem foldMatrixScalar_machine : foldMatrixScalar = foldMatrixMachine := by
  funext width values r
  unfold foldMatrixMachine
  split
  · simp only [readPairMachine_eq]
    rfl
  · rfl

end LeanVmSecurity.Prover.PcsNative
