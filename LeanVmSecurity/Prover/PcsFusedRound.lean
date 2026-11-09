/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.PcsBasis
public import CompStark.Pcs.FusedRound

/-! Certified fused adjacent restriction and next-message dispatch. -/
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.Prover.PcsNative
open LeanVmSecurity.Field BF64 Bus

/-- Restrict both tables and compute the following quadratic message. -/
def foldRound (table weight : Array Scalar) (width : Nat) (r : Scalar) :
    Array Scalar × Array Scalar × Array Scalar :=
  let folded := fold table weight width r
  (folded.1,folded.2,round folded.1 folded.2 width)

/-- Consume four adjacent input coordinates while authoring the next message. -/
def foldRoundNative (table weight : Array Scalar) (width : Nat) (r : Scalar) :
    Array Scalar × Array Scalar × Array Scalar :=
  if _shape : width = 1 ∧ table.size % 4 = 0 then
    let rows := table.size/4
    let fused := CompStark.Pcs.foldMessage r rows
      (Vector.ofFn fun i => table[i.val]!) (Vector.ofFn fun i => weight[i.val]!)
    (fused.table,fused.weight,#[fused.constant,fused.quadratic])
  else foldRound table weight width r

/-- The fused pass retains both complete restricted arrays and the complete next message. -/
theorem foldRoundNative_eq (table weight : Array Scalar) (width : Nat) (r : Scalar) :
    foldRoundNative table weight width r = foldRound table weight width r := by
  unfold foldRoundNative
  split
  · rename_i shape
    rcases shape with ⟨rfl,divisible⟩
    let rows := table.size/4
    let input : Vector WordExt3 (4*rows) := Vector.ofFn fun i => table[i.val]!
    let weights : Vector WordExt3 (4*rows) := Vector.ofFn fun i => weight[i.val]!
    let fused := CompStark.Pcs.foldMessage r rows input weights
    have half : table.size/(2*1) = 2*rows := by dsimp only [rows]; omega
    have table_eq : fused.table = (fold table weight 1 r).1 := by
      rw [show fused.table = _ from CompStark.Pcs.foldMessage_table r rows input weights]
      unfold fold
      simp only [Vector.toArray_ofFn]
      apply Array.ext
      · simp only [Array.size_ofFn,Vector.size_toArray,Nat.mul_one]
        omega
      · intro i hi hj
        simp only [Array.getElem_ofFn,CompStark.Sumcheck.fold,Vector.getElem_ofFn,
          Vector.toArray_ofFn,CompStark.Pcs.foldedCoordinate,Nat.mul_one,Nat.div_one,Nat.mod_one,Nat.add_zero,
          input]
    have weight_eq : fused.weight = (fold table weight 1 r).2 := by
      rw [show fused.weight = _ from CompStark.Pcs.foldMessage_weight r rows input weights]
      unfold fold
      simp only [Vector.toArray_ofFn]
      apply Array.ext
      · simp only [Array.size_ofFn,Vector.size_toArray,Nat.mul_one]
        omega
      · intro i hi hj
        simp only [Array.getElem_ofFn,CompStark.Sumcheck.fold,Vector.getElem_ofFn,
          Vector.toArray_ofFn,CompStark.Pcs.foldedCoordinate,Nat.mul_one,Nat.div_one,Nat.mod_one,Nat.add_zero,
          weights]
    have size : fused.table.size = 2*rows := by
      rw [show fused.table = _ from CompStark.Pcs.foldMessage_table r rows input weights]
      simp only [Vector.size_toArray]
    have message : #[fused.constant,fused.quadratic] = round fused.table fused.weight 1 := by
      unfold round
      rw [size]
      have half' : 2*rows/(2*1) = rows := by omega
      rw [half']
      exact congrArg Vector.toArray (CompStark.Pcs.foldMessage_coefficients r rows input weights)
    change (fused.table,fused.weight,#[fused.constant,fused.quadratic]) = _
    rw [message,table_eq,weight_eq]
    rfl
  · rfl

/-- Production adjacent rounds use the certified single-pass restriction and message. -/
@[csimp] theorem foldRound_code : @foldRound = @foldRoundNative := by
  funext table weight width r
  exact (foldRoundNative_eq table weight width r).symm

end LeanVmSecurity.Prover.PcsNative
