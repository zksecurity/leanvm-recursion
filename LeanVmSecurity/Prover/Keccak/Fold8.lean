/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Keccak.Packed
public import LeanVmSecurity.Prover.Bus.Packed8

/-! Transposed eight-position scratch for retained Keccak row restrictions. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Keccak
open BF64 Bus

/-- Descending scalar stores are the ordered finite fold of all retained coordinates. -/
theorem foldPackedLoop_as_fin (table : PackedE) (width : Nat) (map : CompStark.Sumcheck.Prepared)
    (n : Nat) (out : PackedE) :
    foldPackedLoop table width map n out =
      Fin.foldl n (fun out i => out.set (n-1-i.val) (foldPackedCell table width map (n-1-i.val))) out := by
  induction n generalizing out with
  | zero => rfl
  | succ n ih =>
    rw [foldPackedLoop,ih,Fin.foldl_succ]
    simp only [Fin.val_zero,Nat.add_sub_cancel,Nat.sub_zero,Fin.val_succ]
    congr 1
    funext out i
    have same : n-(i.val+1) = n-1-i.val := by omega
    rw [same]

/-- Restrict eight positions into coefficient planes before publishing their ordered stores. -/
def foldPackedEight (table : PackedE) (width : Nat) (r : WordExt3) : PackedE :=
  let count := table.size/(2*width)*width
  let map := CompStark.Sumcheck.prepare r
  foldEightLoaded count
    (fun block => (block,Scalar8.ofFn fun lane =>
      foldPackedCell table width map (count-1-(block*8+lane.val))))
    (fun packed lane out =>
      out.set (count-1-(packed.1*8+lane.val)) (packed.2.get lane)) (PackedE.zeros count)

/-- Eight-position scratch preserves the exact complete packed restriction buffer. -/
theorem foldPackedEight_eq (table : PackedE) (width : Nat) (r : WordExt3) :
    foldPackedEight table width r = foldPacked table width r := by
  unfold foldPackedEight foldPacked
  rw [foldPackedLoop_as_fin]
  apply foldEightLoaded_eq
  intro block lane bound out
  rw [Scalar8.get_ofFn]

/-- Native row restrictions publish complete transposed eight-position scratch blocks. -/
@[csimp] theorem foldPacked_code : @foldPacked = @foldPackedEight := by
  funext table width r
  exact (foldPackedEight_eq table width r).symm

end LeanVmSecurity.Prover.Keccak
