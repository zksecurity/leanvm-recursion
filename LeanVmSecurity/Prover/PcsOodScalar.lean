/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.Scalar
public import LeanVmSecurity.Prover.Keccak.TensorBlocks

/-! Scalar-coordinate accumulation for the out-of-domain opening claim. -/

@[expose] public section
namespace LeanVmSecurity.Prover.PcsNative
open BF64 Bus
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
/-- Accumulate an OOD evaluation in three scalar coordinates. -/
def oodDotWords (a b : Array Scalar) : Nat → UInt64 → UInt64 → UInt64 → Scalar
  | 0, a0, a1, a2 => ⟨⟨a0⟩,⟨a1⟩,⟨a2⟩⟩
  | n+1, a0, a1, a2 =>
    let value := WordExt3.mulDeferred (a[n]!) (b[n]!)
    oodDotWords a b n (a0 ^^^ value.c0.val) (a1 ^^^ value.c1.val) (a2 ^^^ value.c2.val)
termination_by structural n _ _ _ => n
/-- Scalar OOD accumulation is the complete finite inner product. -/
theorem oodDotWords_sum (a b : Array Scalar) (n : Nat) (a0 a1 a2 : UInt64) :
    oodDotWords a b n a0 a1 a2 =
      (⟨⟨a0⟩,⟨a1⟩,⟨a2⟩⟩ : Scalar)+∑ i ∈ Finset.range n, a[i]!*b[i]! := by
  induction n generalizing a0 a1 a2 with
  | zero => rw [oodDotWords.eq_1]; simp only [Finset.range_zero, Finset.sum_empty, add_zero]
  | succ n ih =>
    rw [oodDotWords, ih, Finset.sum_range_succ]
    simp only [← WordExt3.mul_eq_mulDeferred] at *
    change ((⟨⟨a0⟩,⟨a1⟩,⟨a2⟩⟩ : Scalar)+a[n]!*b[n]!)+_ = _
    ac_rfl
/-- The scalar accumulator preserves the total array dot product. -/
theorem oodDotWords_eq (a b : Array Scalar) : oodDotWords a b a.size 0 0 0 = Keccak.dot a b := by
  rw [oodDotWords_sum]
  change (0 : Scalar)+_ = _
  rw [zero_add]
  simp only [Keccak.dot,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl,pure_bind,Id.run_pure,Std.Legacy.Range.size,
    Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,← List.range_eq_range']
  have hh := Keccak.foldl_value_sum id (fun state i => state+a[i]!*b[i]!)
    (fun i => a[i]!*b[i]!) (fun _ _ => rfl) (List.range a.size) 0
  simpa only [id_eq,Keccak.list_range_sum,zero_add] using hh.symm
/-- Reference OOD evaluation in the native opening protocol. -/
@[inline] def oodDot (a b : Array Scalar) : Scalar := Keccak.dot a b

/-- Scalar coordinates preserve every term of the OOD evaluation. -/
@[inline] def oodDotScalar (a b : Array Scalar) : Scalar := oodDotWords a b a.size 0 0 0

/-- Scalar coordinates preserve the complete OOD dot product. -/
@[csimp] theorem ood_dot_code : oodDot = oodDotScalar := by
  funext a b
  exact (oodDotWords_eq a b).symm

end LeanVmSecurity.Prover.PcsNative
