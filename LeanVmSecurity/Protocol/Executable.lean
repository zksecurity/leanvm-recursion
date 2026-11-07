/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Protocol.Model
public import LeanVmSecurity.Keccak.Gkr.Executable

/-! Shared equality tensors for executable bus fingerprints. -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace LeanVmSecurity.Protocol
open LeanVmSecurity.Field
/-- Cube weights specialize to the protocol's Boolean equality factors. -/
theorem eqWeight_bit {n : Nat} (point : Fin n → E) (index : Nat) :
    Keccak.Gkr.eqWeight point index = ∏ k : Fin n, eqFactor (point k) (bit index k.val) := by
  apply Finset.prod_congr rfl
  intro k _
  unfold eqFactor bit
  split <;> simp only [mul_one, mul_zero, sub_self, sub_zero, zero_add, add_zero]

/-- Evaluate public tables with a shared tensor and omit their zero entries. -/
def mleSparse (n : Nat) (values : Nat → E) (point : List E) : E :=
  let weights := Keccak.Gkr.cubeWeights (fun i : Fin n => point.getD i.val 0)
  ∑ i : Fin (2 ^ n), if values i.val = 0 then 0
    else mulExtensionNative (values i.val) weights[i]

/-- Sparse public-table evaluation agrees with the exact protocol sum. -/
theorem mleSparse_eq (n : Nat) (values : Nat → E) (point : List E) :
    mleSparse n values point = mle n values point := by
  unfold mleSparse mle
  apply Finset.sum_congr rfl
  intro i _
  rw [Keccak.Gkr.cubeWeights_get, eqWeight_bit]
  split_ifs with zero
  · rw [zero, zero_mul]
  · exact mulExtensionNative_eq _ _

/-- Compiled public-table evaluation uses the certified sparse tensor sum. -/
@[csimp] theorem mleFast_code : mleFast = mleSparse := by
  funext n values point
  rw [← mle_code, mleSparse_eq]

/-- Evaluate the bus tuple against one shared equality tensor, omitting zero coordinates. -/
def fingerprintFast (alpha : Fin 4 → E) (tuple : Fin 16 → E) : E :=
  let weights := Keccak.Gkr.cubeWeights alpha
  ∑ i : Fin 16, if tuple i = 0 then 0 else mulExtensionNative (tuple i) weights[i]
/-- Tensor evaluation agrees with the bus fingerprint at every challenge and tuple. -/
theorem fingerprintFast_eq (alpha : Fin 4 → E) (tuple : Fin 16 → E) :
    fingerprintFast alpha tuple = fingerprintE alpha tuple := by
  unfold fingerprintFast fingerprintE
  apply Finset.sum_congr rfl
  intro i _
  have tensor : (Keccak.Gkr.cubeWeights alpha)[i.val] = Keccak.Gkr.eqWeight alpha i.val :=
    Keccak.Gkr.cubeWeights_get alpha ⟨i.val, i.isLt⟩
  simp only [Fin.getElem_fin]
  rw [tensor]
  have weight : Keccak.Gkr.eqWeight alpha i.val = ∏ k : Fin 4, eqFactor (alpha k) (bit i.val k.val) := by
    apply Finset.prod_congr rfl
    intro k _
    unfold eqFactor bit
    split <;> simp only [mul_one, mul_zero, sub_self, sub_zero, zero_add, add_zero]
  rw [weight]
  split_ifs with zero
  · rw [zero, zero_mul]
  · exact mulExtensionNative_eq _ _
/-- Compiled bus fingerprints use the certified shared tensor evaluator. -/
@[csimp] theorem fingerprint_code : fingerprintE = fingerprintFast := by
  funext alpha tuple
  exact (fingerprintFast_eq alpha tuple).symm

end LeanVmSecurity.Protocol
