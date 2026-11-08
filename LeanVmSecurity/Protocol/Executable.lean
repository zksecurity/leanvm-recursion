/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Protocol.WordExpression
public import LeanVmSecurity.Keccak.Gkr.Tensor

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

/-- An increasing tail fold computes the finite additive sum without a linear call stack. -/
theorem fold_sum {R : Type*} [AddCommMonoid R] (n : Nat) (f : Fin n → R) :
    n.fold (fun i hi total => total + f ⟨i, hi⟩) 0 = ∑ i, f i := by
  induction n with
  | zero => simp only [Nat.fold_zero, Fin.sum_univ_zero]
  | succ n ih =>
      rw [Nat.fold_succ, Fin.sum_univ_castSucc, ← ih (fun i => f i.castSucc)]
      rfl

/-- Public-table interpolation retains three-word weights and a stack-safe accumulator. -/
def mleWord (n : Nat) (values : Nat → E) (point : List E) : E :=
  let coordinates := Vector.ofFn fun i : Fin n => BF64.WordExt3.ofField (point.getD i.val 0)
  let weights := Keccak.Gkr.cubeWeights (fun i : Fin n => coordinates[i])
  BF64.WordExt3.toField ((2^n).fold (fun i hi total =>
    let value := values i
    total + if value = 0 then 0 else BF64.WordExt3.ofField value * weights[(⟨i, hi⟩ : Fin (2^n))]) 0)
/-- Word accumulation preserves the exact public-table multilinear extension. -/
theorem mleWord_eq (n : Nat) (values : Nat → E) (point : List E) :
    mleWord n values point = mle n values point := by
  let coordinates := Vector.ofFn fun i : Fin n => BF64.WordExt3.ofField (point.getD i.val 0)
  let weights := Keccak.Gkr.cubeWeights (fun i : Fin n => coordinates[i])
  change BF64.WordExt3.toField ((2^n).fold (fun i hi total => total +
    (if values i = 0 then 0 else BF64.WordExt3.ofField (values i) * weights[(⟨i, hi⟩ : Fin (2^n))])) 0) = _
  rw [fold_sum (2^n) (fun i =>
    if values i.val = 0 then 0 else BF64.WordExt3.ofField (values i.val) * weights[i])]
  unfold mle
  change BF64.WordExt3.ringEquiv (∑ i : Fin (2^n), _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [weights, coordinates]
  split_ifs with zero
  · simp only [map_zero, zero, zero_mul]
  · rw [map_mul]
    simp only [show ∀ w, BF64.WordExt3.ringEquiv w = BF64.WordExt3.toField w from fun _ => rfl,
      BF64.WordExt3.toField_ofField, Keccak.Gkr.cubeWeights_get]
    have weights : BF64.WordExt3.toField
        (Keccak.Gkr.eqWeight (fun k : Fin n => BF64.WordExt3.ofField (point.getD k.val 0)) i.val) =
        Keccak.Gkr.eqWeight (fun k : Fin n => point.getD k.val 0) i.val := by
      change BF64.WordExt3.ringEquiv _ = _
      simp only [Keccak.Gkr.eqWeight, map_prod, apply_ite, map_sub, map_one,
        show ∀ a, BF64.WordExt3.ringEquiv (BF64.WordExt3.ofField a) = a from BF64.WordExt3.toField_ofField]
    simp only [Fin.getElem_fin, Vector.getElem_ofFn]
    rw [weights, eqWeight_bit]
/-- Compiled public-table evaluation uses certified word-only accumulation. -/
@[csimp] theorem mleFast_code : mleFast = mleWord := by
  funext n values point
  rw [← mle_code, mleWord_eq]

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

/-- Keep the fingerprint tensor and its running sum in the word extension. -/
def fingerprintWord (alpha : Fin 4 → E) (tuple : Fin 16 → E) : E :=
  let coordinates := Vector.ofFn fun i => BF64.WordExt3.ofField (alpha i)
  let weights := Keccak.Gkr.cubeWeights (fun i : Fin 4 => coordinates[i])
  BF64.WordExt3.toField (∑ i : Fin 16,
    let value := tuple i
    if value = 0 then 0 else BF64.WordExt3.ofField value * weights[i])

/-- Word fingerprints preserve all sixteen mathematical tuple coordinates. -/
theorem fingerprintWord_eq (alpha : Fin 4 → E) (tuple : Fin 16 → E) :
    fingerprintWord alpha tuple = fingerprintE alpha tuple := by
  unfold fingerprintWord fingerprintE
  change BF64.WordExt3.ringEquiv (∑ i : Fin 16, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  split_ifs with zero
  · simp only [map_zero, zero, zero_mul]
  · rw [map_mul]
    simp only [show ∀ w, BF64.WordExt3.ringEquiv w = BF64.WordExt3.toField w from fun _ => rfl,
      BF64.WordExt3.toField_ofField, Fin.getElem_fin, Vector.getElem_ofFn]
    change tuple i * BF64.WordExt3.toField
      ((Keccak.Gkr.cubeWeights (fun k : Fin 4 => BF64.WordExt3.ofField (alpha k)))[i]) = _
    have tensor := Keccak.Gkr.cubeWeights_get
      (fun k : Fin 4 => BF64.WordExt3.ofField (alpha k)) i
    erw [tensor]
    have weight : BF64.WordExt3.toField
        (Keccak.Gkr.eqWeight (fun k : Fin 4 => BF64.WordExt3.ofField (alpha k)) i.val) =
        Keccak.Gkr.eqWeight alpha i.val := by
      change BF64.WordExt3.ringEquiv _ = _
      simp only [Keccak.Gkr.eqWeight, map_prod, apply_ite, map_sub, map_one,
        show ∀ a, BF64.WordExt3.ringEquiv (BF64.WordExt3.ofField a) = a from
          BF64.WordExt3.toField_ofField]
    rw [weight, eqWeight_bit]

/-- Native fingerprints convert only the input tuple and final scalar. -/
@[csimp] theorem fingerprint_word : fingerprintFast = fingerprintWord := by
  funext alpha tuple
  rw [fingerprintFast_eq, fingerprintWord_eq]

end LeanVmSecurity.Protocol
