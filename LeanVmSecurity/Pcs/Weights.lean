/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Pcs.Basis
public import CompPoly.Fields.Binary.BF64.WordField
public import LeanVmSecurity.Keccak.Gkr.Executable

/-! Shared sparse tensor weights for physical opening claims. -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace LeanVmSecurity.Pcs
open LeanVmSecurity.Field

/-- Multiply an extension weight by a base-field word with three word products. -/
def mulBaseLimbs (a : E) (b : K) : E :=
  BF64.WordExt3.toField (BF64.WordExt3.mulScalar (BF64.WordExt3.ofField a) (BF64.Word.ofField b))

/-- The mixed three-product kernel preserves scalar extension. -/
theorem mulBaseLimbs_eq (a : E) (b : K) : mulBaseLimbs a b = a * ofK b := by
  rw [mulBaseLimbs, BF64.WordExt3.toField_mulScalar, BF64.WordExt3.toField_ofField,
    BF64.Word.toField_ofField, Algebra.smul_def, mul_comm]
  rfl

/-- Use the mixed kernel for base-field right operands and six products otherwise. -/
def mulLimbs (a b : E) : E :=
  if b.limb 1 = 0 ∧ b.limb 2 = 0 then mulBaseLimbs a (b.limb 0)
  else mulExtensionNative a b

/-- Mixed and full word products both agree with extension-field multiplication. -/
theorem mulLimbs_eq (a b : E) : mulLimbs a b = a * b := by
  unfold mulLimbs
  split_ifs with base
  · have hb := (ofLimbs_limb b).symm
    rw [base.1, base.2] at hb
    rw [mulBaseLimbs_eq]
    rw [show ofK (b.limb 0) = b from (ofK_eq_ofLimbs _).trans hb.symm]
  · exact mulExtensionNative_eq a b

/-- Multiply scalar weights while retaining shared zero and unit values. -/
def sparseMul (a b : E) : E :=
  if a = 0 then 0 else if b = 0 then 0 else if a = 1 then b else if b = 1 then a else mulLimbs a b

/-- The sparse branches preserve field multiplication. -/
theorem sparseMul_eq (a b : E) : sparseMul a b = a * b := by
  unfold sparseMul
  rw [mulLimbs_eq]
  split_ifs <;> simp_all only [zero_mul, mul_zero, one_mul, mul_one]

/-- Expand one tensor coordinate, sharing the inactive half for Boolean selectors. -/
def sparseCubeLayer {size : Nat} (previous : Vector E size) (right : E) : Vector E (size + size) :=
  if right = 0 then previous ++ Vector.replicate size (0 : E)
  else if right = 1 then Vector.replicate size (0 : E) ++ previous
  else previous.map (fun a => sparseMul a (1 - right)) ++ previous.map (fun a => sparseMul a right)

/-- Tensor expansion agrees entrywise with multiplication by the two coordinate weights. -/
theorem sparseCubeLayer_get {size : Nat} (previous : Vector E size) (right : E)
    (i : Nat) (hi : i < size + size) :
    (sparseCubeLayer previous right)[i] =
      if h : i < size then previous[i] * (1 - right)
      else previous[i - size]'(by omega) * right := by
  simp only [sparseCubeLayer]
  split_ifs <;>
    simp_all only [Vector.getElem_append, Vector.getElem_replicate, Vector.getElem_map,
      sparseMul_eq, sub_zero, mul_one, mul_zero, sub_self]

/-- Expand a tensor with zero and unit selectors without multiplying those entries. -/
def sparseCubeWeights : {n : Nat} → (Fin n → E) → Vector E (2 ^ n)
  | 0, _ => #v[1]
  | n + 1, point =>
    let previous := sparseCubeWeights (fun i : Fin n => point i.castSucc)
    (sparseCubeLayer previous (point (Fin.last n))).cast (by simp only [pow_succ]; omega)

/-- Sparse tensor expansion agrees with the generic equality-weight tensor. -/
theorem sparseCubeWeights_eq {n : Nat} (point : Fin n → E) :
    sparseCubeWeights point = Keccak.Gkr.cubeWeights point := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Vector.ext
    intro i hi
    simp only [sparseCubeWeights, Vector.getElem_cast, sparseCubeLayer_get,
      Keccak.Gkr.cubeWeights, Vector.getElem_ofFn, ih]

/-- Materialize a tensor once before repeated Boolean-coordinate lookups. -/
@[macro_inline] def cachedEqWeight {n : Nat} (point : Fin n → E) : Whir.Table E n :=
  let image := sparseCubeWeights point
  fun u => image[(cubeEquiv n).symm u]

/-- Shared tensor lookup is exactly the WHIR equality weight. -/
theorem cachedEqWeight_eq {n : Nat} (point : Fin n → E) :
    cachedEqWeight point = Whir.eqWeight point := by
  funext u
  simp only [cachedEqWeight, sparseCubeWeights_eq, Keccak.Gkr.cubeWeights_get,
    Keccak.Gkr.eqWeight, Whir.eqWeight]
  apply Finset.prod_congr rfl
  intro i _
  have bits := congrFun ((cubeEquiv n).apply_symm_apply u) i
  change (((cubeEquiv n).symm u).val.testBit i.val) = u i at bits
  rw [bits]

/-- Add sparse contributions while retaining shared zero values. -/
def sparseAdd (a b : E) : E := if a = 0 then b else if b = 0 then a else a + b

/-- Skipping zero contributions preserves field addition. -/
theorem sparseAdd_eq (a b : E) : sparseAdd a b = a + b := by
  unfold sparseAdd
  split_ifs <;> simp_all only [zero_add, add_zero]

/-- Sum contributions without allocating new field values for zero summands. -/
def sparseSum (values : List E) : E := values.foldr sparseAdd 0

/-- Sparse summation has exactly the ordinary list sum. -/
theorem sparseSum_eq (values : List E) : sparseSum values = values.sum := by
  induction values with
  | nil => rfl
  | cons value values ih =>
    simp only [sparseSum, List.foldr_cons, sparseAdd_eq, List.sum_cons] at *
    rw [ih]

/-- Accumulate tensor images while retaining only the current term and the running image. -/
def tensorCombinationImage {n : Nat} (terms : List (E × (Fin n → E))) : Vector E (2 ^ n) :=
  terms.foldr (fun term accumulated =>
    let weights := sparseCubeWeights term.2
    Vector.ofFn fun i => sparseAdd (sparseMul term.1 weights[i]) accumulated[i])
    (Vector.replicate (2 ^ n) 0)

/-- The accumulated image equals the specified pointwise linear combination. -/
theorem tensorCombinationImage_get {n : Nat} (terms : List (E × (Fin n → E)))
    (i : Fin (2 ^ n)) :
    (tensorCombinationImage terms)[i] =
      (terms.map fun term => term.1 * Whir.eqWeight term.2 (mask n i)).sum := by
  have lookup (point : Fin n → E) : (sparseCubeWeights point)[i] = Whir.eqWeight point (mask n i) := by
    simpa only [cachedEqWeight, Equiv.symm_apply_apply, ← cubeEquiv_apply] using
      congrFun (cachedEqWeight_eq point) (cubeEquiv n i)
  induction terms with
  | nil => simp only [tensorCombinationImage, List.foldr_nil, Fin.getElem_fin, Vector.getElem_replicate, List.map_nil, List.sum_nil]
  | cons term terms ih =>
    simp only [tensorCombinationImage, List.foldr_cons, Fin.getElem_fin, Vector.getElem_ofFn,
      sparseAdd_eq, sparseMul_eq, List.map_cons, List.sum_cons]
    simpa only [tensorCombinationImage, Fin.getElem_fin, sparseAdd_eq, sparseMul_eq] using
      congrArg₂ (fun x y : E => term.1 * x + y) (lookup term.2) ih

/-- Materialize the combined tensor once before repeated Boolean-coordinate lookups. -/
@[macro_inline] def tensorCombination {n : Nat} (terms : List (E × (Fin n → E))) : Whir.Table E n :=
  let image := tensorCombinationImage terms
  fun u => image[(cubeEquiv n).symm u]

/-- Shared sparse combinations preserve the specified linear combination. -/
theorem tensorCombination_eq {n : Nat} (terms : List (E × (Fin n → E))) (u : Whir.Cube n) :
    tensorCombination terms u = (terms.map fun term => term.1 * Whir.eqWeight term.2 u).sum := by
  simp only [tensorCombination, tensorCombinationImage_get, ← cubeEquiv_apply,
    Equiv.apply_symm_apply]

end LeanVmSecurity.Pcs
