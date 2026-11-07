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

/-- Multiply extension words through the certified six-product machine-word kernel. -/
def mulLimbs (a b : E) : E :=
  BF64.WordExt3.toField (BF64.WordExt3.mul (BF64.WordExt3.ofField a) (BF64.WordExt3.ofField b))

/-- The machine-word cubic product agrees with the extension field's multiplication. -/
theorem mulLimbs_eq (a b : E) : mulLimbs a b = a * b := by
  rw [mulLimbs, BF64.WordExt3.toField_mul, BF64.WordExt3.toField_ofField,
    BF64.WordExt3.toField_ofField]

/-- Multiply scalar weights while retaining shared zero and unit values. -/
def sparseMul (a b : E) : E :=
  if a = 0 then 0 else if b = 0 then 0 else if a = 1 then b else if b = 1 then a else mulLimbs a b

/-- The sparse branches preserve field multiplication. -/
theorem sparseMul_eq (a b : E) : sparseMul a b = a * b := by
  unfold sparseMul
  rw [mulLimbs_eq]
  split_ifs <;> simp_all only [zero_mul, mul_zero, one_mul, mul_one]

/-- Expand a tensor with zero and unit selectors without multiplying those entries. -/
def sparseCubeWeights : {n : Nat} → (Fin n → E) → Vector E (2 ^ n)
  | 0, _ => #v[1]
  | n + 1, point =>
    let previous := sparseCubeWeights (fun i : Fin n => point i.castSucc)
    let right := point (Fin.last n)
    let left := 1 - right
    Vector.ofFn fun i : Fin (2 ^ (n + 1)) =>
      if h : i.val < 2 ^ n then sparseMul previous[i.val] left
      else sparseMul (previous[i.val - 2 ^ n]'(by
        have bound : i.val < 2 ^ n * 2 := by simpa only [pow_succ] using i.isLt
        omega)) right

/-- Sparse tensor expansion agrees with the generic equality-weight tensor. -/
theorem sparseCubeWeights_eq {n : Nat} (point : Fin n → E) :
    sparseCubeWeights point = Keccak.Gkr.cubeWeights point := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sparseCubeWeights, Keccak.Gkr.cubeWeights, ih, sparseMul_eq]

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
