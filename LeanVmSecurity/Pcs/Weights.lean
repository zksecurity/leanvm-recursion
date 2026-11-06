/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Pcs.Basis
public import LeanVmSecurity.Keccak.Gkr.Executable

/-! Shared sparse tensor weights for physical opening claims. -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace LeanVmSecurity.Pcs
open LeanVmSecurity.Field

/-- Multiply scalar weights while retaining shared zero and unit values. -/
def sparseMul (a b : E) : E :=
  if a = 0 then 0 else if b = 0 then 0 else if a = 1 then b else if b = 1 then a else a * b

/-- The sparse branches preserve field multiplication. -/
theorem sparseMul_eq (a b : E) : sparseMul a b = a * b := by
  unfold sparseMul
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

/-- Materialize a linear combination after sharing every input tensor. -/
@[macro_inline] def tensorCombination {n : Nat} (terms : List (E × (Fin n → E))) : Whir.Table E n :=
  let images := terms.map fun term => (term.1, sparseCubeWeights term.2)
  let image := Vector.ofFn fun i : Fin (2 ^ n) =>
    sparseSum (images.map fun term => sparseMul term.1 term.2[i])
  fun u => image[(cubeEquiv n).symm u]

/-- Shared sparse combinations preserve the specified linear combination. -/
theorem tensorCombination_eq {n : Nat} (terms : List (E × (Fin n → E))) (u : Whir.Cube n) :
    tensorCombination terms u = (terms.map fun term => term.1 * Whir.eqWeight term.2 u).sum := by
  have lookup (point : Fin n → E) :
      (sparseCubeWeights point)[((cubeEquiv n).symm u).val] = Whir.eqWeight point u :=
    congrFun (cachedEqWeight_eq point) u
  simp only [tensorCombination, Fin.getElem_fin, Vector.getElem_ofFn, sparseSum_eq,
    List.map_map, Function.comp_def, sparseMul_eq, lookup]

end LeanVmSecurity.Pcs
