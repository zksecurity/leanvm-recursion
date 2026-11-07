/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.PcsNativeWeights
public import LeanVmSecurity.Instance.EvaluatedClaims

/-! Physical point selectors for the production factored Basis. -/
set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
@[expose] public section
namespace LeanVmSecurity.Prover.PcsNative
open LeanVmSecurity.Field LeanVmSecurity.Protocol BF64 Bus
open CompPoly CMlPolynomialEval

/-- The direct word selector is the local point appended with the selected Boolean suffix. -/
theorem liftPoint_vector (n offset : Nat) (point : Array Scalar)
    (size : point.size ≤ n) (fits : offset+2^point.size ≤ 2^n) :
    (liftPoint n offset point).map WordExt3.toField =
      Vector.cast (Nat.add_sub_cancel' size)
        (Vector.ofFn (fun i : Fin point.size => point[i.val]!.toField) ++
          (Algebra.boolVec (⟨offset / 2^point.size, by
            apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos point.size)).mpr
            rw [← pow_add, Nat.sub_add_cancel size]
            have := Nat.two_pow_pos point.size
            omega⟩ : Fin (2^(n-point.size))) : Vector E (n-point.size))) := by
  apply Vector.ext
  intro i hi
  simp only [liftPoint, Vector.getElem_map, Vector.getElem_ofFn,
    Vector.getElem_cast, Vector.getElem_append, Algebra.boolVec]
  split_ifs <;> rfl

/-- Aligned physical placement is exactly the lifted point's complete equality tensor. -/
theorem liftPoint_weight (n offset : Nat) (point : Array Scalar)
    (size : point.size ≤ n) (aligned : 2^point.size ∣ offset)
    (fits : offset+2^point.size ≤ 2^n) :
    placedTable n point.size offset (Whir.eqWeight (fun i => point[i.val]!.toField)) =
      Whir.eqWeight (fun i : Fin n => (liftPoint n offset point)[i].toField) := by
  funext u
  let selector := (liftPoint n offset point).map WordExt3.toField
  have lifted : (fun i : Fin n => selector[i.val]) =
      (fun i : Fin n => (liftPoint n offset point)[i].toField) := by
    funext i
    simp only [selector, Vector.getElem_map, Fin.getElem_fin]
  rw [← lifted, Instance.eqWeight_vector]
  dsimp only [selector]
  rw [liftPoint_vector n offset point size fits,
    Instance.lagrangeBasis_window size offset aligned fits]
  simp only [placedTable, LeanVmSecurity.Pcs.cubeEquiv, Equiv.coe_fn_symm_mk]
  have inside : (offset ≤ (LeanVmSecurity.Pcs.cubeIndex n u).val ∧
      (LeanVmSecurity.Pcs.cubeIndex n u).val < offset+2^point.size) ↔
      (offset ≤ (LeanVmSecurity.Pcs.cubeIndex n u).val ∧
      (LeanVmSecurity.Pcs.cubeIndex n u).val-offset < 2^point.size) := by omega
  by_cases yes : offset ≤ (LeanVmSecurity.Pcs.cubeIndex n u).val ∧
      (LeanVmSecurity.Pcs.cubeIndex n u).val < offset+2^point.size
  · simp only [yes, inside.mp yes, and_self, dite_true]
    rw [Algebra.lagrangeBasis_getElem_nat]
    simp only [Whir.eqWeight, Vector.getElem_ofFn, Fin.getElem_fin, LeanVmSecurity.Pcs.mask]
  · have no : ¬ (offset ≤ (LeanVmSecurity.Pcs.cubeIndex n u).val ∧
        (LeanVmSecurity.Pcs.cubeIndex n u).val-offset < 2^point.size) :=
      fun h => yes (inside.mpr h)
    simp only [yes, no, dite_false]

/-- Fixed selector coordinates are the corresponding absolute physical-address bits. -/
theorem liftPoint_get (n offset : Nat) (point : Array Scalar) (i : Fin n) :
    (liftPoint n offset point)[i] = if i.val < point.size then point[i.val]!
      else if offset.testBit i.val then one else zero := by
  simp only [liftPoint, Fin.getElem_fin, Vector.getElem_ofFn]
  by_cases localBit : i.val < point.size
  · simp only [localBit, ite_true]
  · simp only [localBit, ite_false]
    rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]

/-- Extracting a retained interval recovers each original point coordinate. -/
theorem point_extract_get (point : Array Scalar) (start stop i : Nat)
    (valid : i < (point.extract start stop).size) :
    (point.extract start stop)[i]! = point[start+i]! := by
  have bound : start+i < point.size := by
    have h := valid
    simp only [Array.size_extract] at h
    omega
  rw [getElem!_pos (point.extract start stop) i valid, Array.getElem_extract,
    getElem!_pos point (start+i) bound]

/-- Low physical coordinates retain the low interval selector and point prefix. -/
theorem liftPoint_low (vars lanes offset : Nat) (point : Array Scalar) (i : Fin vars) :
    (liftPoint (vars+lanes) offset point)[Fin.castAdd lanes i] =
      (liftPoint vars (offset%2^vars) (point.extract 0 vars))[i] := by
  rw [liftPoint_get, liftPoint_get]
  simp only [Fin.val_castAdd, Array.size_extract, Nat.sub_zero]
  by_cases localBit : i.val < point.size
  · have retained : i.val < min vars point.size := by omega
    simp only [localBit, retained, ite_true]
    rw [point_extract_get point 0 vars i.val (by simpa only [Array.size_extract, Nat.sub_zero] using retained)]
    simp only [Nat.zero_add]
  · have outside : ¬ i.val < min vars point.size := by omega
    simp only [localBit, outside, ite_false, Nat.testBit_mod_two_pow, i.isLt, decide_true,
      Bool.true_and]

/-- High physical coordinates retain the suffix point and the lane selector. -/
theorem liftPoint_high (vars lanes offset : Nat) (point : Array Scalar) (i : Fin lanes) :
    (liftPoint (vars+lanes) offset point)[Fin.natAdd vars i] =
      (liftPoint lanes (offset/2^vars) (point.extract vars point.size))[i] := by
  rw [liftPoint_get, liftPoint_get]
  simp only [Fin.val_natAdd, Array.size_extract, Nat.min_self]
  by_cases localBit : vars+i.val < point.size
  · have retained : i.val < point.size-vars := by omega
    simp only [localBit, retained, ite_true]
    rw [point_extract_get point vars point.size i.val (by
      simpa only [Array.size_extract, Nat.min_self] using retained)]
  · have outside : ¬ i.val < point.size-vars := by omega
    simp only [localBit, outside, ite_false, Nat.testBit_div_two_pow, Nat.add_comm]

/-- Every aligned point's low tensor fits entirely within its selected lane window. -/
theorem pointLow_fits (vars offset height : Nat) (aligned : 2^height ∣ offset) :
    offset%2^vars + 2^(min vars height) ≤ 2^vars := by
  by_cases small : vars ≤ height
  · have multiple : 2^vars ∣ offset := dvd_trans (pow_dvd_pow 2 small) aligned
    rw [Nat.mod_eq_zero_of_dvd multiple, Nat.min_eq_left small, Nat.zero_add]
  · have order : height ≤ vars := by omega
    obtain ⟨k, rfl⟩ := aligned
    have power : 2^vars = 2^height * 2^(vars-height) := by
      rw [← pow_add, Nat.add_sub_cancel' order]
    rw [Nat.min_eq_right order, power, Nat.mul_mod_mul_left]
    have bound := Nat.mod_lt k (Nat.two_pow_pos (vars-height))
    have positive := Nat.two_pow_pos height
    nlinarith

/-- Physical point tensors factor into the exact low window and high lane selector. -/
theorem pointWeight_split (vars lanes offset : Nat) (point : Array Scalar)
    (size : point.size ≤ vars+lanes) (aligned : 2^point.size ∣ offset)
    (fits : offset+2^point.size ≤ 2^(vars+lanes))
    (x : Whir.Cube vars) (l : Whir.Cube lanes) :
    placedTable (vars+lanes) point.size offset
      (Whir.eqWeight (fun i => point[i.val]!.toField)) (Fin.addCases x l) =
      Whir.eqWeight (fun i =>
        (liftPoint vars (offset%2^vars) (point.extract 0 vars))[i].toField) x *
      Whir.eqWeight (fun i =>
        (liftPoint lanes (offset/2^vars) (point.extract vars point.size))[i].toField) l := by
  rw [liftPoint_weight (vars+lanes) offset point size aligned fits, Whir.eqWeight_add]
  simp only [liftPoint_low, liftPoint_high]

/-- The low selector's live interval is aligned to its complete local tensor. -/
theorem pointLow_aligned (vars offset : Nat) (point : Array Scalar)
    (aligned : 2^point.size ∣ offset) :
    2^(point.extract 0 vars).size ∣ offset%2^vars := by
  simp only [Array.size_extract, Nat.sub_zero]
  apply (Nat.dvd_mod_iff (pow_dvd_pow 2 (Nat.min_le_left vars point.size))).mpr
  exact dvd_trans (pow_dvd_pow 2 (Nat.min_le_right vars point.size)) aligned

/-- The prefix selector is precisely a compact placed tensor inside one lane. -/
theorem pointLow_weight (vars offset : Nat) (point : Array Scalar)
    (aligned : 2^point.size ∣ offset) :
    placedTable vars (point.extract 0 vars).size (offset%2^vars)
      (Whir.eqWeight (fun i => (point.extract 0 vars)[i.val]!.toField)) =
      Whir.eqWeight (fun i =>
        (liftPoint vars (offset%2^vars) (point.extract 0 vars))[i].toField) := by
  apply liftPoint_weight
  · simp only [Array.size_extract, Nat.sub_zero]
    exact Nat.min_le_left vars point.size
  · exact pointLow_aligned vars offset point aligned
  · simpa only [Array.size_extract, Nat.sub_zero] using pointLow_fits vars offset point.size aligned

/-- Successful point-window preparation retains the exact aligned physical placement. -/
theorem pointBasisWindow_valid (vars n offset : Nat) (point : Array Scalar)
    (window : CompStark.Pcs.BasisWindow (2^vars))
    (success : pointBasisWindow vars n offset point = .ok window) :
    point.size ≤ n ∧ 2^point.size ∣ offset ∧ offset+2^point.size ≤ 2^n := by
  unfold pointBasisWindow at success
  dsimp only at success
  split at success
  · assumption
  · cases success

/-- Compact native point columns are precisely the lifted low equality tensor. -/
theorem pointBasisWindow_weight (vars n offset : Nat) (point : Array Scalar)
    (window : CompStark.Pcs.BasisWindow (2^vars))
    (success : pointBasisWindow vars n offset point = .ok window) :
    (fun u : Whir.Cube vars => window.expand[LeanVmSecurity.Pcs.cubeIndex vars u].toField) =
      Whir.eqWeight (fun i =>
        (liftPoint vars (offset%2^vars) (point.extract 0 vars))[i].toField) := by
  have valid := pointBasisWindow_valid vars n offset point window success
  rw [← pointLow_weight vars offset point valid.2.1]
  have fits : offset%2^vars+(equalityTable (point.extract 0 vars)).size ≤ 2^vars := by
    rw [equalityTable_size, Array.size_extract, Nat.sub_zero]
    exact pointLow_fits vars offset point.size valid.2.1
  simp only [pointBasisWindow, valid, fits, and_self, ite_true, dite_true, pure, Except.pure,
    Except.ok.injEq] at success
  subst window
  funext u
  simp only [CompStark.Pcs.BasisWindow.expand, Fin.getElem_fin, Vector.getElem_ofFn,
    equalityTable_size, placedTable]
  split_ifs with inside
  · rw [← getElem!_pos _ _ (by
      rw [equalityTable_size]
      omega)]
    have index : LeanVmSecurity.Pcs.cubeIndex (point.extract 0 vars).size
        (LeanVmSecurity.Pcs.mask (point.extract 0 vars).size
          ⟨(LeanVmSecurity.Pcs.cubeIndex vars u).val-offset%2^vars, by omega⟩) =
        ⟨(LeanVmSecurity.Pcs.cubeIndex vars u).val-offset%2^vars, by omega⟩ :=
      (LeanVmSecurity.Pcs.cubeEquiv _).symm_apply_apply _
    rw [← equality_arrayTable (point.extract 0 vars).size (point.extract 0 vars) rfl]
    simp only [arrayTable, index]
    rw [getElem!_pos _ _ (by rw [equalityTable_size]; omega),
      getElem!_pos _ _ (by rw [equalityTable_size]; omega)]
    rfl
  · rfl

end LeanVmSecurity.Prover.PcsNative
