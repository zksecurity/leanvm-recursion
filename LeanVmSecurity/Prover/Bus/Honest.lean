/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Bus.Table
public import LeanVmSecurity.Prover.Bus.Tree
public import LeanVmSecurity.Protocol.TableSumcheck

/-! Polynomial identities for the honest transmitted quartic tails and compressed cubics. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Arithmetization
open Polynomial
noncomputable section

/-- The prepared four-child kernel performs the protocol affine restriction at every coordinate. -/
theorem foldChildren_refines (values : Array Scalar) (r : Scalar) (i : Fin (values.size / 8 * 4)) :
    (foldChildren values (CompStark.Sumcheck.prepare r))[i.val]!.toField =
      (1 - r.toField) * values[8 * (i.val / 4) + i.val % 4]!.toField +
        r.toField * values[8 * (i.val / 4) + 4 + i.val % 4]!.toField := by
  have hi : i.val < (foldChildren values (CompStark.Sumcheck.prepare r)).size := by
    simpa only [foldChildren, Vector.size_toArray] using i.isLt
  rw [getElem!_pos (foldChildren values (CompStark.Sumcheck.prepare r)) i.val hi]
  change ((CompStark.Sumcheck.fold (CompStark.Sumcheck.prepare r) (values.size / 8) 4
    (Vector.ofFn fun j => values[j.val]!))[i]).toField = _
  rw [CompStark.Sumcheck.fold_refines]
  simp only [Vector.getElem_ofFn]
  have hlo : 2 * (i.val / 4) * 4 + i.val % 4 = 8 * (i.val / 4) + i.val % 4 := by omega
  have hhi : (2 * (i.val / 4) + 1) * 4 + i.val % 4 = 8 * (i.val / 4) + 4 + i.val % 4 := by omega
  rw [hlo, hhi]
/-- Each prepared high-variable table restriction preserves the protocol column interpolation. -/
theorem bindHigh_refines (rows : Array (Array Scalar)) (r : Scalar) (i : Fin (rows.size / 2))
    (c : Nat) (hc : c < rows[i.val]!.size) :
    ((bindHigh rows (CompStark.Sumcheck.prepare r))[i.val]!)[c]!.toField =
      (1 - r.toField) * (rows[i.val]!)[c]!.toField +
        r.toField * (rows[i.val + rows.size / 2]!)[c]!.toField := by
  have hi : i.val < (bindHigh rows (CompStark.Sumcheck.prepare r)).size := by
    simpa only [bindHigh, Array.size_ofFn] using i.isLt
  rw [getElem!_pos (bindHigh rows (CompStark.Sumcheck.prepare r)) i.val hi]
  simp only [bindHigh, Array.getElem_ofFn]
  rw [getElem!_pos _ c (by simpa only [Array.size_ofFn] using hc)]
  simp only [Array.getElem_ofFn, CompStark.Sumcheck.toField_interpolate]

/-- Adding a high coordinate appends its zero and one weighted blocks. -/
theorem equalityTable_push (point : Array Scalar) (r : Scalar) :
    equalityTable (point.push r) =
      ((equalityTable point).map fun w => mul w (add one r)) ++
        ((equalityTable point).map fun w => mul w r) := by
  simp only [equalityTable, Array.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, Array.foldl_push]

/-- Equality weights have one entry per Boolean point. -/
theorem equalityTable_size (point : Array Scalar) : (equalityTable point).size = 2 ^ point.size := by
  simp only [equalityTable, Array.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  apply Array.foldl_induction (motive := fun n (table : Array Scalar) => table.size = 2 ^ n)
  · rfl
  · intro i table ih
    simp only [Array.size_append, Array.size_map, ih, pow_succ]
    omega

/-- Every executable equality weight is the protocol Boolean basis coefficient. -/
theorem equalityTable_refines (point : Array Scalar) (j : Nat) (hj : j < 2 ^ point.size) :
    (equalityTable point)[j]!.toField =
      ∏ k : Fin point.size, eqFactor point[k.val]!.toField (bit j k.val) := by
  simp only [equalityTable, Array.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  have h := Array.foldl_induction (as := point)
    (motive := fun n (table : Array Scalar) => table.size = 2 ^ n ∧
      ∀ j < 2 ^ n, table[j]!.toField =
        ∏ k : Fin n, eqFactor point[k.val]!.toField (bit j k.val))
    (init := #[one])
    (f := fun table r => (table.map fun w => mul w (add one r)) ++
      (table.map fun w => mul w r)) ?_ ?_
  · exact h.2 j hj
  · refine ⟨rfl, ?_⟩
    intro j hj
    have he : j = 0 := by simpa only [pow_zero, Nat.lt_one_iff] using hj
    subst j
    rw [Fin.prod_univ_zero]
    rfl
  · intro i table h
    rcases h with ⟨hs, ht⟩
    refine ⟨by simp only [Array.size_append, Array.size_map, hs, pow_succ]; omega, ?_⟩
    intro j hj
    have ha : j < ((table.map fun w => mul w (add one point[i])) ++
        (table.map fun w => mul w point[i])).size := by
      simp only [Array.size_append, Array.size_map, hs]
      rw [pow_succ] at hj
      omega
    rw [getElem!_pos ((table.map fun w => mul w (add one point[i])) ++
      (table.map fun w => mul w point[i])) j ha, Array.getElem_append]
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    by_cases hl : j < table.size
    · simp only [Array.size_map, hl, ↓reduceDIte, Array.getElem_map, mul_toField,
        add_toField, one_toField]
      rw [← getElem!_pos table j hl, ht j (by omega)]
      have hb : j.testBit i.val = false := Nat.testBit_lt_two_pow (by omega)
      simp only [bit, hb, Bool.false_eq_true, ↓reduceIte, eqFactor,
        mul_one, mul_zero, add_zero, CharTwo.sub_eq_add, getElem!_pos point i.val i.isLt, Fin.getElem_fin]
    · have hh : j - table.size < table.size := by
        rw [pow_succ] at hj
        omega
      simp only [Array.size_map, hl, ↓reduceDIte, Array.getElem_map, mul_toField]
      rw [← getElem!_pos table (j - table.size) hh, ht (j - table.size) (by omega)]
      have hb : j.testBit i.val = true :=
        Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) (by omega)
      simp only [bit, hb, ↓reduceIte, eqFactor, sub_self, mul_zero, mul_one, zero_add,
        getElem!_pos point i.val i.isLt]
      apply congrArg (fun x : E => x * point[i].toField)
      apply Finset.prod_congr rfl
      intro k _
      have he : j = 2 ^ i.val + (j - table.size) := by omega
      have hbits : j.testBit k.val = (j - table.size).testBit k.val := by
        conv_lhs => rw [he]
        exact Nat.testBit_two_pow_add_gt k.isLt _
      rw [hbits]

/-- Evaluating a concatenation of scaled forms is the sum of the scaled values. -/
theorem eval_scaled_flatMap {ι : Type} (indices : List ι) (weights : ι → Scalar) (forms : ι → Form) (v : Nat → Scalar) :
    (eval (indices.flatMap fun i => scale (weights i) (forms i)) v).toField =
      (indices.map fun i => (weights i).toField * (eval (forms i) v).toField).sum := by
  induction indices with
  | nil => simp only [List.flatMap_nil, eval, zero_toField, List.map_nil, List.sum_nil]
  | cons i rest ih =>
    simp only [List.flatMap_cons, eval_append, eval_scale, ih, List.map_cons, List.sum_cons]

/-- Row-local word fingerprints agree with the protocol at its Boolean equality weights. -/
theorem sourceForm_refines (weights : Array Scalar) (beta : Scalar) (alpha : Fin 4 → E)
    (hw : ∀ i : Fin 16, weights[i.val]!.toField =
      ∏ k : Fin 4, eqFactor (alpha k) (bit i.val k.val))
    (source : Source) (v : Nat → Scalar) :
    (eval (sourceForm weights beta source) v).toField =
      Protocol.Bus.form alpha beta.toField source (fun c => (v c).toField) := by
  cases source with
  | state _ | memory _ | bytecode _ => simp only [sourceForm, eval, zero_toField, Protocol.Bus.form]
  | count t c => simp only [sourceForm, eval, monomial, add_toField, mul_toField, one_toField,
      zero_toField, one_mul, mul_one, add_zero, Protocol.Bus.form]
  | table t f =>
    simp only [sourceForm, eval_append, eval_scaled_flatMap, eval, monomial,
      mul_toField, add_toField, one_toField, zero_toField, mul_one, add_zero,
      mixed_toField, base_toField, BF64.Word.toField_ofField,
      ← List.ofFn_eq_map, List.sum_ofFn, compile_refines t]
    rw [Protocol.Bus.form, fingerprintE, CharTwo.sub_eq_add]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [flushTuple, Fin.val_zero, Fin.val_succ, Nat.add_eq_zero_iff,
      Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, ← rowEval_eq]
    have hw0 : weights[0]!.toField = ∏ k : Fin 4, eqFactor (alpha k) (bit 0 k.val) := hw ⟨0, by decide⟩
    rw [hw0, add_assoc]
    apply congrArg (fun x : E => beta.toField + x)
    rw [mul_comm]
    apply congrArg₂ (· + ·) rfl
    apply Finset.sum_congr rfl
    intro i _
    have hwi : weights[i.val + 1]!.toField =
        ∏ k : Fin 4, eqFactor (alpha k) (bit (i.val + 1) k.val) :=
      hw ⟨i.val + 1, by omega⟩
    rw [hwi, mul_comm]

/-- Actual sampled fingerprint coordinates discharge the equality-weight obligation. -/
theorem sourceForm_equalityTable (alpha : Vector Scalar 4) (beta : Scalar)
    (source : Source) (v : Nat → Scalar) :
    (eval (sourceForm (equalityTable alpha.toArray) beta source) v).toField =
      Protocol.Bus.form (fun k => alpha.toArray[k.val]!.toField) beta.toField source
        (fun c => (v c).toField) := by
  apply sourceForm_refines
  intro i
  exact (equalityTable_refines alpha.toArray i.val
    (by simpa only [Vector.size_toArray, Nat.reducePow] using i.isLt)).trans
      (Fintype.prod_equiv (finCongr alpha.size_toArray) _ _ (fun _ => rfl))

/-- The normalized base-row path used to build leaves preserves the exact protocol fingerprint. -/
theorem tableLeaf_refines (alpha : Vector Scalar 4) (beta : Scalar)
    (source : Source) (row : Nat → BF64.Word) :
    (evalBase (normalize (sourceForm (equalityTable alpha.toArray) beta source)) row).toField =
      Protocol.Bus.form (fun k => alpha.toArray[k.val]!.toField) beta.toField source
        (fun c => ofK (row c).toField) := by
  rw [evalBase_refines, normalize_refines, sourceForm_equalityTable]
  rfl

/-- A list-point fold starts by restricting its lowest coordinate. -/
private theorem mle_cons (values : Array Scalar) (r : Scalar) (point : List Scalar) :
    mle values (r :: point).toArray =
      mle (Array.ofFn fun i : Fin (values.size / 2) =>
        interpolate values[2 * i.val]! values[2 * i.val + 1]! r) point.toArray := by
  simp only [mle, Array.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure,
    ← Array.foldl_toList, List.foldl_cons]

/-- Function-built vectors expose their indexed function without array casts. -/
private theorem vectorGet_ofFn {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  exact Vector.getElem_ofFn i.isLt

/-- The head of a function-built vector is its zero coordinate. -/
private theorem vectorHead_ofFn {α : Type} {n : Nat} (f : Fin (n + 1) → α) :
    (Vector.ofFn f).head = f 0 := by
  exact Vector.getElem_ofFn (by omega)

/-- Removing a function-built vector head increments its function index. -/
private theorem vectorTail_ofFn {α : Type} {n : Nat} (f : Fin (n + 1) → α) :
    (Vector.ofFn f).tail = Vector.ofFn (fun i : Fin n => f i.succ) := by
  apply Vector.ext
  intro i hi
  simp only [Vector.tail_eq_cast_extract, Vector.getElem_cast, Vector.getElem_extract,
    Vector.getElem_ofFn, Nat.add_comm]
  apply congrArg f
  exact Fin.ext (by simp only [Fin.val_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- The complete word evaluator agrees with CompPoly's low-variable-first evaluator. -/
theorem mle_refines (point : List Scalar) (values : Array Scalar)
    (hs : values.size = 2 ^ point.length) :
    (mle values point.toArray).toField =
      CompPoly.CMlPolynomialEval.evalMle
        (Vector.ofFn fun i : Fin (2 ^ point.length) => values[i.val]!.toField)
        (Vector.ofFn fun k : Fin point.length => point[k.val]!.toField) := by
  induction point generalizing values with
  | nil =>
    simp only [mle, Array.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure,
      ← Array.foldl_toList, List.foldl_nil, CompPoly.CMlPolynomialEval.evalMle_zero,
      vectorGet_ofFn]
  | cons r point ih =>
    rw [mle_cons]
    let folded := Array.ofFn fun i : Fin (values.size / 2) =>
      interpolate values[2 * i.val]! values[2 * i.val + 1]! r
    have hfold : folded.size = 2 ^ point.length := by
      simp only [folded, Array.size_ofFn, hs, List.length_cons, pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    rw [ih folded hfold]
    rw [CompPoly.CMlPolynomialEval.evalMle_succ]
    apply congrArg₂ CompPoly.CMlPolynomialEval.evalMle
    · apply Vector.ext
      intro i hi
      simp only [folded, CompPoly.CMlPolynomialEval.evalMleLayer,
        CompPoly.CMlPolynomialEval.evalMleStep, vectorGet_ofFn, Vector.getElem_ofFn,
        vectorHead_ofFn]
      rw [getElem!_pos (Array.ofFn fun j : Fin (values.size / 2) =>
          interpolate values[2 * j.val]! values[2 * j.val + 1]! r) i (by
            simp only [Array.size_ofFn, hs, List.length_cons, pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
            exact hi)]
      simp only [Array.getElem_ofFn, interpolate_toField, Fin.val_zero, List.getElem!_cons_zero]

    · rw [vectorTail_ofFn]
      apply Vector.ext
      intro i hi
      simp only [Vector.getElem_ofFn, Fin.val_succ, List.getElem!_cons_succ]

/-- The complete executable evaluator is the protocol's multilinear extension. -/
theorem mle_protocol (point : List Scalar) (values : Array Scalar)
    (hs : values.size = 2 ^ point.length) :
    (mle values point.toArray).toField =
      Protocol.mle point.length (fun i => values[i]!.toField)
        (point.map BF64.WordExt3.toField) := by
  rw [mle_refines point values hs, Protocol.mle_eq_evalMle]
  apply congrArg₂ CompPoly.CMlPolynomialEval.evalMle rfl
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some,
    getElem!_pos point i hi]

/-- Complete base-column openings use the same protocol multilinear extension. -/
theorem mleBase_protocol (point : List Scalar) (values : Array BF64.Word)
    (hs : values.size = 2 ^ point.length) :
    (mleBase values point.toArray).toField =
      Protocol.mle point.length (fun i => ofK values[i]!.toField)
        (point.map BF64.WordExt3.toField) := by
  rw [mleBase, mle_protocol point (values.map base) (by simpa only [Array.size_map] using hs)]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [getElem!_pos (values.map base) i.val (by simpa only [Array.size_map, hs] using i.isLt)]
  simp only [Array.getElem_map, base_toField,
    getElem!_pos values i.val (by simpa only [hs] using i.isLt)]

/-- Affine lines for four low-variable child restrictions. -/
def childPolynomial (a da b db c dc d dd : Scalar) : Polynomial E :=
  (C a.toField + C da.toField * X) * (C b.toField + C db.toField * X) *
    (C c.toField + C dc.toField * X) * (C d.toField + C dd.toField * X)

/-- Every quartic tail coefficient is that of the honest product of child lines. -/
theorem quarticTail_polynomial (a da b db c dc d dd : Scalar) :
    childPolynomial a da b db c dc d dd =
      C ((mul (mul a b) (mul c d)).toField) +
      C ((quarticTail a da b db c dc d dd)[0]).toField * X +
      C ((quarticTail a da b db c dc d dd)[1]).toField * X ^ 2 +
      C ((quarticTail a da b db c dc d dd)[2]).toField * X ^ 3 +
      C ((quarticTail a da b db c dc d dd)[3]).toField * X ^ 4 := by
  simp only [childPolynomial, quarticTail, quadratic, Vector.getElem_mk,
    List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
    mul_toField, add_toField, map_add, map_mul]
  ring

/-- Four child lines have degree at most four, the GKR cofactor degree. -/
theorem childPolynomial_degree (a da b db c dc d dd : Scalar) :
    (childPolynomial a da b db c dc d dd).natDegree ≤ 4 := by
  have line (x dx : E) : (C x + C dx * X).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · simp only [natDegree_C]; omega
    · exact natDegree_mul_le.trans (by simp only [natDegree_C, natDegree_X]; omega)
  unfold childPolynomial
  exact natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_mul_le.trans (Nat.add_le_add (line _ _) (line _ _))) (line _ _))) (line _ _))

/-- Transmitted positive coefficients agree with the retained protocol's cofactor-tail encoding. -/
theorem quarticTail_refines (a da b db c dc d dd : Scalar) (i : Fin 4) :
    (quarticTail a da b db c dc d dd)[i].toField =
      Protocol.GrandProduct.encode 4
        ⟨childPolynomial a da b db c dc d dd,
          Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le
            (childPolynomial_degree a da b db c dc d dd))⟩ i := by
  change (quarticTail a da b db c dc d dd)[i].toField =
    (childPolynomial a da b db c dc d dd).coeff (i.val + 1)
  rw [quarticTail_polynomial]
  fin_cases i <;> norm_num only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow,
    ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add, Fin.getElem_fin]

/-- The normalized tail loop accumulates weighted coefficients in source-row order. -/
theorem roundTail_as_fold (values equality : Array Scalar) :
    roundTail values equality =
      (List.range equality.size).foldl (fun coeffs i =>
        let lo := fun child => values[8 * i + child]?.getD one
        let hi := fun child => values[8 * i + 4 + child]?.getD one
        let tail := quarticTail (lo 0) (add (lo 0) (hi 0))
          (lo 1) (add (lo 1) (hi 1)) (lo 2) (add (lo 2) (hi 2))
          (lo 3) (add (lo 3) (hi 3))
        Vector.ofFn fun c => add coeffs[c] (mul equality[i]! tail[c])) #v[zero,zero,zero,zero] := by
  simp only [roundTail, roundTailWith, addTail_eq, pairTail_eq, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure,
    ← List.range_eq_range']

/-- Every accumulated cofactor coefficient is its equality-weighted Boolean sum. -/
theorem roundTail_sum (values equality : Array Scalar) (c : Fin 4) :
    (roundTail values equality)[c].toField =
      ((List.range equality.size).map fun i =>
        let lo := fun child => values[8 * i + child]?.getD one
        let hi := fun child => values[8 * i + 4 + child]?.getD one
        equality[i]!.toField *
          (quarticTail (lo 0) (add (lo 0) (hi 0))
            (lo 1) (add (lo 1) (hi 1)) (lo 2) (add (lo 2) (hi 2))
            (lo 3) (add (lo 3) (hi 3)))[c].toField).sum := by
  rw [roundTail_as_fold]
  have hzero : (#v[zero, zero, zero, zero][c]).toField = 0 := by fin_cases c <;> rfl
  have h := List.foldl_hom (fun v : Vector Scalar 4 => v[c].toField)
    (l := List.range equality.size) (init := #v[zero, zero, zero, zero])
    (g₁ := fun coeffs i =>
      let lo := fun child => values[8 * i + child]?.getD one
      let hi := fun child => values[8 * i + 4 + child]?.getD one
      let tail := quarticTail (lo 0) (add (lo 0) (hi 0))
        (lo 1) (add (lo 1) (hi 1)) (lo 2) (add (lo 2) (hi 2))
        (lo 3) (add (lo 3) (hi 3))
      Vector.ofFn fun c => add coeffs[c] (mul equality[i]! tail[c]))
    (g₂ := fun total i =>
      let lo := fun child => values[8 * i + child]?.getD one
      let hi := fun child => values[8 * i + 4 + child]?.getD one
      total + equality[i]!.toField *
        (quarticTail (lo 0) (add (lo 0) (hi 0))
          (lo 1) (add (lo 1) (hi 1)) (lo 2) (add (lo 2) (hi 2))
          (lo 3) (add (lo 3) (hi 3)))[c].toField)
    (by intro total i; simp only [Fin.getElem_fin, Vector.getElem_ofFn, add_toField, mul_toField])
  simpa only [List.sum_eq_foldl, List.foldl_map, hzero] using h.symm

/-- The weighted quartic cofactor polynomial represented by one native GKR round. -/
def roundPolynomial (values equality : Array Scalar) : Polynomial E :=
  ((List.range equality.size).map fun i =>
    let lo := fun child => values[8 * i + child]?.getD one
    let hi := fun child => values[8 * i + 4 + child]?.getD one
    C equality[i]!.toField * childPolynomial (lo 0) (add (lo 0) (hi 0))
      (lo 1) (add (lo 1) (hi 1)) (lo 2) (add (lo 2) (hi 2))
      (lo 3) (add (lo 3) (hi 3))).sum
/-- Native normalized tails are the positive coefficients of the weighted cofactor. -/
theorem roundTail_coefficient (values equality : Array Scalar) (c : Fin 4) :
    (roundTail values equality)[c].toField =
      (roundPolynomial values equality).coeff (c.val + 1) := by
  rw [roundTail_sum, roundPolynomial, Polynomial.coeff_list_sum_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [Polynomial.coeff_C_mul]
  apply congrArg (fun x : E => equality[i]!.toField * x)
  exact quarticTail_refines _ _ _ _ _ _ _ _ c
/-- Equality-weighted averaging preserves the quartic cofactor degree. -/
theorem roundPolynomial_degree (values equality : Array Scalar) :
    (roundPolynomial values equality).natDegree ≤ 4 := by
  have h (indices : List Nat) :
      ((indices.map fun i =>
        let lo := fun child => values[8 * i + child]?.getD one
        let hi := fun child => values[8 * i + 4 + child]?.getD one
        C equality[i]!.toField * childPolynomial (lo 0) (add (lo 0) (hi 0))
          (lo 1) (add (lo 1) (hi 1)) (lo 2) (add (lo 2) (hi 2))
          (lo 3) (add (lo 3) (hi 3))).sum).natDegree ≤ 4 := by
    induction indices with
    | nil => simp only [List.map_nil, List.sum_nil, Polynomial.natDegree_zero]; omega
    | cons i rest ih =>
      simp only [List.map_cons, List.sum_cons]
      apply Polynomial.natDegree_add_le_of_degree_le
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (childPolynomial_degree ..)
      · exact ih
  exact h _

/-- The complete normalized coefficient accumulator refines the retained GKR message encoding. -/
theorem roundTail_refines (values equality : Array Scalar) (c : Fin 4) :
    (roundTail values equality)[c].toField =
      Protocol.GrandProduct.encode 4
        ⟨roundPolynomial values equality,
          Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le
            (roundPolynomial_degree values equality))⟩ c :=
  roundTail_coefficient values equality c


/-- The table message's coefficients are those of eq(zeta,Y) times its quadratic cofactor. -/
theorem compressedCubic_polynomial (zeta : Scalar) (p : Vector Scalar 3) :
    (C (1 + zeta.toField) + X) *
        (C p[0].toField + C p[1].toField * X + C p[2].toField * X ^ 2) =
      C ((compressedCubic zeta p)[0]).toField +
      C (p[0].toField + (1 + zeta.toField) * p[1].toField) * X +
      C ((compressedCubic zeta p)[1]).toField * X ^ 2 +
      C ((compressedCubic zeta p)[2]).toField * X ^ 3 := by
  simp only [compressedCubic, Vector.getElem_mk, List.getElem_toArray,
    List.getElem_cons_zero, List.getElem_cons_succ,
    mul_toField, add_toField, one_toField, map_add, map_mul]
  ring_nf

/-- Every degree-two sparse form restricts to the quadratic used by the table prover. -/
theorem eval_affine_quadratic (form : Form) (h : ∀ term ∈ form, term.2.length ≤ 2)
    (lo hi : Nat → Scalar) (r : Scalar) :
    (eval form (fun c => interpolate (lo c) (hi c) r)).toField =
      (eval form lo).toField +
        ((eval form lo).toField + (eval form hi).toField +
          (eval (quadraticPart form) (fun c => add (lo c) (hi c))).toField) * r.toField +
        (eval (quadraticPart form) (fun c => add (lo c) (hi c))).toField * r.toField ^ 2 := by
  induction form with
  | nil => simp only [eval, quadraticPart, List.filter_nil, zero_toField, zero_add, zero_mul]
  | cons term rest ih =>
    rcases term with ⟨w, cs⟩
    have hc := h (w, cs) (List.mem_cons_self ..)
    have hr : ∀ term ∈ rest, term.2.length ≤ 2 := fun term ht => h term (List.mem_cons_of_mem _ ht)
    specialize ih hr
    cases cs with
    | nil =>
      simp only [eval, monomial, quadraticPart, List.filter_cons, List.length_nil,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, mul_toField, add_toField,
        one_toField, mul_one] at ih ⊢
      rw [ih]
      ring_nf
      simp only [CharTwo.two_eq_zero, mul_zero, add_zero]
    | cons a cs =>
      cases cs with
      | nil =>
        simp only [eval, monomial, quadraticPart, List.filter_cons, List.length_cons,
          List.length_nil, Nat.reduceAdd, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
          mul_toField, add_toField, one_toField, mul_one, interpolate_toField] at ih ⊢
        rw [ih, CharTwo.sub_eq_add]
        ring_nf
      | cons b cs =>
        have he : cs = [] := by
          cases cs with
          | nil => rfl
          | cons c cs => simp only [List.length_cons] at hc; omega
        subst cs
        simp only [eval, monomial, quadraticPart, List.filter_cons, List.length_cons,
          List.length_nil, Nat.reduceAdd, Nat.reduceBEq, ↓reduceIte,
          mul_toField, add_toField, one_toField, mul_one, interpolate_toField] at ih ⊢
        rw [ih, CharTwo.sub_eq_add]
        ring_nf
        simp only [CharTwo.two_eq_zero, mul_zero, add_zero]


/-- The native table loop accumulates the three quadratic coefficients in row order. -/
theorem tableRound_as_fold (form : Form) (rows : Array (Array Scalar)) (equality : Array Scalar) :
    tableRound form rows equality =
      let coefficients := (List.range (rows.size / 2)).foldl (fun (p : Scalar × Scalar × Scalar) i =>
        let lo := rows[i]!
        let hi := rows[i + rows.size / 2]!
        let a := eval form (fun c => lo[c]!)
        let b := eval form (fun c => hi[c]!)
        let d := eval (quadraticPart form) (fun c => add lo[c]! hi[c]!)
        (add p.1 (mul equality[i]! a),
          add p.2.1 (mul equality[i]! (add (add a b) d)),
          add p.2.2 (mul equality[i]! d))) (zero, zero, zero)
      #v[coefficients.1, coefficients.2.1, coefficients.2.2] := by
  simp only [tableRound, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure,
    ← List.range_eq_range']

/-- A complete native table round evaluates to its weighted restricted sparse-form sum. -/
theorem tableRound_evaluate (form : Form) (h : ∀ term ∈ form, term.2.length ≤ 2)
    (rows : Array (Array Scalar)) (equality : Array Scalar) (r : Scalar) :
    (tableRound form rows equality)[0].toField +
        (tableRound form rows equality)[1].toField * r.toField +
        (tableRound form rows equality)[2].toField * r.toField ^ 2 =
      ((List.range (rows.size / 2)).map fun i =>
        equality[i]!.toField *
          (eval form (fun c => interpolate (rows[i]!)[c]!
            (rows[i + rows.size / 2]!)[c]! r)).toField).sum := by
  rw [tableRound_as_fold]
  simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
    List.getElem_cons_succ]
  let f := fun (p : Scalar × Scalar × Scalar) =>
    p.1.toField + p.2.1.toField * r.toField + p.2.2.toField * r.toField ^ 2
  have hom := List.foldl_hom f
    (l := List.range (rows.size / 2)) (init := (zero, zero, zero))
    (g₁ := fun p i =>
      let lo := rows[i]!
      let hi := rows[i + rows.size / 2]!
      let a := eval form (fun c => lo[c]!)
      let b := eval form (fun c => hi[c]!)
      let d := eval (quadraticPart form) (fun c => add lo[c]! hi[c]!)
      (add p.1 (mul equality[i]! a),
        add p.2.1 (mul equality[i]! (add (add a b) d)),
        add p.2.2 (mul equality[i]! d)))
    (g₂ := fun total i => total + equality[i]!.toField *
      (eval form (fun c => interpolate (rows[i]!)[c]!
        (rows[i + rows.size / 2]!)[c]! r)).toField) ?_
  · have hz : f (zero, zero, zero) = 0 := by
      simp only [f, zero_toField, zero_mul, add_zero]
    simpa only [List.sum_eq_foldl, List.foldl_map, hz] using hom.symm
  · intro p i
    dsimp only [f]
    rw [eval_affine_quadratic form h]
    simp only [add_toField, mul_toField]
    ring

/-- The protocol reconstructs the omitted linear coefficient, including waiting-table debt. -/
theorem compressedCubic_evaluate (z p0 p1 p2 u r : E) :
    Protocol.TableSumcheck.messageOps.evaluate
      ((1 + z) * p0 + z * (p0 + p1 + p2) + u)
      ((1 + z) * p0, ![p1 + (1 + z) * p2, p2]) r =
      (1 + z + r) * (p0 + p1 * r + p2 * r ^ 2) + u * r := by
  simp only [Protocol.TableSumcheck.messageOps, Sumcheck.compressedOps, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one,
    CharTwo.sub_eq_add, CharTwo.two_eq_zero, zero_mul, add_zero]
  ring_nf
  simp only [CharTwo.two_eq_zero, mul_zero, add_zero]

/-- With no waiting tables, an honest cubic advances the equality-weighted quadratic claim. -/
theorem compressedCubic_complete (z p0 p1 p2 r : E) :
    Protocol.TableSumcheck.messageOps.evaluate
      ((1 + z) * p0 + z * (p0 + p1 + p2))
      ((1 + z) * p0, ![p1 + (1 + z) * p2, p2]) r =
      (1 + z + r) * (p0 + p1 * r + p2 * r ^ 2) := by
  simpa only [add_zero, zero_mul] using compressedCubic_evaluate z p0 p1 p2 0 r

/-- Zero Boolean residual tables remain zero at every recycled-point restriction. -/
theorem ridersRestricted_complete {prog : Semantics.Program} (l : Protocol.Layout)
    (q : Protocol.Stack prog) (h : Protocol.GrandProduct.RidersZero l q)
    (point : Nat → Option E) : Protocol.GrandProduct.RidersRestricted l q point := by
  intro t residual member z _ _
  unfold Protocol.GrandProduct.rider Protocol.mle
  apply Finset.sum_eq_zero
  intro i _
  dsimp only
  rw [h t residual member i, zero_mul]

/-- Both intermediate and final-layer rider states hold for honest zero residual tables. -/
theorem riderState_complete {prog : Semantics.Program} (l : Protocol.Layout)
    (q : Protocol.Stack prog) (h : Protocol.GrandProduct.RidersZero l q)
    (last : Bool) (arity : Nat) (roundPoint childPoint : List E) :
    Protocol.GrandProduct.riderState l last arity roundPoint childPoint q := by
  cases last
  · exact h
  · exact ridersRestricted_complete l q h _

end
end LeanVmSecurity.Prover.Bus
