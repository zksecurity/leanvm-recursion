/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compose.Budget

/-! Exact agreement between the ordered per-challenge error table and the adaptive budgets. -/

set_option Elab.async false
set_option smartUnfolding true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

@[expose] public section
namespace LeanVmSecurity.Compose

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol

attribute [local irreducible] constraintCount Keccak.Gkr.steps

noncomputable section

/-- A fixed local error repeated once per coordinate has its exact natural multiplicity. -/
theorem errorRows_coordinates (count : ℕ) (kind : ℕ → Challenge) (error : ENNReal) :
    (((List.range count).map fun i => (⟨kind i, error⟩ : ErrorRow)).map ErrorRow.error).sum =
      (count : ENNReal) * error := by
  simp only [List.map_map, Function.comp_def, List.map_const', List.length_range,
    List.sum_replicate, nsmul_eq_mul]

/-- Multiplying a field-root error by a coordinate count multiplies its numerator. -/
theorem overE_mul (a b : ℕ) : overE (a * b) = (a : ENNReal) * overE b := by
  simp only [overE, Nat.cast_mul, mul_div_assoc]

/-- The ordered bus layer rows sum to the component's exact total numerator. -/
theorem busErrorRows_sum (list : ℝ) (steps : List ℕ) (used layer : ℕ) :
    ((busErrorRows list steps used layer).map ErrorRow.error).sum =
      ENNReal.ofReal list * overE (GrandProduct.errorNumerator steps used) := by
  induction steps generalizing used layer with
  | nil => simp only [busErrorRows, List.map_nil, List.sum_nil,
      GrandProduct.errorNumerator, overE_zero, mul_zero]
  | cons radix rest ih =>
      simp only [busErrorRows, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        List.map_nil, List.sum_nil, add_zero, errorRows_coordinates, ih,
        GrandProduct.errorNumerator, outerError, overE_add]
      simp only [overE, Nat.cast_mul, Nat.cast_one, div_eq_mul_inv, mul_add]
      ac_rfl

/-- The Keccak rows retain precisely the wire suffix's challenge budget, scaled once. -/
theorem wireErrorRows_sum (list : ℝ) (steps : List Keccak.Gkr.WireStep) :
    ((steps.filterMap (fun
      | .message _ => none
      | .challenge kind => some (⟨.keccak kind, outerError list kind.numerator⟩ : ErrorRow))).map
        ErrorRow.error).sum = ENNReal.ofReal list * wireBudget steps := by
  induction steps with
  | nil => simp only [List.filterMap_nil, List.map_nil, List.sum_nil, wireBudget, mul_zero]
  | cons step rest ih =>
      cases step with
      | message n => exact ih
      | challenge kind =>
          change outerError list kind.numerator +
            ((rest.filterMap (fun
              | .message _ => none
              | .challenge kind => some (⟨.keccak kind, outerError list kind.numerator⟩ : ErrorRow))).map
                ErrorRow.error).sum =
            ENNReal.ofReal list * (overE kind.numerator + wireBudget rest)
          rw [ih, mul_add]
          rfl

/-- Every outer error row carries the same unrounded initial-list multiplier. -/
theorem outerErrorRows_sum (prog : Program) (layout : Layout) (packs : ℕ) (list : ℝ) :
    ((outerErrorRows prog layout packs list).map ErrorRow.error).sum =
      ENNReal.ofReal list * outerBudget prog layout packs := by
  rw [outerErrorRows]
  simp only [List.map_append, List.sum_append]
  rw [busErrorRows_sum]
  erw [wireErrorRows_sum list ((Keccak.Gkr.steps packs).drop (packs + 4))]
  simp only [List.map_cons, List.sum_cons,
    List.map_nil, List.sum_nil, add_zero, errorRows_coordinates]
  simp only [outerError, outerBudget, Bus.error, TableSumcheck.error, gkrSteps,
    overE, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_eq_mul_inv, mul_add, add_mul]
  ac_rfl

/-- The WHIR rows sum to its own level-local adaptive budget at every level index. -/
theorem whirErrorRows_sum {vars : ℕ} (schedule : Whir.Schedule K vars)
    (security : Whir.SecurityParameters schedule) (claims level : ℕ) :
    ((whirErrorRows schedule security claims level).map ErrorRow.error).sum =
      whirBudget schedule security claims := by
  induction schedule generalizing claims level with
  | last lanes tail encoding queries =>
      simp only [whirErrorRows, whirBudget, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero, errorRows_coordinates]
      ac_rfl
  | more lanes encoding queries rest ih =>
      simp only [whirErrorRows, whirBudget, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero, errorRows_coordinates, ih]
      ac_rfl

/-- The unchanged error table agrees exactly with the scaled outer and unscaled WHIR budgets. -/
theorem totalError_eq_budgets (prog : Program) (layout : Layout) (packs : ℕ) {vars : ℕ}
    (schedule : Whir.Schedule K vars) (security : Whir.SecurityParameters schedule) (claims : ℕ) :
    totalError prog layout packs schedule security claims =
      ENNReal.ofReal (initialListBound schedule security) * outerBudget prog layout packs +
        whirBudget schedule security claims := by
  simp only [totalError, errorTable, List.map_append, List.sum_append,
    outerErrorRows_sum, whirErrorRows_sum]

end
end LeanVmSecurity.Compose
