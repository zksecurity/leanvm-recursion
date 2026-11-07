/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.TableMessageRefinement

/-! Six-table accumulation of honest cofactor coefficients. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- A table's weighted endpoint or slope contribution to the shared round. -/
def tableEndpointContribution {prog : Semantics.Program} (input : Input prog)
    (forms : Vector Grouped 6) (remaining : Nat) (tables : Vector (Option PackedColumns) 6)
    (weights : Vector Scalar 6) (equality : ScalarBuffer) (atOne : Bool) (c : Fin 2) (t : Fin 6) : E :=
  if remaining < input.layout.height t then
    match tables[t] with
    | none => 0
    | some rows => weights[t].toField *
        (rows.endpointRound (forms[t]).groups.size.toUSize equality atOne)[c].toField
  else 0

/-- Successful ordered endpoint accumulation sums every active table exactly once. -/
private theorem tableEndpointForIn_sum {prog : Semantics.Program} (input : Input prog)
    (forms : Vector Grouped 6) (remaining : Nat) (tables : Vector (Option PackedColumns) 6)
    (weights : Vector Scalar 6) (equality : ScalarBuffer) (atOne : Bool)
    (indices : List (Fin 6)) (initial result : Vector Scalar 2)
    (success : (forIn indices initial fun t p => do
      if remaining < input.layout.height t then
        match tables[t] with
        | some rows =>
          let coefficients := rows.endpointRound (forms[t]).groups.size.toUSize equality atOne
          pure (ForInStep.yield (Vector.ofFn fun c => add p[c] (mul weights[t] coefficients[c])))
        | _ => do
          throw "active table is missing its packed columns"
          pure (ForInStep.yield p)
      else pure (ForInStep.yield p)) = (Except.ok result : Except String _)) :
    ∀ c : Fin 2, result[c].toField = initial[c].toField +
      (indices.map (tableEndpointContribution input forms remaining tables weights equality atOne c)).sum := by
  induction indices generalizing initial with
  | nil =>
    cases success
    intro c
    simp only [List.map_nil, List.sum_nil, add_zero]
  | cons t rest ih =>
    rw [List.forIn_cons] at success
    by_cases active : remaining < input.layout.height t
    · simp only [active, ↓reduceIte] at success
      cases ht : tables[t] with
      | none => simp only [ht, throw, Except.bind, bind] at success; cases success
      | some rows =>
        simp only [ht, bind, Except.bind, pure, Except.pure] at success
        intro c
        rw [ih _ success c]
        simp only [Fin.getElem_fin, Vector.getElem_ofFn, add_toField, mul_toField,
          List.map_cons, List.sum_cons, tableEndpointContribution, active, ↓reduceIte, ht]
        ring
    · simp only [active, ↓reduceIte, bind, Except.bind, pure, Except.pure] at success
      intro c
      rw [ih _ success c]
      simp only [List.map_cons, List.sum_cons, tableEndpointContribution, active, ↓reduceIte, zero_add]

/-- The actual effectful six-table coefficient kernel is the weighted endpoint sum. -/
theorem tableCoefficients_sum {prog : Semantics.Program} (input : Input prog)
    (forms : Vector Grouped 6) (remaining : Nat) (tables : Vector (Option PackedColumns) 6)
    (weights : Vector Scalar 6) (equality : ScalarBuffer) (atOne : Bool) (result : Vector Scalar 2)
    (success : tableCoefficients input forms remaining tables weights equality atOne = .ok result) :
    ∀ c : Fin 2, result[c].toField =
      ((List.finRange 6).map (tableEndpointContribution input forms remaining tables weights equality atOne c)).sum := by
  have h := tableEndpointForIn_sum input forms remaining tables weights equality atOne
    (List.finRange 6) #v[zero, zero] result (by
      simp only [tableCoefficients, bind_pure] at success
      convert success using 1
      congr 1)
  intro c
  have hc := h c
  fin_cases c <;> simpa only [Fin.getElem_fin, Vector.getElem_mk, List.getElem_toArray,
    List.getElem_cons_zero, List.getElem_cons_succ, zero_toField, zero_add] using hc

/-- A table's weighted full quadratic coefficient, with zero contribution while waiting. -/
def tableQuadraticContribution {prog : Semantics.Program} (input : Input prog)
    (forms : Vector Grouped 6) (remaining : Nat) (tables : Vector (Option PackedColumns) 6)
    (weights : Vector Scalar 6) (equality : ScalarBuffer) (c : Fin 3) (t : Fin 6) : E :=
  if remaining < input.layout.height t then
    match tables[t] with
    | none => 0
    | some rows => weights[t].toField *
        (rows.round (forms[t]).groups.size.toUSize equality)[c].toField
  else 0

/-- The shared cofactor is the weighted sum of all active table quadratics. -/
def tableQuadraticCoefficients {prog : Semantics.Program} (input : Input prog)
    (forms : Vector Grouped 6) (remaining : Nat) (tables : Vector (Option PackedColumns) 6)
    (weights : Vector Scalar 6) (equality : ScalarBuffer) (c : Fin 3) : E :=
  ((List.finRange 6).map (tableQuadraticContribution input forms remaining tables weights equality c)).sum

/-- Every selected table endpoint and slope comes from its full weighted quadratic. -/
theorem tableEndpointContribution_refines {prog : Semantics.Program} (input : Input prog)
    (forms : Vector Grouped 6) (remaining : Nat) (tables : Vector (Option PackedColumns) 6)
    (weights : Vector Scalar 6) (equality : ScalarBuffer) (atOne : Bool) (t : Fin 6) :
    let q := tableQuadraticContribution input forms remaining tables weights equality
    tableEndpointContribution input forms remaining tables weights equality atOne 0 t =
      (if atOne then q 0 t + q 1 t + q 2 t else q 0 t) ∧
    tableEndpointContribution input forms remaining tables weights equality atOne 1 t = q 2 t := by
  dsimp only
  unfold tableEndpointContribution tableQuadraticContribution
  by_cases active : remaining < input.layout.height t
  · simp only [active, ↓reduceIte]
    cases ht : tables[t] with
    | none => cases atOne <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero, and_self]
    | some rows =>
      have h := rows.endpointRound_refines (forms[t]).groups.size.toUSize equality atOne
      have endpoint := congrArg Prod.fst h
      have slope := congrArg Prod.snd h
      dsimp only at endpoint slope ⊢
      simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_one, Fin.val_two] at endpoint slope ⊢
      rw [endpoint, slope]
      cases atOne <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_add, and_self]
  · simp only [active, ↓reduceIte]
    cases atOne <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero, and_self]

/-- The production two-coefficient output is the selected endpoint and slope of the six-table cofactor. -/
theorem tableCoefficients_refines {prog : Semantics.Program} (input : Input prog)
    (forms : Vector Grouped 6) (remaining : Nat) (tables : Vector (Option PackedColumns) 6)
    (weights : Vector Scalar 6) (equality : ScalarBuffer) (atOne : Bool) (result : Vector Scalar 2)
    (success : tableCoefficients input forms remaining tables weights equality atOne = .ok result) :
    let q := tableQuadraticCoefficients input forms remaining tables weights equality
    result[0].toField = (if atOne then q 0 + q 1 + q 2 else q 0) ∧ result[1].toField = q 2 := by
  have h := tableCoefficients_sum input forms remaining tables weights equality atOne result success
  dsimp only
  have h0 := h 0
  have h1 := h 1
  simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_one] at h0 h1 ⊢
  constructor
  · rw [h0]
    have he : tableEndpointContribution input forms remaining tables weights equality atOne 0 =
        fun t => if atOne then
          tableQuadraticContribution input forms remaining tables weights equality 0 t +
          tableQuadraticContribution input forms remaining tables weights equality 1 t +
          tableQuadraticContribution input forms remaining tables weights equality 2 t
        else tableQuadraticContribution input forms remaining tables weights equality 0 t := by
      funext t
      exact (tableEndpointContribution_refines input forms remaining tables weights equality atOne t).1
    rw [he]
    cases atOne <;> simp only [Bool.false_eq_true, ↓reduceIte, List.sum_map_add, tableQuadraticCoefficients]
  · rw [h1]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    exact (tableEndpointContribution_refines input forms remaining tables weights equality atOne t).2


/-- Evaluating the shared quadratic is the weighted sum of the original six tables' cofactor restrictions. -/
theorem tableQuadraticCoefficients_evaluate {prog : Semantics.Program} (input : Input prog)
    (forms : Vector Grouped 6) (remaining : Nat) (tables : Vector (Option PackedColumns) 6)
    (weights : Vector Scalar 6) (equality : ScalarBuffer)
    (sources : Vector (Nat → Nat → E) 6) (suffixes : Vector (List Scalar) 6)
    (restricted : ∀ t : Fin 6, remaining < input.layout.height t →
      ∃ table, tables[t] = some table ∧ (forms[t]).width = table.width ∧
        table.height / 2 ≤ equality.length ∧
        TableRestriction sources[t] (remaining + 1) suffixes[t] table) (r : Scalar) :
    let q := tableQuadraticCoefficients input forms remaining tables weights equality
    q 0 + q 1 * r.toField + q 2 * r.toField ^ 2 =
      ((List.finRange 6).map fun t => if remaining < input.layout.height t then
        weights[t].toField * tableCofactorValue sources[t] remaining suffixes[t] forms[t] equality r else 0).sum := by
  dsimp only
  unfold tableQuadraticCoefficients
  rw [← List.sum_map_mul_right, ← List.sum_map_mul_right, ← List.sum_map_add, ← List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  by_cases active : remaining < input.layout.height t
  · obtain ⟨table, same, width, enough, original⟩ := restricted t active
    simp only [tableQuadraticContribution, active, ↓reduceIte, same]
    have h := tableRestriction_round_evaluate sources[t] remaining suffixes[t] table forms[t]
      original width equality enough r
    change _ = tableCofactorValue sources[t] remaining suffixes[t] forms[t] equality r at h
    simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_one, Fin.val_two] at h ⊢
    rw [← h]
    ring
  · simp only [tableQuadraticContribution, active, ↓reduceIte, zero_mul, add_zero]

/-- Honest aggregate claims determine the exact shared cubic and its original six-table cofactor update. -/
theorem tableAggregate_cubic_evaluate {prog : Semantics.Program} (input : Input prog)
    (forms : Vector Grouped 6) (remaining : Nat) (tables : Vector (Option PackedColumns) 6)
    (weights : Vector Scalar 6) (equality : ScalarBuffer) (z claim waiting r : Scalar)
    (result : Vector Scalar 2)
    (success : tableCoefficients input forms remaining tables weights equality (equal z zero) = .ok result)
    (current : let q := tableQuadraticCoefficients input forms remaining tables weights equality
      claim.toField = q 0 + z.toField * (q 1 + q 2) + waiting.toField) :
    let q := tableQuadraticCoefficients input forms remaining tables weights equality
    let p := Vector.ofFn (fun c : Fin 3 => BF64.WordExt3.ofField (q c))
    let message := endpointCubic z claim waiting result[0] result[1]
    message = compressedCubic z p ∧
      (evaluateCubic claim message r).toField =
        (1 + z.toField + r.toField) * (q 0 + q 1 * r.toField + q 2 * r.toField ^ 2) +
          waiting.toField * r.toField := by
  let q := tableQuadraticCoefficients input forms remaining tables weights equality
  let p := Vector.ofFn (fun c : Fin 3 => BF64.WordExt3.ofField (q c))
  have hp (c : Fin 3) : p[c].toField = q c := by
    simp only [p, Fin.getElem_fin, Vector.getElem_ofFn, BF64.WordExt3.toField_ofField]
  have projected := tableCoefficients_refines input forms remaining tables weights equality
    (equal z zero) result success
  change result[0].toField = (if equal z zero then q 0 + q 1 + q 2 else q 0) ∧
    result[1].toField = q 2 at projected
  have hp0 : p[0].toField = q 0 := by simpa only [Fin.getElem_fin, Fin.val_zero, Fin.val_one, Fin.val_two] using hp 0
  have hp1 : p[1].toField = q 1 := by simpa only [Fin.getElem_fin, Fin.val_zero, Fin.val_one, Fin.val_two] using hp 1
  have hp2 : p[2].toField = q 2 := by simpa only [Fin.getElem_fin, Fin.val_zero, Fin.val_one, Fin.val_two] using hp 2
  have honest : claim.toField = p[0].toField + z.toField * (p[1].toField + p[2].toField) + waiting.toField := by
    simpa only [hp0, hp1, hp2] using current
  have endpoint : result[0] = (if equal z zero then add (add p[0] p[1]) p[2] else p[0]) := by
    apply BF64.WordExt3.toField_injective
    rw [projected.1]
    cases equal z zero <;> simp only [Bool.false_eq_true, ↓reduceIte, add_toField, hp0, hp1, hp2]
  have slope : result[1] = p[2] :=
    BF64.WordExt3.toField_injective (projected.2.trans (hp 2).symm)
  change endpointCubic z claim waiting result[0] result[1] = compressedCubic z p ∧ _
  rw [endpoint, slope, endpointCubic_refines z claim waiting p honest]
  refine ⟨rfl, ?_⟩
  simp only [evaluateCubic, compressedCubic, Vector.getElem_mk, List.getElem_toArray,
    List.getElem_cons_zero, List.getElem_cons_succ, add_toField, mul_toField, one_toField, hp0, hp1, hp2]
  change claim.toField = q 0 + z.toField * (q 1 + q 2) + waiting.toField at current
  change _ = (1 + z.toField + r.toField) * (q 0 + q 1 * r.toField + q 2 * r.toField ^ 2) + waiting.toField * r.toField
  rw [current]
  ring_nf
  simp only [CharTwo.two_eq_zero, mul_zero, add_zero]

end
end LeanVmSecurity.Prover.Bus
