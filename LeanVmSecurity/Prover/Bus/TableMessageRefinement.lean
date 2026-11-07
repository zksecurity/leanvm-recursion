/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.GroupedRefinement
public import LeanVmSecurity.Prover.Bus.TableRefinement
public import LeanVmSecurity.Prover.Bus.EndpointRefinement

/-! Honest table cofactor evaluations from the original packed factor columns. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- A live row pair is the original factor column restricted at the next descending challenge. -/
theorem tableRestriction_interpolate (source : Nat → Nat → E) (remaining : Nat)
    (suffix : List Scalar) (table : PackedColumns)
    (restricted : TableRestriction source (remaining + 1) suffix table)
    (r : Scalar) (i c : Nat) (row : i < 2 ^ remaining) (column : c < table.width) :
    (interpolate (table.toRows[i]!)[c]! (table.toRows[i + table.height / 2]!)[c]! r).toField =
      Protocol.mle (suffix.length + 1) (fun b => source (i + 2 ^ remaining * b) c)
        ((r :: suffix).map BF64.WordExt3.toField) := by
  have half : table.height / 2 = 2 ^ remaining := by rw [restricted.1, pow_succ]; omega
  have ib : i.toUSize.toNat = i := USize.toNat_ofNat_of_lt' (by have := table.heightBound; omega)
  have cb : c.toUSize.toNat = c := USize.toNat_ofNat_of_lt' (by have := table.widthBound; omega)
  have high : i.toUSize + (table.height / 2).toUSize = (i + table.height / 2).toUSize := by
    apply USize.toNat_inj.mp
    rw [table.highIndex i.toUSize (by rw [ib, half]; exact row), ib,
      USize.toNat_ofNat_of_lt' (by have := table.heightBound; omega)]
  have next := tableRestriction_bindHigh source remaining suffix table restricted r
  have value := next.2 i row c column
  rw [PackedColumns.bindHigh_getD table (CompStark.Sumcheck.prepare r) i.toUSize c.toUSize
    (by rw [ib, half]; exact row) (by rw [cb]; exact column), high,
    PackedColumns.getD_nat table i c (by omega) column,
    PackedColumns.getD_nat table (i + table.height / 2) c (by omega) column] at value
  rw [CompStark.Sumcheck.toField_interpolate] at value
  simpa only [interpolate_toField, List.length_cons] using value

/-- The equality-weighted cofactor at one descending challenge, expressed solely in original factor columns. -/
def tableCofactorValue (source : Nat → Nat → E) (remaining : Nat) (suffix : List Scalar)
    (form : Grouped) (equality : ScalarBuffer) (r : Scalar) : E :=
  ((List.range (2 ^ remaining)).map fun i => equality.toArray[i]!.toField *
    compactValue form.groups.size (fun c =>
      Protocol.mle (suffix.length + 1) (fun b => source (i + 2 ^ remaining * b) c)
        ((r :: suffix).map BF64.WordExt3.toField))).sum

set_option maxHeartbeats 100000 in
/-- Every packed quadratic cofactor evaluates to the honest original-column restriction sum. -/
theorem tableRestriction_round_evaluate (source : Nat → Nat → E) (remaining : Nat)
    (suffix : List Scalar) (table : PackedColumns) (form : Grouped)
    (restricted : TableRestriction source (remaining + 1) suffix table)
    (width : form.width = table.width) (equality : ScalarBuffer)
    (weights : table.height / 2 ≤ equality.length) (r : Scalar) :
    let p := table.round form.groups.size.toUSize equality
    p[0].toField + p[1].toField * r.toField + p[2].toField * r.toField ^ 2 =
      ((List.range (2 ^ remaining)).map fun i => equality.toArray[i]!.toField *
        compactValue form.groups.size (fun c =>
          Protocol.mle (suffix.length + 1) (fun b => source (i + 2 ^ remaining * b) c)
            ((r :: suffix).map BF64.WordExt3.toField))).sum := by
  have half : table.height / 2 = 2 ^ remaining := by rw [restricted.1, pow_succ]; omega
  dsimp only
  rw [PackedColumns.round_refines table form (by omega) equality weights,
    Grouped.round_evaluate, PackedColumns.size_toRows, half]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i member
  apply congrArg (fun v : E => equality.toArray[i]!.toField * v)
  refine compactValue_congr form _ _ ?_
  intro c hc
  simpa only [half] using tableRestriction_interpolate source remaining suffix table restricted r i c
    (List.mem_range.mp member) (by omega)

set_option maxHeartbeats 800000 in
/-- Original-column Boolean sums determine the exact transmitted cubic and its next scalar claim. -/
theorem tableRestriction_cubic_evaluate (source : Nat → Nat → E) (remaining : Nat)
    (suffix : List Scalar) (table : PackedColumns) (form : Grouped)
    (restricted : TableRestriction source (remaining + 1) suffix table)
    (width : form.width = table.width) (equality : ScalarBuffer)
    (weights : table.height / 2 ≤ equality.length) (z claim waiting r : Scalar)
    (current : claim.toField =
      (1 + z.toField) * tableCofactorValue source remaining suffix form equality zero +
        z.toField * tableCofactorValue source remaining suffix form equality one + waiting.toField) :
    let p := table.round form.groups.size.toUSize equality
    let endpoints := table.endpointRound form.groups.size.toUSize equality (equal z zero)
    let message := endpointCubic z claim waiting endpoints[0] endpoints[1]
    message = compressedCubic z p ∧
      (evaluateCubic claim message r).toField =
        (1 + z.toField + r.toField) * tableCofactorValue source remaining suffix form equality r +
          waiting.toField * r.toField := by
  have atZero := tableRestriction_round_evaluate source remaining suffix table form restricted width equality weights zero
  have atOne := tableRestriction_round_evaluate source remaining suffix table form restricted width equality weights one
  have atRound := tableRestriction_round_evaluate source remaining suffix table form restricted width equality weights r
  generalize hp : table.round form.groups.size.toUSize equality = p at atZero atOne atRound ⊢
  change p[0].toField + p[1].toField * zero.toField + p[2].toField * zero.toField ^ 2 =
    tableCofactorValue source remaining suffix form equality zero at atZero
  change p[0].toField + p[1].toField * one.toField + p[2].toField * one.toField ^ 2 =
    tableCofactorValue source remaining suffix form equality one at atOne
  simp only [zero_toField, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at atZero
  simp only [one_toField, one_pow, mul_one] at atOne
  have honest : claim.toField = p[0].toField + z.toField * (p[1].toField + p[2].toField) + waiting.toField := by
    rw [← atZero, ← atOne] at current
    rw [current]
    ring_nf
    simp only [CharTwo.two_eq_zero, mul_zero, zero_add]
  have endpoints := table.endpointRound_refines form.groups.size.toUSize equality (equal z zero)
  rw [hp] at endpoints
  have endpoint : (table.endpointRound form.groups.size.toUSize equality (equal z zero))[0] =
      if equal z zero then add (add p[0] p[1]) p[2] else p[0] := by
    apply BF64.WordExt3.toField_injective
    have same := congrArg Prod.fst endpoints
    dsimp only at same
    cases h : equal z zero <;> simpa only [h, Bool.false_eq_true, ↓reduceIte, add_toField] using same
  have slope : (table.endpointRound form.groups.size.toUSize equality (equal z zero))[1] = p[2] := by
    apply BF64.WordExt3.toField_injective
    exact congrArg Prod.snd endpoints
  dsimp only
  rw [endpoint, slope, endpointCubic_refines z claim waiting p honest]
  refine ⟨rfl, ?_⟩
  rw [evaluateCubic_refines]
  have expanded : claim.toField = (1 + z.toField) * p[0].toField +
      z.toField * (p[0].toField + p[1].toField + p[2].toField) + waiting.toField := by
    rw [honest]
    ring_nf
    simp only [CharTwo.two_eq_zero, mul_zero, add_zero]
  rw [expanded]
  simp only [compressedCubic, Vector.getElem_mk, List.getElem_toArray,
    List.getElem_cons_zero, List.getElem_cons_succ, mul_toField, add_toField, one_toField]
  simp only [Nat.cast_one]
  rw [compressedCubic_evaluate]
  exact congrArg (fun v : E => (1 + z.toField + r.toField) * v + waiting.toField * r.toField) atRound

end
end LeanVmSecurity.Prover.Bus
