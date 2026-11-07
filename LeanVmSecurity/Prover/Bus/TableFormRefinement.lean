/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.TableSigmaRefinement
public import LeanVmSecurity.Prover.Bus.SourceFormRefinement
/-! Exact xi powers and agreement of the native batched forms with the retained table polynomial. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Arithmetization
set_option backward.isDefEq.respectTransparency false
/-- The power-table loop retains every earlier power and the next multiplicative accumulator. -/
theorem powers_loop (xi : Scalar) (count : Nat) :
    let state := (List.range count).foldl (fun state _ =>
      (state.1.push state.2, mul state.2 xi)) ((#[] : Array Scalar), one)
    state.1.size = count ∧ state.2.toField = xi.toField ^ count ∧
      ∀ i < count, state.1[i]!.toField = xi.toField ^ i := by
  induction count with
  | zero => exact ⟨rfl, rfl, fun i hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ count ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    let state := (List.range count).foldl (fun state _ =>
      (state.1.push state.2, mul state.2 xi)) ((#[] : Array Scalar), one)
    change state.1.size = count ∧ state.2.toField = xi.toField ^ count ∧ _ at ih
    refine ⟨by rw [Array.size_push, ih.1], by rw [mul, BF64.WordExt3.toField_mul, ih.2.1, pow_succ], ?_⟩
    intro i bound
    have hs : i < (state.1.push state.2).size := by rw [Array.size_push, ih.1]; exact bound
    rw [getElem!_pos _ i hs, Array.getElem_push]
    by_cases old : i < count
    · have live : i < state.1.size := by rw [ih.1]; exact old
      rw [dite_eq_left live]
      rw [← getElem!_pos state.1 i (by rw [ih.1]; exact old)]
      exact ih.2.2 i old
    · have done : ¬ i < state.1.size := by rw [ih.1]; exact old
      rw [dite_eq_right done]
      have same : i = count := by omega
      rw [same, ih.2.1]
/-- Every initialized xi batching coordinate is its specified power. -/
theorem powers_refines (xi : Scalar) (count i : Nat) (bound : i < count) :
    (powers xi count)[i]!.toField = xi.toField ^ i := by
  simpa only [powers, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.forIn_pure_yield_eq_foldl,
    pure_bind, Id.run_pure, ← List.range_eq_range'] using (powers_loop xi count).2.2 i bound
/-- Indexing a table residual stays inside the shared disjoint xi power table. -/
theorem constraintPower_bound (t : Fin 6) (i : Nat)
    (bound : i < (opcodeOperations (tableOpcode t)).constraints.length) :
    constraintOffsetExec t + i < constraintCountExec + 3 := by
  have symbolic : i < (constraints t).length := by simpa only [constraints, List.length_map] using bound
  have position := (Protocol.TableSumcheck.constraintPosition ⟨t, ⟨i, symbolic⟩⟩).isLt
  rw [Protocol.TableSumcheck.constraintPosition_val, constraintOffset_code, constraintCount_code] at position
  change constraintOffsetExec t + i < constraintCountExec at position
  omega

/-- Indexed residual enumeration agrees with its finite-coordinate form, preserving source order. -/
private theorem zipIdx_ofFn (items : List α) :
    items.zipIdx = List.ofFn (fun i : Fin items.length => (items[i.val], i.val)) := by
  apply List.ext_getElem
  · simp only [List.length_zipIdx, List.length_ofFn]
  · intro i left right
    simp only [List.getElem_zipIdx, List.getElem_ofFn, Nat.zero_add]

/-- Executable AIR batching evaluates to the exact disjoint powers of the retained row constraints. -/
theorem airForms_refines (xi : Scalar) (t : Fin 6) (v : Nat → Scalar) :
    (eval ((opcodeOperations (tableOpcode t)).constraints.zipIdx.flatMap fun (e, i) =>
      scale (powers xi (constraintCountExec + 3))[constraintOffsetExec t + i]! (compile e)) v).toField =
      ∑ i : Fin (opcodeOperations (tableOpcode t)).constraints.length,
        xi.toField ^ (constraintOffsetExec t + i.val) *
          rowEval t (fun c => (v c).toField) (opcodeOperations (tableOpcode t)).constraints[i.val] := by
  rw [eval_scaled_flatMap, zipIdx_ofFn]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def]
  apply Finset.sum_congr rfl
  intro i _
  rw [powers_refines xi _ _ (constraintPower_bound t i.val i.isLt), compile_refines]

/-- Actual native xi-batched table forms evaluate to the retained AIR and source polynomials. -/
theorem prove_tableForms_refines (prog : Semantics.Program) (input : Input prog) (writer : Writer)
    (bus : Result) (finalWriter : Writer) (success : prove prog input writer = .ok (bus, finalWriter))
    (xi : Scalar) (t : Fin 6) (v : Nat → Scalar) :
    let alpha := (fingerprintAlpha writer).1
    let beta := (fingerprintAlpha writer).2.sample.1
    (eval ((tableForms bus xi)[t]) v).toField =
      (∑ i : Fin (opcodeOperations (tableOpcode t)).constraints.length,
        xi.toField ^ (constraintOffsetExec t + i.val) *
          rowEval t (fun c => (v c).toField) (opcodeOperations (tableOpcode t)).constraints[i.val]) +
      ∑ side : Fin 3, xi.toField ^ (constraintCountExec + side.val) *
        Protocol.Bus.tableForm prog input.layout (fun k => alpha.toArray[k.val]!.toField) beta.toField
          (bus.gkr.point.toList.map BF64.WordExt3.toField) side t (fun c => (v c).toField) := by
  simp only [tableForms, Fin.getElem_fin, Vector.getElem_ofFn, normalize_refines, eval_append]
  rw [airForms_refines, eval_scaled_flatMap, ← List.ofFn_eq_map, List.sum_ofFn]
  apply congrArg₂ (· + ·) rfl
  apply Finset.sum_congr rfl
  intro side _
  rw [powers_refines xi _ _ (by have := side.isLt; omega)]
  apply congrArg (fun value : E => xi.toField ^ (constraintCountExec + side.val) * value)
  simpa only [Fin.getElem_fin] using prove_forms_refines prog input writer bus finalWriter success side t v

/-- Native batched table forms are exactly the retained protocol row polynomial at the actual bus challenges. -/
theorem prove_tableForms_rowValue (prog : Semantics.Program) (input : Input prog) (writer : Writer)
    (bus : Result) (finalWriter : Writer) (success : prove prog input writer = .ok (bus, finalWriter))
    (output : Protocol.Bus.Output)
    (alpha : output.alpha = fun k => (fingerprintAlpha writer).1.toArray[k.val]!.toField)
    (beta : output.beta = (fingerprintAlpha writer).2.sample.1.toField)
    (point : output.point = bus.gkr.point.toList.map BF64.WordExt3.toField)
    (xi : Scalar) (t : Fin 6) (v : Nat → Scalar) :
    (eval ((tableForms bus xi)[t]) v).toField =
      Protocol.TableSumcheck.rowValue prog input.layout output xi.toField t (fun c => (v c).toField) := by
  simpa only [Protocol.TableSumcheck.rowValue_code, Protocol.TableSumcheck.rowValueExec,
    alpha, beta, point, Fin.getElem_fin] using prove_tableForms_refines prog input writer bus finalWriter success xi t v

end LeanVmSecurity.Prover.Bus
