/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.FormDegreeRefinement
public import LeanVmSecurity.Prover.Bus.Grouped
/-! Static allocation bounds on native bus and table polynomial forms. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Arithmetization
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- Combining one monomial adds at most one sparse term. -/
theorem insertTerm_length (weight : Scalar) (columns : List Nat) (terms : Form) :
    (insertTerm weight columns terms).length ≤ terms.length + 1 := by
  induction terms with
  | nil => exact le_refl _
  | cons term rest ih =>
    rcases term with ⟨other, indices⟩
    simp only [insertTerm]
    split <;> simp only [List.length_cons] <;> omega

/-- Sparse normalization cannot increase the number of terms. -/
theorem normalize_length (terms : Form) : (normalize terms).length ≤ terms.length := by
  induction terms with
  | nil => exact le_refl _
  | cons term rest ih =>
    simp only [normalize] at ih
    simp only [normalize, List.foldr_cons]
    split
    · exact ih.trans (by simp only [List.length_cons]; omega)
    · have h := insertTerm_length term.1 term.2 (normalize rest)
      simp only [normalize] at h
      change _ ≤ rest.length + 1
      omega

/-- Source-form lengths depend only on the fixed expression syntax. -/
theorem sourceForm_length (weights : Array Scalar) (beta : Scalar) (source : Source) :
    (sourceForm weights beta source).length = (sourceForm #[] zero source).length := by
  cases source <;> simp only [sourceForm, List.length_append, List.length_cons, List.length_nil,
    List.length_flatMap, scale, List.length_map]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
/-- All source expressions on one side use fewer than four thousand sparse terms. -/
theorem sources_term_cap (side : Fin 3) :
    ((sources side).map fun source => (sourceForm #[] zero source).length).sum ≤ 4096 := by
  fin_cases side <;> decide +kernel

/-- Adding a source grows each side/table polynomial by at most that source's length. -/
theorem addSourceForm_length (forms : Vector (Vector Form 6) 3) (side : Fin 3)
    (weight : Scalar) (weights : Array Scalar) (beta : Scalar) (source : Source) (s : Fin 3) (t : Fin 6) :
    (((addSourceForm forms side weight weights beta source)[s])[t]).length ≤
      ((forms[s])[t]).length + (sourceForm #[] zero source).length := by
  cases source with
  | state _ | memory _ | bytecode _ => simp only [addSourceForm, sourceForm, List.length_nil, Nat.add_zero, le_refl]
  | table u f | count u f =>
    by_cases hs : side.val = s.val
    · have same : side = s := Fin.ext hs
      subst s
      simp only [addSourceForm, Fin.getElem_fin, Vector.getElem_set_self]
      by_cases ht : u.val = t.val
      · have same : u = t := Fin.ext ht
        subst t
        simp only [Vector.getElem_set_self, List.length_append, scale, List.length_map,
          sourceForm_length, le_refl]
      · simp only [Vector.getElem_set, ht, ↓reduceIte]
        omega
    · simp only [addSourceForm, Fin.getElem_fin, Vector.getElem_set, hs, ↓reduceIte]
      omega

/-- Successful traversal grows each polynomial by the sum of source expression lengths. -/
theorem collectSource_fold_length (prog : Semantics.Program) (input : Input prog) (depth : Nat)
    (point : Array Scalar) (prepared : Array CompStark.Sumcheck.Prepared) (weights : Array Scalar)
    (beta : Scalar) (side : Fin 3) (items : List Source) (initial result : SourceCollection)
    (success : items.foldlM (collectSource prog input depth point prepared weights beta side) initial = .ok result)
    (s : Fin 3) (t : Fin 6) :
    ((result.forms[s])[t]).length ≤ ((initial.forms[s])[t]).length +
      (items.map fun source => (sourceForm #[] zero source).length).sum := by
  induction items generalizing initial with
  | nil => cases success; omega
  | cons source items ih =>
    simp only [List.foldlM_cons] at success
    cases step : collectSource prog input depth point prepared weights beta side initial source with
    | error e => simp only [step, bind, Except.bind] at success; cases success
    | ok next =>
      simp only [step, bind, Except.bind] at success
      have rest := ih next success
      have first := addSourceForm_length initial.forms side
        (selector depth (source.height input.layout prog) initial.offset point) weights beta source s t
      rw [← collectSource_forms prog input depth point prepared weights beta side initial next source step] at first
      simp only [List.map_cons, List.sum_cons]
      omega

/-- One source side adds at most the fixed source-term budget. -/
theorem collectSide_length (prog : Semantics.Program) (input : Input prog) (depth : Nat)
    (point : Array Scalar) (prepared : Array CompStark.Sumcheck.Prepared) (weights : Array Scalar)
    (beta : Scalar) (initial result : SourceCollection) (side : Fin 3)
    (success : collectSide prog input depth point prepared weights beta initial side = .ok result)
    (s : Fin 3) (t : Fin 6) :
    ((result.forms[s])[t]).length ≤ ((initial.forms[s])[t]).length + 4096 := by
  have size := collectSource_fold_length prog input depth point prepared
    (if side.val = 2 then #[one] ++ Array.replicate 15 zero else weights)
    (if side.val = 2 then zero else beta) side (sortedSources input.layout prog side)
    {initial with offset := 0} result success s t
  have perm := ((List.mergeSort_perm (sources side) (fun a b => decide (b.height input.layout prog ≤ a.height input.layout prog))).map
    (fun source => (sourceForm #[] zero source).length)).sum_eq
  change ((result.forms[s])[t]).length ≤ ((initial.forms[s])[t]).length + _ at size
  rw [sortedSources, perm] at size
  have cap := sources_term_cap side
  omega

/-- Source collection fits the sum of the three fixed side budgets. -/
theorem collectSources_length (prog : Semantics.Program) (input : Input prog) (depth : Nat)
    (point : Array Scalar) (weights : Array Scalar) (beta : Scalar) (writer : Writer)
    (result : SourceCollection) (success : collectSources prog input depth point weights beta writer = .ok result)
    (s : Fin 3) (t : Fin 6) : ((result.forms[s])[t]).length ≤ 12288 := by
  have loop (items : List (Fin 3)) (initial final : SourceCollection)
      (h : items.foldlM (collectSide prog input depth point (point.map CompStark.Sumcheck.prepare) weights beta)
        initial = .ok final) :
      ((final.forms[s])[t]).length ≤ ((initial.forms[s])[t]).length + 4096 * items.length := by
    induction items generalizing initial with
    | nil => cases h; omega
    | cons side items ih =>
      simp only [List.foldlM_cons] at h
      cases step : collectSide prog input depth point (point.map CompStark.Sumcheck.prepare) weights beta initial side with
      | error e => simp only [step, bind, Except.bind] at h; cases h
      | ok next =>
        simp only [step, bind, Except.bind] at h
        have rest := ih next h
        have first := collectSide_length prog input depth point _ weights beta initial next side step s t
        simp only [List.length_cons]
        omega
  have bound := loop (List.finRange 3) _ result success
  simpa only [Fin.getElem_fin, Vector.getElem_replicate, List.length_nil, List.length_finRange,
    Nat.zero_add, Nat.reduceMul] using bound

/-- Every successful bus proof has statically bounded sparse forms. -/
theorem prove_forms_length (prog : Semantics.Program) (input : Input prog) (writer : Writer)
    (bus : Result) (finalWriter : Writer) (success : prove prog input writer = .ok (bus, finalWriter)) :
    ∀ s : Fin 3, ∀ t : Fin 6, ((bus.forms[s])[t]).length ≤ 12288 := by
  simp only [prove, bind, Except.bind] at success
  split at success
  · cases success
  · split at success
    · cases success
    · split at success
      · cases success
      · rename_i collection collected
        simp only [pure, Except.pure] at success
        cases success
        intro s t
        simp only [Fin.getElem_fin, Vector.getElem_map]
        exact (normalize_length _).trans (collectSources_length _ _ _ _ _ _ _ collection collected s t)

/-- Inserting a product group increases the number of groups by at most one. -/
theorem insertGroup_length (left : Nat) (term : Term) (groups : List (Nat × Form)) :
    (insertGroup left term groups).length ≤ groups.length + 1 := by
  induction groups with
  | nil => exact le_refl _
  | cons group groups ih =>
    rcases group with ⟨column, right⟩
    simp only [insertGroup]
    split <;> simp only [List.length_cons] <;> omega

/-- Product factoring cannot create more groups than source terms. -/
theorem groupForms_length (source : Form) : (groupForms source).length ≤ source.length := by
  have loop (items : Form) :
      (items.foldr (fun (weight, columns) groups =>
        match columns with
        | [] | [_] => groups
        | head :: second :: tail => insertGroup (sharedColumn source head (second :: tail))
            (weight, columns.erase (sharedColumn source head (second :: tail))) groups) []).length ≤ items.length := by
    induction items with
    | nil => exact le_refl _
    | cons term items ih =>
      rcases term with ⟨weight, columns⟩
      simp only [List.foldr_cons, List.length_cons]
      cases columns with
      | nil => simpa only using ih.trans (Nat.le_succ _)
      | cons head tail =>
        cases tail with
        | nil => simpa only using ih.trans (Nat.le_succ _)
        | cons second tail =>
          simp only at *
          exact (insertGroup_length _ _ _).trans (Nat.add_le_add_right ih 1)
  exact loop source

/-- Compact factor columns occupy at most twice the source-term count plus one. -/
theorem grouped_width_le (source : Form) : (Grouped.ofForm source).width ≤ 1 + 2 * source.length := by
  simp only [Grouped.width, Grouped.ofForm, Array.size_map, List.size_toArray]
  have := groupForms_length source
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
/-- Compiling any one fixed AIR table uses at most the static sparse-term budget. -/
theorem constraints_term_cap (t : Fin 6) :
    (((opcodeOperations (tableOpcode t)).constraints).flatMap compile).length ≤ 4096 := by
  fin_cases t <;> decide +kernel

/-- Per-constraint challenge scaling preserves the syntax-only term count. -/
theorem constraints_scaled_length (expressions : List (Expression K)) (weight : Nat → Scalar) :
    (expressions.zipIdx.flatMap (fun p => scale (weight p.2) (compile p.1))).length =
      (expressions.flatMap compile).length := by
  simp only [List.length_flatMap, scale, List.length_map]
  have mapped : expressions.zipIdx.map (fun p => (compile p.1).length) =
      expressions.map (fun e => (compile e).length) := by
    calc
      _ = (expressions.zipIdx.map Prod.fst).map (fun e => (compile e).length) := by simp only [List.map_map, Function.comp_def]
      _ = _ := by rw [List.zipIdx_map_fst]
  rw [mapped]

/-- Xi-batched table polynomials retain a uniform sparse allocation bound. -/
theorem tableForms_length (bus : Result) (xi : Scalar)
    (bounded : ∀ s : Fin 3, ∀ t : Fin 6, ((bus.forms[s])[t]).length ≤ 12288) (t : Fin 6) :
    ((tableForms bus xi)[t]).length ≤ 40960 := by
  simp only [tableForms, Fin.getElem_fin, Vector.getElem_ofFn]
  refine (normalize_length _).trans ?_
  rw [List.length_append]
  have scaled := constraints_scaled_length ((opcodeOperations (tableOpcode t)).constraints)
    (fun i => (powers xi (constraintCountExec + 3))[constraintOffsetExec t + i]!)
  rw [scaled]
  have air := constraints_term_cap t
  have sideBound : (((List.finRange 3).flatMap fun s =>
      scale (powers xi (constraintCountExec + 3))[constraintCountExec + s.val]! (bus.forms[s])[t])).length ≤ 36864 := by
    simp only [List.length_flatMap, scale, List.length_map]
    have each : ((List.finRange 3).map fun s => ((bus.forms[s])[t]).length).sum ≤
        ((List.finRange 3).map fun _ => 12288).sum := by
      apply List.sum_le_sum
      intro s hs
      exact bounded s t
    simpa only [List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul, Nat.reduceMul] using each
  simp only [Fin.getElem_fin] at sideBound
  omega

/-- Every real table form has a compact packed width below the static source budget. -/
theorem tableForms_width (bus : Result) (xi : Scalar)
    (bounded : ∀ s : Fin 3, ∀ t : Fin 6, ((bus.forms[s])[t]).length ≤ 12288) (t : Fin 6) :
    (Grouped.ofForm ((tableForms bus xi)[t])).width ≤ 81921 := by
  have width := grouped_width_le ((tableForms bus xi)[t])
  have size := tableForms_length bus xi bounded t
  omega

end
end LeanVmSecurity.Prover.Bus
