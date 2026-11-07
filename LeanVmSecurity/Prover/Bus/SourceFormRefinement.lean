/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.FormDegreeRefinement
public import LeanVmSecurity.Prover.Bus.SourceRefinement
/-! Source-collection agreement with the retained bus table polynomials at the actual fingerprint challenges. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Arithmetization
set_option backward.isDefEq.respectTransparency false
noncomputable section
/-- The original protocol contribution of a source to a single table. -/
def ownedSourceValue (alpha : Fin 4 → E) (beta : E) (t : Fin 6) (v : Nat → E) (source : Source) : E :=
  match source with
  | .table owner _ | .count owner _ => if owner = t then Protocol.Bus.form alpha beta source v else 0
  | _ => 0
/-- Count-side coefficient specialization preserves the original protocol form on every scheduled source. -/
theorem sideSourceForm_refines (alpha : Vector Scalar 4) (beta : Scalar) (side : Fin 3)
    (source : Source) (member : source ∈ sources side) (v : Nat → Scalar) :
    (eval (sourceForm (if side.val = 2 then #[one] ++ Array.replicate 15 zero else equalityTable alpha.toArray)
      (if side.val = 2 then zero else beta) source) v).toField =
      Protocol.Bus.form (fun k => alpha.toArray[k.val]!.toField) beta.toField source (fun c => (v c).toField) := by
  by_cases counts : side.val = 2
  · simp only [sources, counts, ↓reduceIte] at member
    obtain ⟨t, _, present⟩ := List.mem_flatMap.mp member
    obtain ⟨c, _, same⟩ := List.mem_map.mp present
    cases same
    simp only [sourceForm, eval, monomial, mul_toField, add_toField, one_toField, zero_toField,
      one_mul, mul_one, add_zero, Protocol.Bus.form]
  · simp only [counts, ↓reduceIte]
    exact sourceForm_equalityTable alpha beta source v
/-- Updating one owner preserves all other table evaluations and adds exactly the owner's polynomial. -/
private theorem eval_table_update (forms : Vector (Vector Form 6) 3) (side : Fin 3)
    (owner t : Fin 6) (extra : Form) (v : Nat → Scalar) :
    (eval (((forms.set side ((forms[side]).set owner ((forms[side])[owner] ++ extra)))[side])[t]) v).toField =
      (eval ((forms[side])[t]) v).toField + if owner = t then (eval extra v).toField else 0 := by
  by_cases same : owner = t
  · subst t
    simp only [Fin.getElem_fin, Vector.getElem_set_self, eval_append, ↓reduceIte]
  · have different : owner.val ≠ t.val := fun h => same (Fin.ext h)
    simp only [Fin.getElem_fin, Vector.getElem_set_self, Vector.getElem_set, different, same,
      ↓reduceIte, add_zero]
/-- A source update preserves the complete forms of every other side. -/
theorem addSourceForm_other (forms : Vector (Vector Form 6) 3) (side other : Fin 3)
    (different : side ≠ other) (weight : Scalar) (weights : Array Scalar) (beta : Scalar) (source : Source) :
    (addSourceForm forms side weight weights beta source)[other] = forms[other] := by
  have indices : side.val ≠ other.val := fun h => different (Fin.ext h)
  cases source with
  | table t f => simp only [addSourceForm, Fin.getElem_fin, Vector.getElem_set, indices, ↓reduceIte]
  | count t c => simp only [addSourceForm, Fin.getElem_fin, Vector.getElem_set, indices, ↓reduceIte]
  | state _ | memory _ | bytecode _ => rfl
/-- One native selector-weighted source update has the retained protocol's exact contribution. -/
theorem addSourceForm_refines (forms : Vector (Vector Form 6) 3) (alpha : Vector Scalar 4)
    (beta weight : Scalar) (side other : Fin 3) (t : Fin 6) (source : Source)
    (member : source ∈ sources side) (v : Nat → Scalar) :
    (eval (((addSourceForm forms side weight
      (if side.val = 2 then #[one] ++ Array.replicate 15 zero else equalityTable alpha.toArray)
      (if side.val = 2 then zero else beta) source)[other])[t]) v).toField =
      (eval ((forms[other])[t]) v).toField + if other = side then weight.toField *
        ownedSourceValue (fun k => alpha.toArray[k.val]!.toField) beta.toField t (fun c => (v c).toField) source else 0 := by
  by_cases selected : other = side
  · subst other
    simp only [↓reduceIte]
    cases source with
    | table owner f =>
      rw [addSourceForm, eval_table_update]
      by_cases owns : owner = t
      · subst t
        simp only [↓reduceIte, eval_scale, ownedSourceValue]
        rw [sideSourceForm_refines alpha beta side (.table owner f) member v]
      · simp only [owns, ↓reduceIte, ownedSourceValue, mul_zero]
    | count owner c =>
      rw [addSourceForm, eval_table_update]
      by_cases owns : owner = t
      · subst t
        simp only [↓reduceIte, eval_scale, ownedSourceValue]
        rw [sideSourceForm_refines alpha beta side (.count owner c) member v]
      · simp only [owns, ↓reduceIte, ownedSourceValue, mul_zero]
    | state _ | memory _ | bytecode _ => simp only [addSourceForm, ownedSourceValue, mul_zero, add_zero]
  · rw [addSourceForm_other forms side other (Ne.symm selected)]
    simp only [selected, ↓reduceIte, add_zero]
/-- Every successful ordered source traversal has the retained block sum at its exact aligned offsets. -/
theorem collectSourceList_refines (prog : Semantics.Program) (input : Input prog) (point : Array Scalar)
    (prepared : Array CompStark.Sumcheck.Prepared) (alpha : Vector Scalar 4) (beta : Scalar)
    (side : Fin 3) (items : List Source) (valid : ∀ source ∈ items, source ∈ sources side)
    (initial result : SourceCollection)
    (success : items.foldlM (collectSource prog input (input.layout.busDepth prog) point prepared
      (if side.val = 2 then #[one] ++ Array.replicate 15 zero else equalityTable alpha.toArray)
      (if side.val = 2 then zero else beta) side) initial = .ok result)
    (other : Fin 3) (t : Fin 6) (v : Nat → Scalar) :
    (eval ((result.forms[other])[t]) v).toField = (eval ((initial.forms[other])[t]) v).toField +
      if other = side then Protocol.Bus.sumBlocks prog input.layout (point.toList.map BF64.WordExt3.toField)
        (ownedSourceValue (fun k => alpha.toArray[k.val]!.toField) beta.toField t (fun c => (v c).toField))
        items initial.offset else 0 := by
  induction items generalizing initial with
  | nil =>
    cases success
    simp only [Protocol.Bus.sumBlocks, ite_self, add_zero]
  | cons source rest ih =>
    rw [List.foldlM_cons] at success
    cases step : collectSource prog input (input.layout.busDepth prog) point prepared
        (if side.val = 2 then #[one] ++ Array.replicate 15 zero else equalityTable alpha.toArray)
        (if side.val = 2 then zero else beta) side initial source with
    | error reason => simp only [step, bind, Except.bind] at success; cases success
    | ok next =>
      simp only [step, bind, Except.bind] at success
      rw [ih (fun s present => valid s (List.mem_cons_of_mem _ present)) next success]
      rw [collectSource_forms prog input (input.layout.busDepth prog) point prepared _ _ side initial next source step]
      rw [addSourceForm_refines initial.forms alpha beta _ side other t source (valid source (List.mem_cons_self ..)) v]
      rw [collectSource_offset prog input (input.layout.busDepth prog) point prepared _ _ side initial next source step]
      simp only [Protocol.Bus.sumBlocks, selector_refines]
      by_cases selected : other = side
      · simp only [selected, ↓reduceIte, add_assoc]
      · simp only [selected, ↓reduceIte, add_zero]
/-- A complete actual side traversal adds precisely its retained table polynomial and leaves other sides unchanged. -/
theorem collectSide_refines (prog : Semantics.Program) (input : Input prog) (point : Array Scalar)
    (prepared : Array CompStark.Sumcheck.Prepared) (alpha : Vector Scalar 4) (beta : Scalar)
    (initial result : SourceCollection) (side other : Fin 3)
    (success : collectSide prog input (input.layout.busDepth prog) point prepared
      (equalityTable alpha.toArray) beta initial side = .ok result) (t : Fin 6) (v : Nat → Scalar) :
    (eval ((result.forms[other])[t]) v).toField = (eval ((initial.forms[other])[t]) v).toField +
      if other = side then Protocol.Bus.tableForm prog input.layout
        (fun k => alpha.toArray[k.val]!.toField) beta.toField (point.toList.map BF64.WordExt3.toField)
        side t (fun c => (v c).toField) else 0 := by
  unfold collectSide at success
  have valid : ∀ source ∈ sortedSources input.layout prog side, source ∈ sources side :=
    fun _ member => (List.mergeSort_perm _ _).mem_iff.mp member
  exact collectSourceList_refines prog input point prepared alpha beta side _ valid _ result success other t v

/-- Complete source assembly produces exactly the retained protocol's three table-form families. -/
theorem collectSources_refines (prog : Semantics.Program) (input : Input prog) (point : Array Scalar)
    (alpha : Vector Scalar 4) (beta : Scalar) (writer : Writer) (result : SourceCollection)
    (success : collectSources prog input (input.layout.busDepth prog) point
      (equalityTable alpha.toArray) beta writer = .ok result)
    (side : Fin 3) (t : Fin 6) (v : Nat → Scalar) :
    (eval ((result.forms[side])[t]) v).toField = Protocol.Bus.tableForm prog input.layout
      (fun k => alpha.toArray[k.val]!.toField) beta.toField (point.toList.map BF64.WordExt3.toField)
      side t (fun c => (v c).toField) := by
  let initial : SourceCollection := ⟨writer, Vector.replicate 3 (Vector.replicate 6 []), #[], 0⟩
  let step := collectSide prog input (input.layout.busDepth prog) point
    (point.map CompStark.Sumcheck.prepare) (equalityTable alpha.toArray) beta
  unfold collectSources at success
  rw [show List.finRange 3 = [0, 1, 2] from by decide] at success
  simp only [List.foldlM_cons, List.foldlM_nil, bind_pure] at success
  change (do
    let first ← step initial 0
    let second ← step first 1
    let third ← step second 2
    pure third) = .ok result at success
  cases firstStep : step initial 0 with
  | error reason => simp only [firstStep, bind, Except.bind] at success; cases success
  | ok first =>
    simp only [firstStep, bind, Except.bind] at success
    cases secondStep : step first 1 with
    | error reason => simp only [secondStep] at success; cases success
    | ok second =>
      simp only [secondStep] at success
      cases thirdStep : step second 2 with
      | error reason => simp only [thirdStep] at success; cases success
      | ok third =>
        simp only [thirdStep] at success
        cases success
        rw [collectSide_refines prog input point _ alpha beta second result 2 side thirdStep t v]
        rw [collectSide_refines prog input point _ alpha beta first second 1 side secondStep t v]
        rw [collectSide_refines prog input point _ alpha beta initial first 0 side firstStep t v]
        simp only [initial, Fin.getElem_fin, Vector.getElem_replicate, eval, zero_toField, zero_add]
        fin_cases side <;> norm_num [Fin.ext_iff]

/-- The actual four fingerprint challenges and writer before beta is sampled. -/
def fingerprintAlpha (writer : Writer) : Vector Scalar 4 × Writer :=
  let (a0, writer) := writer.sample
  let (a1, writer) := writer.sample
  let (a2, writer) := writer.sample
  let (a3, writer) := writer.sample
  (#v[a0, a1, a2, a3], writer)

/-- The native fingerprint loop has precisely four challenges and the same complete writer. -/
theorem fingerprintAlpha_loop (writer : Writer) :
    (forIn [:4] (writer, (#[] : Array Scalar)) fun _ state =>
      let (r, next) := state.1.sample
      pure (ForInStep.yield (next, state.2.push r))) =
        (Except.ok ((fingerprintAlpha writer).2, (fingerprintAlpha writer).1.toArray) : Except String _) := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, List.forIn_pure_yield_eq_foldl]
  rfl

/-- The native bus prover's private source forms are the retained protocol's table forms at its actual challenges. -/
theorem prove_forms_refines (prog : Semantics.Program) (input : Input prog) (writer : Writer)
    (bus : Result) (finalWriter : Writer) (success : prove prog input writer = .ok (bus, finalWriter))
    (side : Fin 3) (t : Fin 6) (v : Nat → Scalar) :
    let alpha := (fingerprintAlpha writer).1
    let beta := (fingerprintAlpha writer).2.sample.1
    (eval ((bus.forms[side])[t]) v).toField = Protocol.Bus.tableForm prog input.layout
      (fun k => alpha.toArray[k.val]!.toField) beta.toField (bus.gkr.point.toList.map BF64.WordExt3.toField)
      side t (fun c => (v c).toField) := by
  simp only [prove] at success
  rw [fingerprintAlpha_loop] at success
  simp only [bind, Except.bind] at success
  split at success
  · cases success
  · split at success
    · cases success
    · rename_i collection collected
      simp only [pure, Except.pure] at success
      cases success
      simp only [Fin.getElem_fin, Vector.getElem_map, normalize_refines]
      rw [nativeBusDepth] at collected
      exact collectSources_refines prog input _ (fingerprintAlpha writer).1
        (fingerprintAlpha writer).2.sample.1 _ collection collected side t v

end
end LeanVmSecurity.Prover.Bus
