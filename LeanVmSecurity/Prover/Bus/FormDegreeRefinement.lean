/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.GroupedRefinement
/-! Syntactic quadratic bounds for the compiled AIR and bus source forms. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Arithmetization
noncomputable section
/-- A sparse form's monomials respect a fixed syntactic degree bound. -/
def Form.DegreeLE (form : Form) (bound : Nat) : Prop :=
  ∀ term ∈ form, term.2.length ≤ bound
/-- Scalar weighting preserves every monomial's degree. -/
theorem scale_degree (weight : Scalar) (form : Form) (bound : Nat)
    (bounded : form.DegreeLE bound) : (scale weight form).DegreeLE bound := by
  intro term member
  unfold scale at member
  obtain ⟨⟨coefficient, columns⟩, belongs, same⟩ := List.mem_map.mp member
  cases same
  exact bounded (coefficient, columns) belongs
/-- Sparse distribution adds the two monomial-degree bounds. -/
theorem multiply_degree (a b : Form) (na nb : Nat)
    (ha : a.DegreeLE na) (hb : b.DegreeLE nb) : (multiply a b).DegreeLE (na + nb) := by
  intro term member
  unfold multiply at member
  obtain ⟨⟨x, xs⟩, hl, image⟩ := List.mem_flatMap.mp member
  dsimp only at image
  obtain ⟨⟨y, ys⟩, hr, same⟩ := List.mem_map.mp image
  cases same
  simp only [List.length_append]
  exact Nat.add_le_add (ha (x, xs) hl) (hb (y, ys) hr)
/-- Expression compilation preserves the AIR syntax's degree bound monomial by monomial. -/
theorem compile_degree (e : Expression K) : (compile e).DegreeLE e.degreeBound := by
  induction e with
  | var x =>
    intro term member
    simp only [compile, List.mem_singleton] at member
    subst term
    exact Nat.le_refl 1
  | const k =>
    intro term member
    simp only [compile, List.mem_singleton] at member
    subst term
    exact Nat.le_refl 0
  | add a b ha hb =>
    intro term member
    rcases List.mem_append.mp member with left | right
    · exact (ha term left).trans (Nat.le_max_left _ _)
    · exact (hb term right).trans (Nat.le_max_right _ _)
  | mul a b ha hb => exact multiply_degree _ _ _ _ ha hb
/-- Merging coefficients never introduces a new monomial. -/
theorem insertTerm_degree (weight : Scalar) (columns : List Nat) (form : Form) (bound : Nat)
    (hc : columns.length ≤ bound) (bounded : form.DegreeLE bound) :
    (insertTerm weight columns form).DegreeLE bound := by
  induction form with
  | nil =>
    intro term member
    simp only [insertTerm, List.mem_singleton] at member
    subst term
    exact hc
  | cons term rest ih =>
    rcases term with ⟨coefficient, indices⟩
    have tail : Form.DegreeLE rest bound := fun t member => bounded t (List.mem_cons_of_mem _ member)
    have head := bounded (coefficient, indices) (List.mem_cons_self ..)
    intro t member
    simp only [insertTerm] at member
    split_ifs at member
    · rcases List.mem_cons.mp member with same | member
      · subst t; exact head
      · exact tail t member
    · rcases List.mem_cons.mp member with same | member
      · subst t; exact head
      · exact ih tail t member
/-- Normalization preserves the complete syntactic degree bound. -/
theorem normalize_degree (form : Form) (bound : Nat) (bounded : form.DegreeLE bound) :
    (normalize form).DegreeLE bound := by
  induction form with
  | nil => intro term member; cases member
  | cons term rest ih =>
    have tail := ih (fun t member => bounded t (List.mem_cons_of_mem _ member))
    simp only [normalize, List.foldr_cons]
    split
    · exact tail
    · exact insertTerm_degree _ _ _ _ (bounded term (List.mem_cons_self ..)) tail
/-- Every table-owned source drawn from the real bus schedule is quadratic. -/
theorem sourceForm_quadratic (weights : Array Scalar) (beta : Scalar) (side : Fin 3)
    (source : Source) (member : source ∈ sources side) :
    (sourceForm weights beta source).DegreeLE 2 := by
  cases source with
  | state _ | memory _ | bytecode _ => intro term member; cases member
  | count t c =>
    intro term member
    simp only [sourceForm, List.mem_singleton] at member
    subst term
    exact Nat.le_succ 1
  | table t f =>
    have valid := Protocol.Bus.source_valid side (.table t f) member
    intro term member
    rcases List.mem_append.mp member with constant | message
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at constant
      rcases constant with rfl | rfl <;> exact Nat.zero_le _
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp message
      exact scale_degree _ _ 2 (fun term ht =>
        (compile_degree _ term ht).trans (Protocol.Bus.flush_degree t f valid i)) term hi
/-- Constraint and bus batching preserves quadratic sparse forms. -/
theorem tableForms_quadratic (bus : Result) (xi : Scalar)
    (bounded : ∀ s : Fin 3, ∀ t : Fin 6, ((bus.forms[s])[t]).DegreeLE 2) (t : Fin 6) :
    ((tableForms bus xi)[t]).DegreeLE 2 := by
  simp only [tableForms, Fin.getElem_fin, Vector.getElem_ofFn]
  apply normalize_degree
  intro term member
  rcases List.mem_append.mp member with air | busTerm
  · obtain ⟨⟨e, i⟩, member, ht⟩ := List.mem_flatMap.mp air
    have constraint : e ∈ (opcodeOperations (tableOpcode t)).constraints :=
      List.fst_mem_of_mem_zipIdx member
    exact scale_degree _ _ 2 (fun term ht =>
      (compile_degree _ term ht).trans (constraint_expression_degree t e constraint)) term ht
  · obtain ⟨s, _, hs⟩ := List.mem_flatMap.mp busTerm
    exact scale_degree _ _ 2 (bounded s t) term hs
/-- Ordered successful source traversal preserves any invariant respected by each successful step. -/
private theorem sourceFold_preserves {α σ : Type} (xs : List α) (f : σ → α → Except String σ)
    (P : σ → Prop) (initial result : σ) (start : P initial)
    (transition : ∀ a ∈ xs, ∀ before after, P before → f before a = .ok after → P after)
    (success : xs.foldlM f initial = .ok result) : P result := by
  induction xs generalizing initial with
  | nil => cases success; exact start
  | cons a xs ih =>
    rw [List.foldlM_cons] at success
    cases step : f initial a with
    | error reason => simp only [step, bind, Except.bind] at success; cases success
    | ok next =>
      simp only [step, bind, Except.bind] at success
      exact ih next (transition a (List.mem_cons_self ..) initial next start step)
        (fun b member before after => transition b (List.mem_cons_of_mem _ member) before after) success

/-- Every side/table entry of a source-collection state is quadratic. -/
def SourceCollection.Quadratic (state : SourceCollection) : Prop :=
  ∀ side : Fin 3, ∀ t : Fin 6, ((state.forms[side])[t]).DegreeLE 2

/-- Appending one bounded contribution preserves the full side/table degree invariant. -/
private theorem forms_update_quadratic (forms : Vector (Vector Form 6) 3)
    (bounded : ∀ side : Fin 3, ∀ t : Fin 6, ((forms[side])[t]).DegreeLE 2)
    (side : Fin 3) (t : Fin 6) (extra : Form) (he : extra.DegreeLE 2) :
    ∀ s : Fin 3, ∀ u : Fin 6,
      (((forms.set side ((forms[side]).set t ((forms[side])[t] ++ extra)))[s])[u]).DegreeLE 2 := by
  intro s u
  by_cases hs : side.val = s.val
  · have same : s = side := Fin.ext hs.symm
    subst s
    by_cases ht : t.val = u.val
    · have same : u = t := Fin.ext ht.symm
      subst u
      simp only [Fin.getElem_fin, Vector.getElem_set_self]
      intro term member
      rcases List.mem_append.mp member with old | added
      · exact bounded side t term old
      · exact he term added
    · simpa only [Fin.getElem_fin, Vector.getElem_set, ht, ↓reduceIte] using bounded side u
  · simpa only [Fin.getElem_fin, Vector.getElem_set, hs, ↓reduceIte] using bounded s u

/-- An actual scheduled table source preserves the complete quadratic form invariant. -/
theorem addSourceForm_quadratic (forms : Vector (Vector Form 6) 3)
    (bounded : ∀ side : Fin 3, ∀ t : Fin 6, ((forms[side])[t]).DegreeLE 2)
    (side : Fin 3) (weight : Scalar) (weights : Array Scalar) (beta : Scalar)
    (source : Source) (member : source ∈ sources side) :
    ∀ s : Fin 3, ∀ t : Fin 6, (((addSourceForm forms side weight weights beta source)[s])[t]).DegreeLE 2 := by
  have degree := scale_degree weight (sourceForm weights beta source) 2
    (sourceForm_quadratic weights beta side source member)
  cases source with
  | table t f => exact forms_update_quadratic forms bounded side t _ degree
  | count t c => exact forms_update_quadratic forms bounded side t _ degree
  | state _ | memory _ | bytecode _ => exact bounded

/-- Successful boundary-opening effects leave exactly the source's pure form update. -/
theorem collectSource_forms (prog : Semantics.Program) (input : Input prog) (depth : Nat) (point : Array Scalar)
    (prepared : Array CompStark.Sumcheck.Prepared) (weights : Array Scalar) (beta : Scalar)
    (side : Fin 3) (initial result : SourceCollection) (source : Source)
    (success : collectSource prog input depth point prepared weights beta side initial source = .ok result) :
    result.forms = addSourceForm initial.forms side
      (selector depth (source.height input.layout prog) initial.offset point) weights beta source := by
  simp only [collectSource, bind, Except.bind] at success
  split at success
  · cases success
  · simp only [pure, Except.pure] at success
    cases success
    rfl

/-- Successful boundary-opening effects advance the aligned source offset exactly once. -/
theorem collectSource_offset (prog : Semantics.Program) (input : Input prog) (depth : Nat) (point : Array Scalar)
    (prepared : Array CompStark.Sumcheck.Prepared) (weights : Array Scalar) (beta : Scalar)
    (side : Fin 3) (initial result : SourceCollection) (source : Source)
    (success : collectSource prog input depth point prepared weights beta side initial source = .ok result) :
    result.offset = initial.offset + 2 ^ source.height input.layout prog := by
  simp only [collectSource, bind, Except.bind] at success
  split at success
  · cases success
  · simp only [pure, Except.pure] at success
    cases success
    rfl

/-- Every successful native source step preserves quadratic forms without an opening premise. -/
theorem collectSource_quadratic (prog : Semantics.Program) (input : Input prog) (depth : Nat) (point : Array Scalar)
    (prepared : Array CompStark.Sumcheck.Prepared) (weights : Array Scalar) (beta : Scalar)
    (side : Fin 3) (initial result : SourceCollection) (source : Source)
    (bounded : initial.Quadratic) (member : source ∈ sources side)
    (success : collectSource prog input depth point prepared weights beta side initial source = .ok result) :
    result.Quadratic := by
  unfold SourceCollection.Quadratic
  rw [collectSource_forms prog input depth point prepared weights beta side initial result source success]
  exact addSourceForm_quadratic initial.forms bounded side _ weights beta source member

/-- The real sorted source schedule preserves quadratic forms across one side. -/
theorem collectSide_quadratic (prog : Semantics.Program) (input : Input prog) (depth : Nat) (point : Array Scalar)
    (prepared : Array CompStark.Sumcheck.Prepared) (weights : Array Scalar) (beta : Scalar)
    (initial result : SourceCollection) (side : Fin 3) (bounded : initial.Quadratic)
    (success : collectSide prog input depth point prepared weights beta initial side = .ok result) :
    result.Quadratic := by
  unfold collectSide at success
  have reset : ({initial with offset := 0} : SourceCollection).Quadratic := bounded
  refine sourceFold_preserves _ _ SourceCollection.Quadratic _ _ reset ?_ success
  intro source member before after bounded step
  apply collectSource_quadratic prog input depth point prepared _ _ side before after source bounded ?_ step
  exact (List.mergeSort_perm _ _).mem_iff.mp member

/-- All successful native source collection returns quadratic forms on every side and table. -/
theorem collectSources_quadratic (prog : Semantics.Program) (input : Input prog) (depth : Nat) (point : Array Scalar)
    (weights : Array Scalar) (beta : Scalar) (writer : Writer) (result : SourceCollection)
    (success : collectSources prog input depth point weights beta writer = .ok result) : result.Quadratic := by
  unfold collectSources at success
  apply sourceFold_preserves _ _ SourceCollection.Quadratic _ _ ?_ ?_ success
  · intro side t term member
    simp only [Fin.getElem_fin, Vector.getElem_replicate] at member
    cases member
  · intro side _ before after bounded step
    exact collectSide_quadratic prog input depth point _ weights beta before after side bounded step

/-- The actual successful bus prover discharges the quadratic-degree invariant of all its private forms. -/
theorem prove_forms_quadratic (prog : Semantics.Program) (input : Input prog) (writer : Writer)
    (bus : Result) (finalWriter : Writer) (success : prove prog input writer = .ok (bus, finalWriter)) :
    ∀ side : Fin 3, ∀ t : Fin 6, ((bus.forms[side])[t]).DegreeLE 2 := by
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
        have bounded := collectSources_quadratic _ _ _ _ _ _ _ _ collected
        intro side t
        simp only [Fin.getElem_fin, Vector.getElem_map]
        exact normalize_degree _ _ (bounded side t)

/-- Every actual xi-batched table form is quadratic, with no assumed bus-form degree premise. -/
theorem prove_tableForms_quadratic (prog : Semantics.Program) (input : Input prog) (writer : Writer)
    (bus : Result) (finalWriter : Writer) (success : prove prog input writer = .ok (bus, finalWriter))
    (xi : Scalar) (t : Fin 6) : ((tableForms bus xi)[t]).DegreeLE 2 :=
  tableForms_quadratic bus xi (prove_forms_quadratic prog input writer bus finalWriter success) t


/-- Actual native table factoring produces affine columns throughout every later restriction. -/
theorem prove_tableFactors_linear (prog : Semantics.Program) (input : Input prog) (writer : Writer)
    (bus : Result) (finalWriter : Writer) (success : prove prog input writer = .ok (bus, finalWriter))
    (xi : Scalar) (t : Fin 6) :
    LinearForm (Grouped.ofForm ((tableForms bus xi)[t])).linear ∧
      ∀ group ∈ (Grouped.ofForm ((tableForms bus xi)[t])).groups.toList, LinearForm group.2 :=
  Grouped.ofForm_linear _ (prove_tableForms_quadratic prog input writer bus finalWriter success xi t)

end
end LeanVmSecurity.Prover.Bus
