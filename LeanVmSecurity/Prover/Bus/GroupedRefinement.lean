/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.Honest

/-! Polynomial interpretation of the compact shared-column factors. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
noncomputable section

/-- Removing a chosen monomial factor preserves its value after multiplying that factor back. -/
theorem monomial_erase (v : Nat → Scalar) (columns : List Nat) (c : Nat) (hc : c ∈ columns) :
    (monomial v columns).toField = (v c).toField * (monomial v (columns.erase c)).toField := by
  induction columns with
  | nil => cases hc
  | cons head tail ih =>
    by_cases he : head = c
    · subst head
      simp only [List.erase_cons_head, monomial, mul_toField]
    · have ht : c ∈ tail := (List.mem_cons.mp hc).resolve_left (Ne.symm he)
      simp only [List.erase_cons_tail (a := c) (b := head) (by simpa only [beq_iff_eq] using he), monomial, mul_toField]
      rw [ih ht]
      ring

/-- The shared factor is always one of the monomial's own columns. -/
theorem sharedColumn_mem (source : Form) (head : Nat) (tail : List Nat) :
    sharedColumn source head tail ∈ head :: tail := by
  induction tail generalizing head with
  | nil => exact List.mem_cons_self ..
  | cons candidate rest ih =>
    simp only [sharedColumn, List.foldl_cons]
    split_ifs
    · exact List.mem_cons_of_mem head (ih candidate)
    · rcases List.mem_cons.mp (ih head) with he | ht
      · exact List.mem_cons.mpr (Or.inl he)
      · exact List.mem_cons_of_mem head (List.mem_cons_of_mem candidate ht)

/-- Interpret a list of shared-column product groups in the specification field. -/
def groupValue (groups : List (Nat × Form)) (v : Nat → Scalar) : E :=
  (groups.map fun (left, right) => (v left).toField * (eval right v).toField).sum

/-- Inserting a right factor adds exactly its original weighted product. -/
theorem insertGroup_refines (left : Nat) (term : Term) (groups : List (Nat × Form)) (v : Nat → Scalar) :
    groupValue (insertGroup left term groups) v =
      (v left).toField * term.1.toField * (monomial v term.2).toField + groupValue groups v := by
  induction groups with
  | nil =>
    simp only [insertGroup, groupValue, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, eval, add_toField, mul_toField, zero_toField, add_zero]
    ring
  | cons group rest ih =>
    rcases group with ⟨column, right⟩
    by_cases he : left = column
    · subst column
      simp only [insertGroup, ↓reduceIte, groupValue, List.map_cons, List.sum_cons,
        eval, add_toField, mul_toField]
      ring
    · simp only [insertGroup, he, ↓reduceIte, groupValue, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      ring

/-- Factoring an arbitrary term list preserves its original polynomial value. -/
theorem groupForms_partition (source terms : Form) (v : Nat → Scalar) :
    (eval (terms.filter (fun term => term.2.length ≤ 1)) v).toField +
      groupValue (terms.foldr (fun (weight, columns) groups =>
        match columns with
        | [] | [_] => groups
        | head :: second :: tail =>
          let left := sharedColumn source head (second :: tail)
          insertGroup left (weight, columns.erase left) groups) []) v = (eval terms v).toField := by
  induction terms with
  | nil => simp only [List.filter_nil, List.foldr_nil, eval, groupValue,
      List.map_nil, List.sum_nil, zero_toField, add_zero]
  | cons term terms ih =>
    rcases term with ⟨weight, columns⟩
    cases columns with
    | nil =>
      simp only [List.filter_cons, List.length_nil, Nat.zero_le, decide_true, ↓reduceIte,
        List.foldr_cons, eval, add_toField, mul_toField]
      rw [add_assoc, ih]
    | cons head tail =>
      cases tail with
      | nil =>
        simp only [List.filter_cons, List.length_cons, List.length_nil, Nat.reduceAdd,
          Nat.le_refl, decide_true, ↓reduceIte, List.foldr_cons, eval, add_toField, mul_toField]
        rw [add_assoc, ih]
      | cons second tail =>
        simp only [List.filter_cons, List.length_cons, Nat.add_one_le_iff,
          Nat.lt_one_iff, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
          decide_false, Bool.false_eq_true, ↓reduceIte, List.foldr_cons,
          insertGroup_refines, eval, add_toField, mul_toField]
        rw [monomial_erase v (head :: second :: tail)
          (sharedColumn source head (second :: tail)) (sharedColumn_mem ..)]
        linear_combination ih

/-- Normalizing the right factors preserves the shared-column interpretation. -/
theorem Grouped.ofForm_refines (source : Form) (v : Nat → Scalar) :
    (eval (Grouped.ofForm source).linear v).toField +
      groupValue (Grouped.ofForm source).groups.toList v = (eval source v).toField := by
  have hn : groupValue ((groupForms source).map fun (left, right) => (left, normalize right)) v =
      groupValue (groupForms source) v := by
    simp only [groupValue, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨left, right⟩ _
    change (v left).toField * (eval (normalize right) v).toField = _
    rw [normalize_refines]
  simp only [Grouped.ofForm, Array.toList_map]
  rw [hn]
  exact groupForms_partition source source v

/-- A sparse form with no products is affine under every column restriction. -/
def LinearForm (form : Form) : Prop := ∀ term ∈ form, term.2.length ≤ 1

/-- Combining coefficients leaves the monomial degree unchanged. -/
theorem insertTerm_linear (weight : Scalar) (columns : List Nat) (terms : Form)
    (hc : columns.length ≤ 1) (ht : LinearForm terms) :
    LinearForm (insertTerm weight columns terms) := by
  induction terms with
  | nil =>
    intro term hm
    simp only [insertTerm, List.mem_singleton] at hm
    subst term
    exact hc
  | cons term terms ih =>
    rcases term with ⟨other, indices⟩
    have hr : LinearForm terms := fun t hm => ht t (List.mem_cons_of_mem _ hm)
    have hh := ht (other, indices) (List.mem_cons_self ..)
    intro t hm
    simp only [insertTerm] at hm
    split_ifs at hm
    · rcases List.mem_cons.mp hm with he | he
      · subst t; exact hh
      · exact hr t he
    · rcases List.mem_cons.mp hm with he | he
      · subst t; exact hh
      · exact ih hr t he

/-- Normalization preserves affine forms. -/
theorem normalize_linear (form : Form) (h : LinearForm form) : LinearForm (normalize form) := by
  induction form with
  | nil => intro term ht; cases ht
  | cons term rest ih =>
    have hr := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp only [normalize, List.foldr_cons]
    split
    · exact hr
    · exact insertTerm_linear _ _ _ (h term (List.mem_cons_self ..)) hr

/-- Adding a linear right factor preserves every shared-column group's degree bound. -/
theorem insertGroup_linear (left : Nat) (term : Term) (groups : List (Nat × Form))
    (hc : term.2.length ≤ 1) (hg : ∀ group ∈ groups, LinearForm group.2) :
    ∀ group ∈ insertGroup left term groups, LinearForm group.2 := by
  induction groups with
  | nil =>
    intro group hm t ht
    simp only [insertGroup, List.mem_singleton] at hm
    subst group
    simp only [List.mem_singleton] at ht
    subst t
    exact hc
  | cons group rest ih =>
    rcases group with ⟨column, right⟩
    have hr : ∀ g ∈ rest, LinearForm g.2 := fun g hm => hg g (List.mem_cons_of_mem _ hm)
    have hh := hg (column, right) (List.mem_cons_self ..)
    intro g hm
    simp only [insertGroup] at hm
    split_ifs at hm
    · rcases List.mem_cons.mp hm with he | he
      · subst g
        intro t ht
        rcases List.mem_cons.mp ht with ht | ht
        · subst t; exact hc
        · exact hh t ht
      · exact hr g he
    · rcases List.mem_cons.mp hm with he | he
      · subst g; exact hh
      · exact ih hr g he

/-- Factoring a quadratic source leaves only linear right factors. -/
theorem groupForms_linear (source : Form) (h : ∀ term ∈ source, term.2.length ≤ 2) :
    ∀ group ∈ groupForms source, LinearForm group.2 := by
  have aux (terms : Form) (ht : ∀ term ∈ terms, term.2.length ≤ 2) :
      ∀ group ∈ terms.foldr (fun (weight, columns) groups =>
        match columns with
        | [] | [_] => groups
        | head :: second :: tail =>
          let left := sharedColumn source head (second :: tail)
          insertGroup left (weight, columns.erase left) groups) [], LinearForm group.2 := by
    induction terms with
    | nil => intro group hm; cases hm
    | cons term terms ih =>
      rcases term with ⟨weight, columns⟩
      have hr := ih (fun t hm => ht t (List.mem_cons_of_mem _ hm))
      have hc := ht (weight, columns) (List.mem_cons_self ..)
      simp only [List.foldr_cons]
      cases columns with
      | nil => exact hr
      | cons head tail =>
        cases tail with
        | nil => exact hr
        | cons second tail =>
          apply insertGroup_linear _ _ _ ?_ hr
          have he := List.length_erase_of_mem (sharedColumn_mem source head (second :: tail))
          dsimp only at hc ⊢
          rw [he]
          omega
  exact aux source h

/-- Every stored right factor and the separate linear part are affine. -/
theorem Grouped.ofForm_linear (source : Form) (h : ∀ term ∈ source, term.2.length ≤ 2) :
    LinearForm (Grouped.ofForm source).linear ∧
      ∀ group ∈ (Grouped.ofForm source).groups.toList, LinearForm group.2 := by
  constructor
  · intro term hm
    exact of_decide_eq_true (List.mem_filter.mp hm).2
  · intro group hm
    simp only [Grouped.ofForm, Array.toList_map, List.mem_map] at hm
    obtain ⟨⟨left, right⟩, hr, rfl⟩ := hm
    exact normalize_linear right (groupForms_linear source h (left, right) hr)

/-- Evaluating any affine form commutes with restriction of its logical columns. -/
theorem eval_linear_interpolate (form : Form) (h : LinearForm form)
    (lo hi : Nat → Scalar) (r : Scalar) :
    (eval form (fun c => interpolate (lo c) (hi c) r)).toField =
      (1 - r.toField) * (eval form lo).toField + r.toField * (eval form hi).toField := by
  induction form with
  | nil => simp only [eval, zero_toField, mul_zero, add_zero]
  | cons term rest ih =>
    rcases term with ⟨weight, columns⟩
    have hr := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have hc := h (weight, columns) (List.mem_cons_self ..)
    cases columns with
    | nil =>
      simp only [eval, monomial, add_toField, mul_toField, one_toField, mul_one, hr]
      ring
    | cons c cs =>
      have he : cs = [] := by simpa only [List.length_cons, Nat.add_one_le_iff,
        Nat.lt_one_iff, List.length_eq_zero_iff] using hc
      subst cs
      simp only [eval, monomial, add_toField, mul_toField, one_toField, mul_one,
        interpolate_toField, hr]
      ring

/-- Logical factor columns at an arbitrary assignment of the original logical columns. -/
def Grouped.expand (form : Grouped) (v : Nat → Scalar) : Array Scalar :=
  Array.ofFn fun c : Fin form.width =>
    if c.val = 0 then eval form.linear v
    else
      let group := form.groups[(c.val - 1) / 2]!
      if (c.val - 1) % 2 = 0 then v group.1 else eval group.2 v

/-- Mixed base-field joining gives exactly the logical factor columns. -/
theorem Grouped.join_refines (form : Grouped) (rows : Array (Array BF64.Word)) :
    form.join rows = rows.map (fun row => form.expand (fun c => base row[c]!)) := by
  apply Array.ext
  · simp only [Grouped.join, Array.size_map]
  · intro i hi hj
    simp only [Grouped.join, Array.getElem_map, Grouped.expand]
    apply Array.ext
    · simp only [Array.size_ofFn]
    · intro c hc hd
      simp only [Array.getElem_ofFn]
      by_cases hz : c = 0
      · simp only [hz, ↓reduceIte, evalPreparedBase_eq]
        exact BF64.WordExt3.toField_injective (evalBase_refines ..)
      · have hg : (c - 1) / 2 < form.groups.size := by
          simp only [Array.size_ofFn, Grouped.width] at hc
          omega
        have hm : (c - 1) / 2 < (form.groups.map
            (fun x => (x.1, x.2.map (prepareBaseTerm rows.size)))).size := by
          simpa only [Array.size_map] using hg
        simp only [hz, ↓reduceIte, getElem!_pos (form.groups.map (fun x => (x.1, x.2.map (prepareBaseTerm rows.size)))) ((c - 1) / 2) hm,
          getElem!_pos form.groups ((c - 1) / 2) hg, Array.getElem_map]
        split_ifs
        · rfl
        · rw [evalPreparedBase_eq]
          exact BF64.WordExt3.toField_injective (evalBase_refines ..)

/-- The factor-column width is independent of the logical row assignment. -/
@[simp] theorem Grouped.expand_size (form : Grouped) (v : Nat → Scalar) :
    (form.expand v).size = form.width := Array.size_ofFn

/-- Reading a factor column recovers its defining logical form. -/
theorem Grouped.expand_get (form : Grouped) (v : Nat → Scalar) (c : Fin form.width) :
    (form.expand v)[c.val]! =
      if c.val = 0 then eval form.linear v
      else if (c.val - 1) % 2 = 0 then v form.groups[(c.val - 1) / 2]!.1
      else eval form.groups[(c.val - 1) / 2]!.2 v := by
  rw [getElem!_pos (form.expand v) c.val (by simpa only [Grouped.expand_size] using c.isLt)]
  exact Array.getElem_ofFn ..

/-- Each individual factor column commutes with an affine logical restriction. -/
theorem Grouped.expand_interpolate (form : Grouped)
    (h : LinearForm form.linear ∧ ∀ group ∈ form.groups.toList, LinearForm group.2)
    (lo hi : Nat → Scalar) (r : Scalar) (c : Fin form.width) :
    (form.expand (fun i => interpolate (lo i) (hi i) r))[c.val]!.toField =
      (interpolate (form.expand lo)[c.val]! (form.expand hi)[c.val]! r).toField := by
  have hg (hc : c.val ≠ 0) : (c.val - 1) / 2 < form.groups.size := by
    have := c.isLt
    simp only [Grouped.width] at this
    omega
  simp only [form.expand_get _ c]
  split_ifs with hz hp
  · rw [eval_linear_interpolate _ h.1, interpolate_toField]
  · rfl
  · have hm : form.groups[(c.val - 1) / 2]! ∈ form.groups.toList := by
      rw [getElem!_pos form.groups ((c.val - 1) / 2) (hg hz)]
      exact Array.getElem_mem_toList (hg hz)
    rw [eval_linear_interpolate _ (h.2 _ hm), interpolate_toField]

/-- A high-variable fold maintains the factor-column interpretation at every coordinate. -/
theorem Grouped.bindHigh_expand (form : Grouped)
    (h : LinearForm form.linear ∧ ∀ group ∈ form.groups.toList, LinearForm group.2)
    (rows : Array (Nat → Scalar)) (r : Scalar) :
    bindHigh (rows.map form.expand) (CompStark.Sumcheck.prepare r) =
      Array.ofFn (fun i : Fin (rows.size / 2) =>
        form.expand (fun c => interpolate (rows[i.val]! c)
          (rows[i.val + rows.size / 2]! c) r)) := by
  have hr (i : Nat) (hi : i < rows.size) :
      (rows.map form.expand)[i]! = form.expand rows[i]! := by
    rw [getElem!_pos (rows.map form.expand) i (by simpa only [Array.size_map] using hi),
      Array.getElem_map, getElem!_pos rows i hi]
  apply Array.ext
  · simp only [bindHigh, Array.size_ofFn, Array.size_map]
  · intro i hi hj
    have hlow : i < rows.size := by
      simp only [bindHigh, Array.size_ofFn, Array.size_map] at hi
      omega
    have hhigh : i + rows.size / 2 < rows.size := by
      simp only [bindHigh, Array.size_ofFn, Array.size_map] at hi
      omega
    simp only [bindHigh, Array.getElem_ofFn, Array.size_map]
    rw [hr i hlow, hr (i + rows.size / 2) hhigh]
    apply Array.ext
    · simp only [Array.size_ofFn, Grouped.expand_size]
    · intro c hc hd
      simp only [Array.getElem_ofFn]
      apply BF64.WordExt3.toField_injective
      rw [CompStark.Sumcheck.toField_interpolate]
      have he := form.expand_interpolate h rows[i]! rows[i + rows.size / 2]! r ⟨c, by
        simpa only [Array.size_ofFn, Grouped.expand_size] using hc⟩
      rw [getElem!_pos (form.expand (fun k => interpolate (rows[i]! k)
        (rows[i + rows.size / 2]! k) r)) c hd] at he
      simpa only [interpolate_toField] using he.symm

/-- Compact factor columns represent a sum of shared products and one affine column. -/
def compactValue (count : Nat) (v : Nat → E) : E :=
  v 0 + ((List.range count).map fun g => v (1 + 2 * g) * v (2 + 2 * g)).sum

/-- The compact row kernel is a fold over its product groups. -/
theorem groupRow_as_fold (count : Nat) (lo hi : Array Scalar) :
    groupRow count lo hi =
      (List.range count).foldl (fun (p : Scalar × Scalar × Scalar) g =>
        let left := 1 + 2 * g
        let right := left + 1
        (add p.1 (mul lo[left]! lo[right]!),
          add p.2.1 (mul hi[left]! hi[right]!),
          add p.2.2 (mul (add lo[left]! hi[left]!) (add lo[right]! hi[right]!))))
        (lo[0]!, hi[0]!, zero) := by
  simp only [groupRow, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, ← List.range_eq_range']

/-- Compact endpoint reconstruction evaluates the exact quadratic restriction. -/
theorem groupRow_evaluate (count : Nat) (lo hi : Array Scalar) (r : Scalar) :
    let p := groupRow count lo hi
    p.1.toField + (p.1.toField + p.2.1.toField + p.2.2.toField) * r.toField +
      p.2.2.toField * r.toField ^ 2 =
        compactValue count (fun c => (interpolate lo[c]! hi[c]! r).toField) := by
  rw [groupRow_as_fold]
  dsimp only
  let f := fun (p : Scalar × Scalar × Scalar) =>
    p.1.toField + (p.1.toField + p.2.1.toField + p.2.2.toField) * r.toField +
      p.2.2.toField * r.toField ^ 2
  let term := fun g =>
    (interpolate lo[1 + 2 * g]! hi[1 + 2 * g]! r).toField *
      (interpolate lo[2 + 2 * g]! hi[2 + 2 * g]! r).toField
  have hom := List.foldl_hom f
    (l := List.range count) (init := (lo[0]!, hi[0]!, zero))
    (g₁ := fun p g =>
      let left := 1 + 2 * g
      let right := left + 1
      (add p.1 (mul lo[left]! lo[right]!),
        add p.2.1 (mul hi[left]! hi[right]!),
        add p.2.2 (mul (add lo[left]! hi[left]!) (add lo[right]! hi[right]!))))
    (g₂ := fun total g => total + term g) ?_
  · have hz : f (lo[0]!, hi[0]!, zero) = (interpolate lo[0]! hi[0]! r).toField := by
      simp only [f, zero_toField, add_zero, zero_mul, interpolate_toField]
      rw [CharTwo.sub_eq_add]
      ring
    have accum (indices : List Nat) (initial : E) :
        indices.foldl (fun total g => total + term g) initial =
          initial + (indices.map term).sum := by
      induction indices generalizing initial with
      | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
      | cons g rest ih =>
        simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]
    rw [accum, hz] at hom
    exact hom.symm
  · intro p g
    simp only [f, term, add_toField, mul_toField, interpolate_toField]
    have he : 1 + 2 * g + 1 = 2 + 2 * g := by omega
    rw [he, CharTwo.sub_eq_add]
    ring_nf
    simp only [CharTwo.two_eq_zero, mul_zero, add_zero]

/-- The compact table round accumulates the weighted row coefficients. -/
theorem Grouped.round_as_fold (form : Grouped) (rows : Array (Array Scalar)) (equality : Array Scalar) :
    form.round rows equality =
      let coefficients := (List.range (rows.size / 2)).foldl (fun (p : Scalar × Scalar × Scalar) i =>
        let row := groupRow form.groups.size rows[i]! rows[i + rows.size / 2]!
        (add p.1 (mul equality[i]! row.1),
          add p.2.1 (mul equality[i]! (add (add row.1 row.2.1) row.2.2)),
          add p.2.2 (mul equality[i]! row.2.2))) (zero, zero, zero)
      #v[coefficients.1, coefficients.2.1, coefficients.2.2] := by
  simp only [Grouped.round, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, ← List.range_eq_range']

/-- Compact table messages evaluate to the weighted quadratic summand at every round point. -/
theorem Grouped.round_evaluate (form : Grouped) (rows : Array (Array Scalar))
    (equality : Array Scalar) (r : Scalar) :
    (form.round rows equality)[0].toField +
        (form.round rows equality)[1].toField * r.toField +
        (form.round rows equality)[2].toField * r.toField ^ 2 =
      ((List.range (rows.size / 2)).map fun i =>
        equality[i]!.toField * compactValue form.groups.size (fun c =>
          (interpolate (rows[i]!)[c]! (rows[i + rows.size / 2]!)[c]! r).toField)).sum := by
  rw [Grouped.round_as_fold]
  simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
    List.getElem_cons_succ]
  let f := fun (p : Scalar × Scalar × Scalar) =>
    p.1.toField + p.2.1.toField * r.toField + p.2.2.toField * r.toField ^ 2
  have hom := List.foldl_hom f
    (l := List.range (rows.size / 2)) (init := (zero, zero, zero))
    (g₁ := fun p i =>
      let row := groupRow form.groups.size rows[i]! rows[i + rows.size / 2]!
      (add p.1 (mul equality[i]! row.1),
        add p.2.1 (mul equality[i]! (add (add row.1 row.2.1) row.2.2)),
        add p.2.2 (mul equality[i]! row.2.2)))
    (g₂ := fun total i => total + equality[i]!.toField *
      compactValue form.groups.size (fun c =>
        (interpolate (rows[i]!)[c]! (rows[i + rows.size / 2]!)[c]! r).toField)) ?_
  · have hz : f (zero, zero, zero) = 0 := by
      simp only [f, zero_toField, zero_mul, add_zero]
    simpa only [List.sum_eq_foldl, List.foldl_map, hz] using hom.symm
  · intro p i
    rw [← groupRow_evaluate]
    simp only [f, add_toField, mul_toField]
    ring

/-- The leading compact column is the source form's linear part. -/
theorem Grouped.expand_zero (form : Grouped) (v : Nat → Scalar) :
    (form.expand v)[0]! = eval form.linear v := by
  have h : 0 < form.width := by simp only [Grouped.width]; omega
  simpa only [Nat.zero_eq, ↓reduceIte] using form.expand_get v ⟨0, h⟩

/-- A product group's left compact column is its selected logical column. -/
theorem Grouped.expand_left (form : Grouped) (v : Nat → Scalar) (g : Fin form.groups.size) :
    (form.expand v)[1 + 2 * g.val]! = v form.groups[g.val]!.1 := by
  have hw : 1 + 2 * g.val < form.width := by
    simp only [Grouped.width]; have := g.isLt; omega
  have he : 1 + 2 * g.val ≠ 0 := by omega
  have hdiv : (1 + 2 * g.val - 1) / 2 = g.val := by omega
  have hmod : (1 + 2 * g.val - 1) % 2 = 0 := by omega
  simpa only [he, hdiv, hmod, ↓reduceIte] using form.expand_get v ⟨1 + 2 * g.val, hw⟩

/-- A product group's right compact column is its compiled linear factor. -/
theorem Grouped.expand_right (form : Grouped) (v : Nat → Scalar) (g : Fin form.groups.size) :
    (form.expand v)[2 + 2 * g.val]! = eval form.groups[g.val]!.2 v := by
  have hw : 2 + 2 * g.val < form.width := by
    simp only [Grouped.width]; have := g.isLt; omega
  have he : 2 + 2 * g.val ≠ 0 := by omega
  have hdiv : (2 + 2 * g.val - 1) / 2 = g.val := by omega
  have hmod : (2 + 2 * g.val - 1) % 2 ≠ 0 := by omega
  simpa only [he, hdiv, hmod, ↓reduceIte] using form.expand_get v ⟨2 + 2 * g.val, hw⟩

/-- Array-indexed product groups have exactly the list interpretation used by sparse factoring. -/
theorem groupValue_range (groups : Array (Nat × Form)) (v : Nat → Scalar) :
    groupValue groups.toList v =
      ((List.range groups.size).map fun g =>
        (v groups[g]!.1).toField * (eval groups[g]!.2 v).toField).sum := by
  unfold groupValue
  apply congrArg List.sum
  apply List.ext_getElem
  · simp only [List.length_map, Array.length_toList, List.length_range]
  · intro i hi hj
    have h : i < groups.size := by
      simpa only [List.length_map, Array.length_toList] using hi
    simp only [List.getElem_map, Array.getElem_toList, List.getElem_range, getElem!_pos groups i h]

/-- Compact factor evaluation recovers the exact source polynomial at every logical assignment. -/
theorem Grouped.compactValue_refines (source : Form) (v : Nat → Scalar) :
    compactValue (Grouped.ofForm source).groups.size
      (fun c => ((Grouped.ofForm source).expand v)[c]!.toField) = (eval source v).toField := by
  let form := Grouped.ofForm source
  change compactValue form.groups.size (fun c => (form.expand v)[c]!.toField) = _
  rw [compactValue, form.expand_zero]
  have hs : ((List.range form.groups.size).map fun g =>
        (form.expand v)[1 + 2 * g]!.toField * (form.expand v)[2 + 2 * g]!.toField).sum =
      groupValue form.groups.toList v := by
    rw [groupValue_range]
    apply congrArg List.sum
    apply List.map_congr_left
    intro g hg
    have hi : g < form.groups.size := List.mem_range.mp hg
    rw [form.expand_left v ⟨g, hi⟩, form.expand_right v ⟨g, hi⟩]
  rw [hs]
  exact Grouped.ofForm_refines source v

/-- A compact quadratic depends only on its declared factor columns. -/
theorem compactValue_congr (form : Grouped) (v w : Nat → E)
    (h : ∀ c < form.width, v c = w c) : compactValue form.groups.size v =
      compactValue form.groups.size w := by
  have hzero : 0 < form.width := by simp only [Grouped.width]; omega
  unfold compactValue
  rw [h 0 hzero]
  apply congrArg (fun a => w 0 + a)
  apply congrArg List.sum
  apply List.map_congr_left
  intro g hg
  have hi := List.mem_range.mp hg
  rw [h (1 + 2 * g) (by simp only [Grouped.width]; omega),
    h (2 + 2 * g) (by simp only [Grouped.width]; omega)]

/-- A complete grouped round is the honest weighted restriction of the original quadratic form. -/
theorem Grouped.round_refines (source : Form) (h : ∀ term ∈ source, term.2.length ≤ 2)
    (rows : Array (Nat → Scalar)) (equality : Array Scalar) (r : Scalar) :
    let form := Grouped.ofForm source
    (form.round (rows.map form.expand) equality)[0].toField +
        (form.round (rows.map form.expand) equality)[1].toField * r.toField +
        (form.round (rows.map form.expand) equality)[2].toField * r.toField ^ 2 =
      ((List.range (rows.size / 2)).map fun i => equality[i]!.toField *
        (eval source (fun c => interpolate (rows[i]! c) (rows[i + rows.size / 2]! c) r)).toField).sum := by
  dsimp only
  let form := Grouped.ofForm source
  rw [Grouped.round_evaluate]
  simp only [Array.size_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have hlow : i < rows.size := by have := List.mem_range.mp hi; omega
  have hhigh : i + rows.size / 2 < rows.size := by have := List.mem_range.mp hi; omega
  have hr (j : Nat) (hj : j < rows.size) :
      (rows.map form.expand)[j]! = form.expand rows[j]! := by
    rw [getElem!_pos (rows.map form.expand) j (by simpa only [Array.size_map] using hj),
      Array.getElem_map, getElem!_pos rows j hj]
  change equality[i]!.toField * compactValue form.groups.size
    (fun c => (interpolate ((rows.map form.expand)[i]!)[c]!
      ((rows.map form.expand)[i + rows.size / 2]!)[c]! r).toField) = _
  rw [hr i hlow, hr (i + rows.size / 2) hhigh]
  apply congrArg (fun a => equality[i]!.toField * a)
  rw [← Grouped.compactValue_refines source]
  apply compactValue_congr form
  intro c hc
  exact (form.expand_interpolate (Grouped.ofForm_linear source h)
    rows[i]! rows[i + rows.size / 2]! r ⟨c, hc⟩).symm

end
end LeanVmSecurity.Prover.Bus
