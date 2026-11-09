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

/-- Interpret a list of shared-column product groups in the specification field. -/
def groupValue (groups : List (Nat × Form)) (v : Nat → Scalar) : E :=
  (groups.map fun (left, right) => (v left).toField * (eval right v).toField).sum

/-- Canonical product order preserves the number of factors. -/
theorem orderProductColumns_length (columns : List Nat) : (orderProductColumns columns).length = columns.length := by
  cases columns with
  | nil => rfl
  | cons a tail =>
    cases tail with
    | nil => rfl
    | cons b tail => cases tail <;> rfl

/-- Swapping an edge's endpoints preserves its complete field monomial. -/
theorem monomial_orderProductColumns (v : Nat → Scalar) (columns : List Nat) :
    (monomial v (orderProductColumns columns)).toField = (monomial v columns).toField := by
  cases columns with
  | nil => rfl
  | cons a tail =>
    cases tail with
    | nil => rfl
    | cons b tail =>
      cases tail with
      | nil =>
        simp only [orderProductColumns,min_def,max_def]
        split <;> simp only [monomial,mul_toField,one_toField,mul_one]
        ring
      | cons c tail => rfl

/-- Canonical endpoint order preserves the entire sparse polynomial. -/
theorem eval_orderProductColumns (source : Form) (v : Nat → Scalar) :
    (eval (source.map fun (weight,columns) => (weight,orderProductColumns columns)) v).toField =
      (eval source v).toField := by
  induction source with
  | nil => rfl
  | cons term source ih =>
    rcases term with ⟨weight,columns⟩
    simp only [List.map_cons,eval,add_toField,mul_toField,monomial_orderProductColumns,ih]

/-- Removing zero coefficients preserves the complete sparse polynomial value. -/
theorem eval_filter_nonzero (source : Form) (v : Nat → Scalar) :
    (eval (source.filter fun term => !equal term.1 zero) v).toField = (eval source v).toField := by
  induction source with
  | nil => rfl
  | cons term source ih =>
    rcases term with ⟨weight,columns⟩
    by_cases h : equal weight zero = true
    · have hw : weight.toField = 0 := (equal_iff weight zero).mp h
      simp only [List.filter_cons,h,Bool.not_true,Bool.false_eq_true,ite_false,eval,add_toField,mul_toField,
        hw,zero_mul,zero_add,ih]
    · have hf : equal weight zero = false := Bool.eq_false_iff.mpr h
      simp only [List.filter_cons,hf,Bool.not_false,ite_true,eval,add_toField,mul_toField,ih]

/-- Canonical nonzero edges preserve exactly the source product polynomial. -/
theorem productEdges_refines (source : Form) (v : Nat → Scalar) :
    (eval (productEdges source) v).toField =
      (eval (source.filter fun term => 1 < term.2.length) v).toField := by
  rw [productEdges,eval_filter_nonzero,normalize_refines,eval_orderProductColumns]

/-- Inserting a monomial preserves any property of its complete column list. -/
theorem insertTerm_columnsProperty (P : List Nat → Prop) (weight : Scalar) (columns : List Nat) (source : Form)
    (head : P columns) (tail : ∀ term ∈ source, P term.2) :
    ∀ term ∈ insertTerm weight columns source, P term.2 := by
  induction source with
  | nil =>
    intro term ht
    simp only [insertTerm,List.mem_singleton] at ht
    subst term
    exact head
  | cons term source ih =>
    rcases term with ⟨other,indices⟩
    have hr := ih (fun term ht => tail term (List.mem_cons_of_mem _ ht))
    have hh := tail (other,indices) (List.mem_cons_self ..)
    intro term ht
    simp only [insertTerm] at ht
    split at ht
    · rcases List.mem_cons.mp ht with ht | ht
      · subst term; exact hh
      · exact tail term (List.mem_cons_of_mem _ ht)
    · rcases List.mem_cons.mp ht with ht | ht
      · subst term; exact hh
      · exact hr term ht

/-- Combining equal monomials preserves every source column-list property. -/
theorem normalize_columnsProperty (P : List Nat → Prop) (source : Form)
    (bounded : ∀ term ∈ source, P term.2) : ∀ term ∈ normalize source, P term.2 := by
  induction source with
  | nil => intro term ht; cases ht
  | cons term source ih =>
    have hr := ih (fun term ht => bounded term (List.mem_cons_of_mem _ ht))
    simp only [normalize,List.foldr_cons]
    split
    · exact hr
    · exact insertTerm_columnsProperty P _ _ _ (bounded term (List.mem_cons_self ..)) hr

/-- Canonical product edges retain every property of the source product-column lengths. -/
theorem productEdges_lengths (P : Nat → Prop) (source : Form)
    (bounded : ∀ term ∈ source, 1 < term.2.length → P term.2.length) :
    ∀ term ∈ productEdges source, P term.2.length := by
  intro term ht
  have hn := (List.mem_filter.mp ht).1
  apply normalize_columnsProperty (fun columns => P columns.length) _ ?_ term hn
  intro term ht
  rcases List.mem_map.mp ht with ⟨⟨weight,columns⟩,hc,rfl⟩
  rw [orderProductColumns_length]
  exact bounded (weight,columns) (List.mem_filter.mp hc).1 (of_decide_eq_true (List.mem_filter.mp hc).2)

/-- Splitting a sparse form by a predicate preserves its complete field value. -/
theorem eval_filter_split (p : Term → Bool) (source : Form) (v : Nat → Scalar) :
    (eval (source.filter p) v).toField + (eval (source.filter fun term => !p term) v).toField =
      (eval source v).toField := by
  induction source with
  | nil => simp only [List.filter_nil,eval,zero_toField,add_zero]
  | cons term source ih =>
    rcases term with ⟨weight,columns⟩
    cases hp : p (weight,columns) <;>
      simp only [List.filter_cons,hp,Bool.not_false,Bool.not_true,Bool.false_eq_true,
        ite_true,ite_false,eval,add_toField,mul_toField]
    all_goals linear_combination ih

/-- Removing a present left factor from every incident edge preserves its factored value. -/
theorem eval_erase_factor (source : Form) (left : Nat) (v : Nat → Scalar)
    (present : ∀ term ∈ source, left ∈ term.2) :
    (v left).toField * (eval (source.map fun (weight,columns) => (weight,columns.erase left)) v).toField =
      (eval source v).toField := by
  induction source with
  | nil => simp only [List.map_nil,eval,zero_toField,mul_zero]
  | cons term source ih =>
    rcases term with ⟨weight,columns⟩
    have hp := present (weight,columns) (List.mem_cons_self ..)
    have hr := ih (fun term ht => present term (List.mem_cons_of_mem _ ht))
    simp only [List.map_cons,eval,add_toField,mul_toField]
    rw [monomial_erase v columns left hp]
    linear_combination hr

/-- Greedy edge removal preserves the complete source product sum. -/
theorem greedyGroups_refines (source : Form) (v : Nat → Scalar)
    (products : ∀ term ∈ source, 1 < term.2.length) :
    groupValue (greedyGroups source) v = (eval source v).toField := by
  induction source using (measure List.length).wf.induction with
  | h source ih =>
    rw [greedyGroups]
    split
    · rename_i emptyColumns
      have empty : source = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro term ht
        have cols : term.2 = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro column hc
          have hm := List.mem_flatMap.mpr (⟨term,ht,hc⟩ : ∃ a ∈ source, column ∈ Prod.snd a)
          rw [emptyColumns] at hm
          cases hm
        have hp := products term ht
        rw [cols] at hp
        exact Nat.not_lt_zero 1 hp
      rw [empty]
      simp only [groupValue,List.map_nil,List.sum_nil,eval,zero_toField]
    · rename_i head tail hcols
      let left := greedyColumn source head tail
      have shorter := greedyRemaining_shorter source left (by rw [hcols]; exact greedyColumn_mem ..)
      have hr := ih _ shorter (fun term ht => products term (List.mem_filter.mp ht).1)
      change (v left).toField *
        (eval ((source.filter fun term => term.2.contains left).map
          fun (weight,columns) => (weight,columns.erase left)) v).toField +
          groupValue (greedyGroups (source.filter fun term => !term.2.contains left)) v = _
      rw [hr,eval_erase_factor _ left v (fun term ht => List.contains_iff_mem.mp (List.mem_filter.mp ht).2)]
      exact eval_filter_split (fun term => term.2.contains left) source v

/-- Greedy product factoring preserves the complete specification-field polynomial. -/
theorem Grouped.ofForm_refines (source : Form) (v : Nat → Scalar) :
    (eval (Grouped.ofForm source).linear v).toField +
      groupValue (Grouped.ofForm source).groups.toList v = (eval source v).toField := by
  change (eval ((source.filter (fun term => term.2.length ≤ 1)).filter (fun term => !equal term.1 zero)) v).toField +
    groupValue (greedyGroups (productEdges source)) v = _
  rw [eval_filter_nonzero,
    greedyGroups_refines _ v (productEdges_lengths (fun n => 1 < n) source (fun _ _ hp => hp)),
    productEdges_refines]
  simpa only [← decide_not,Nat.not_le] using
    eval_filter_split (fun term => decide (term.2.length ≤ 1)) source v

/-- A sparse form with no products is affine under every column restriction. -/
def LinearForm (form : Form) : Prop := ∀ term ∈ form, term.2.length ≤ 1

/-- Greedy factoring of quadratic edges leaves affine right factors. -/
theorem greedyGroups_linear (source : Form) (quadratic : ∀ term ∈ source, term.2.length ≤ 2) :
    ∀ group ∈ greedyGroups source, LinearForm group.2 := by
  induction source using (measure List.length).wf.induction with
  | h source ih =>
    rw [greedyGroups]
    split
    · intro group hm; cases hm
    · rename_i head tail hcols
      let left := greedyColumn source head tail
      have shorter := greedyRemaining_shorter source left (by rw [hcols]; exact greedyColumn_mem ..)
      have hr := ih _ shorter (fun term ht => quadratic term (List.mem_filter.mp ht).1)
      intro group hm
      rcases List.mem_cons.mp hm with he | ht
      · subst group
        intro term hm
        rcases List.mem_map.mp hm with ⟨⟨weight,columns⟩,hp,rfl⟩
        have member := List.mem_filter.mp hp
        have hc := quadratic (weight,columns) member.1
        have present := List.contains_iff_mem.mp member.2
        dsimp only at hc ⊢
        rw [List.length_erase_of_mem present]
        change columns.length - 1 ≤ 1
        omega
      · exact hr group ht
/-- Factoring a quadratic source leaves only affine right factors. -/
theorem groupForms_linear (source : Form) (h : ∀ term ∈ source, term.2.length ≤ 2) :
    ∀ group ∈ groupForms source, LinearForm group.2 :=
  greedyGroups_linear _ (productEdges_lengths (fun n => n ≤ 2) source (fun term ht _ => h term ht))

/-- Every stored right factor and the separate linear part are affine. -/
theorem Grouped.ofForm_linear (source : Form) (h : ∀ term ∈ source, term.2.length ≤ 2) :
    LinearForm (Grouped.ofForm source).linear ∧
      ∀ group ∈ (Grouped.ofForm source).groups.toList, LinearForm group.2 := by
  constructor
  · intro term hm
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hm).1).2
  · exact groupForms_linear source h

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
