/-
Copyright (c) 2026 zkSecurity.
Adapted from Verified-zkEVM/leanerVM (Apache-2.0), revision a9d42bfdae8081a4e16aef1cd8526cdaa2a8f4d6:
LeanerVM.Protocol.TableSumcheck.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Protocol.Bus
public import LeanVmSecurity.Protocol.Algebra.Mle

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-! Back-loaded cubic sumcheck for the six current tables. Xi batches all AIR residuals and the three bus debts, at the bus point without sampling a new zerocheck point. Columns are logical: Keccak outputs go to Keccak GKR, input/middle lanes to packed committed-state claims. -/

@[expose] public section

namespace LeanVmSecurity.Protocol.TableSumcheck

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp MvPolynomial
open Sumcheck.Interaction.MultivariateRound


/-- Production table evaluations, excluding committed Keccak middle-state lanes. -/
abbrev Values := (t : Fin 6) → Fin (tableValueWidth t) → E

/-- Three transmitted coefficients: constant, quadratic, and cubic. -/
abbrev Message := Sumcheck.CompressedMessage E 2

/-- Degree-three operations; the running sum determines the omitted linear coefficient. -/
def messageOps : Sumcheck.MessageOps E Message := Sumcheck.compressedOps 2

/-- Boolean domain of the table sumcheck. -/
def booleanDomain : Fin 2 ↪ E := ⟨![0, 1], by
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact (zero_ne_one (show (0 : E) = 1 from h)).elim
  · exact (one_ne_zero (show (1 : E) = 0 from h)).elim
  · rfl⟩

/-- The compressed cubic message model on that exact Boolean domain. -/
noncomputable def messageModel : Sumcheck.MessageModel (Finset.univ.map booleanDomain) messageOps 3 where
  interpret := Sumcheck.compressed
  evaluate_eq := Sumcheck.compressed_evaluate_eq
  accept_iff c m := by
    have hD : Finset.univ.map booleanDomain = ({0, 1} : Finset E) := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
        fin_cases i
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · intro hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_map.mpr ⟨0, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_map.mpr ⟨1, Finset.mem_univ _, rfl⟩
    rw [hD]
    exact (Sumcheck.compressedModel (R := E) 2).accept_iff c m

/-- A table joins when the descending-variable sumcheck reaches its highest used variable. -/
def joinRound (l : Layout) (t : Fin 6) : ℕ := l.maxHeight - l.height t

/-- Semantic evaluations from the production carrier; omitted middle lanes and out-of-width coordinates read zero. -/
def valuesAt (vals : Values) (t : Fin 6) (c : ℕ) : E :=
  if h : tableValueUsed t c then vals t (tableValueIndex t c h) else 0

/-- Logical columns beyond a table's declared width vanish at every point. -/
theorem column_eq_zero_of_width_le {prog : Program} (l : Layout) (q : Stack prog)
    (hf : q.Fits l) (t : Fin 6) (c : ℕ) (hc : opcodeWidth (tableOpcode t) ≤ c) (z : List E) :
    column q l t c z = 0 := by
  unfold column mle
  apply Finset.sum_eq_zero
  intro i _
  have hi : i.val < (q.rows t).length := by rw [(hf.2.2.2 t).2.1]; exact i.isLt
  have hw := (hf.2.2.2 t).2.2 ((q.rows t)[i.val]) (List.getElem_mem hi)
  simp only [List.getElem?_eq_getElem hi, Option.getD_some]
  have hn : ((q.rows t)[i.val])[c]? = none := by
    apply Array.getElem?_eq_none_iff.mpr
    omega
  rw [hn]
  simp only [Option.getD_none]
  exact mul_eq_zero_of_left (map_zero (algebraMap K E)) _

/-- Batched quadratic row formula for one table. -/
noncomputable def rowValue (prog : Program) (l : Layout) (o : Bus.Output) (ξ : E)
    (t : Fin 6) (v : ℕ → E) : E :=
  (∑ i : Fin (constraints t).length,
    ξ ^ (constraintOffset t + i.val) * MvPolynomial.eval v (constraints t)[i]) +
      ∑ s : Fin 3, ξ ^ (constraintCount + s.val) *
        Bus.tableForm prog l o.alpha o.beta o.point s t v


/-- The terminal row formula computed from executable AIR syntax. -/
def rowValueExec (prog : Program) (l : Layout) (o : Bus.Output) (ξ : E)
    (t : Fin 6) (v : ℕ → E) : E :=
  (∑ i : Fin (opcodeOperations (tableOpcode t)).constraints.length,
    ξ ^ (constraintOffsetExec t + i.val) * rowEval t v (opcodeOperations (tableOpcode t)).constraints[i]) +
      ∑ s : Fin 3, ξ ^ (constraintCountExec + s.val) *
        Bus.tableForm prog l o.alpha o.beta o.point s t v

set_option smartUnfolding false in
set_option backward.isDefEq.respectTransparency false in
/-- The compiler uses direct AIR evaluation while the acceptance predicate keeps its symbolic form. -/
@[csimp] theorem rowValue_code : rowValue = rowValueExec := by
  funext prog l o ξ t v
  unfold rowValue rowValueExec
  apply congrArg₂ (· + ·)
  · refine Fintype.sum_equiv (finCongr (show (constraints t).length =
        (opcodeOperations (tableOpcode t)).constraints.length by
          simp only [constraints, List.length_map])) _ _ ?_
    intro i
    simp only [constraintOffset_code, finCongr_apply, Fin.val_cast]
    apply congrArg (fun value : E => ξ ^ (constraintOffsetExec t + i.val) * value)
    change MvPolynomial.eval v ((constraints t)[i.val]) = _
    simp only [constraints, List.getElem_map, ← rowEval_eq, Fin.getElem_fin, Fin.val_cast]
  · simp only [constraintCount_code]



/-- Equality weights below a table's height, and the monomial in all unused high coordinates. -/
def tableWeight (l : Layout) (o : Bus.Output) (t : Fin 6) (z : List E) : E :=
  (∏ k : Fin (l.height t), eqFactor (o.point.getD k.val 0) (z.getD k.val 0)) *
    ∏ k : Fin (l.maxHeight - l.height t), z.getD (l.height t + k.val) 0

/-- The verifier's terminal formula, rebuilt entirely from the supplied evaluations on used columns. -/
def formula (prog : Program) (l : Layout) (o : Bus.Output) (ξ : E)
    (z : List E) (vals : Values) : E :=
  ∑ t : Fin 6, tableWeight l o t z * rowValue prog l o ξ t (valuesAt vals t)

/-- Full summand, in coordinate order before reversing for ArkLib's challenge order. -/
def summandValue {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E)
    (q : Stack prog) (z : List E) : E :=
  ∑ t : Fin 6, tableWeight l o t z * rowValue prog l o ξ t
    (fun c ↦ column q l t c (z.take (l.height t)))

/-- Reversing ArkLib's challenge vector recovers the corresponding physical coordinate. -/
theorem reversed_getD {m : ℕ} (r : Fin m → E) (k : ℕ) (hk : k < m) :
    (List.ofFn r).reverse.getD k 0 = r ⟨m - 1 - k, by omega⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_reverse, List.length_ofFn] using hk)]
  simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]

/-- A low-coordinate table claim reads the same reversed challenge coordinate. -/
theorem reversed_take_getD {m h : ℕ} (r : Fin m → E) (hh : h ≤ m) (k : ℕ) (hk : k < h) :
    ((List.ofFn r).reverse.take h).getD k 0 = r ⟨m - 1 - k, by omega⟩ := by
  simp only [List.getD, List.getElem?_take_of_lt hk]
  exact reversed_getD r k (hk.trans_le hh)

/-- Products with distinct assigned variables are multilinear. -/
theorem prod_degree_one {ι σ : Type} [Fintype ι] [DecidableEq σ]
    (f : ι → σ) (hinj : Function.Injective f)
    (p : ι → MvPolynomial σ E) (j : σ)
    (hp : ∀ k, (p k).degreeOf j ≤ if j = f k then 1 else 0) :
    (∏ k, p k).degreeOf j ≤ 1 := by
  classical
  refine (degreeOf_prod_le j _ _).trans ?_
  apply le_trans (Finset.sum_le_sum fun k _ ↦ hp k)
  rw [Finset.sum_boole]
  apply Finset.card_le_one.mpr
  intro a ha b hb
  exact hinj (((Finset.mem_filter.mp ha).2).symm.trans (Finset.mem_filter.mp hb).2)

/-- Boolean basis factors use only their assigned variable. -/
theorem basis_degree {σ : Type} [DecidableEq σ] (j k : σ) (b : Bool) :
    (if b then (X k : MvPolynomial σ E) else 1 - X k).degreeOf j ≤
      if j = k then 1 else 0 := by
  cases b
  · exact (degreeOf_sub_le j _ _).trans (by simp only [degreeOf_one, degreeOf_X]; split_ifs <;> omega)
  · simp only [↓reduceIte, degreeOf_X, le_refl]

/-- Polynomial extension of a logical column, reversed so the first sumcheck variable is the highest physical coordinate. -/
noncomputable def columnPolynomial {prog : Program} (l : Layout) (q : Stack prog) (t : Fin 6)
    (c : ℕ) : MvPolynomial (Fin l.maxHeight) E :=
  ∑ i : Fin (2 ^ l.height t),
    MvPolynomial.C (ofK (((q.rows t)[i.val]?.getD #[])[c]?.getD 0)) *
      ∏ k : Fin (l.height t),
        let X : MvPolynomial (Fin l.maxHeight) E :=
          .X ⟨l.maxHeight - 1 - k.val, by have := l.height_le_maxHeight t; omega⟩
        if i.val.testBit k.val then X else 1 - X

/-- Every logical column has individual degree at most one. -/
theorem columnPolynomial_degree {prog : Program} (l : Layout) (q : Stack prog) (t : Fin 6)
    (c : ℕ) (j : Fin l.maxHeight) : (columnPolynomial l q t c).degreeOf j ≤ 1 := by
  classical
  unfold columnPolynomial
  refine (MvPolynomial.degreeOf_sum_le j _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  refine (MvPolynomial.degreeOf_mul_le j _ _).trans ?_
  rw [MvPolynomial.degreeOf_C, zero_add]
  apply prod_degree_one
    (fun k : Fin (l.height t) ↦ (⟨l.maxHeight - 1 - k.val, by have := l.height_le_maxHeight t; omega⟩ : Fin l.maxHeight))
  · intro a b hab
    apply Fin.ext
    have hv := congrArg Fin.val hab
    dsimp only at hv
    have := a.isLt
    have := b.isLt
    have := l.height_le_maxHeight t
    omega
  · intro k
    exact basis_degree j _ _

/-- The reversed formal column evaluates to the committed logical column. -/
theorem columnPolynomial_eval {prog : Program} (l : Layout) (q : Stack prog) (t : Fin 6)
    (c : ℕ) (r : Fin l.maxHeight → E) :
    MvPolynomial.eval r (columnPolynomial l q t c) =
      column q l t c ((List.ofFn r).reverse.take (l.height t)) := by
  simp only [columnPolynomial, column, mle, map_sum, map_mul, MvPolynomial.eval_C, map_prod]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun x : E ↦ ofK (((q.rows t)[i.val]?.getD #[])[c]?.getD 0) * x)
  apply Finset.prod_congr rfl
  intro k _
  rw [reversed_take_getD r (l.height_le_maxHeight t) k.val k.isLt]
  by_cases hi : i.val.testBit k.val = true <;>
    simp only [hi, Bool.false_eq_true, ↓reduceIte, MvPolynomial.eval_X, map_sub, map_one, eqFactor, bit,
    sub_zero, sub_self, mul_one, mul_zero, zero_add, add_zero]

/-- Formal equality weights and high-coordinate back-loading monomial. -/
noncomputable def weightPolynomial (l : Layout) (o : Bus.Output) (t : Fin 6) :
    MvPolynomial (Fin l.maxHeight) E :=
  ((∏ k : Fin (l.height t),
      let X : MvPolynomial (Fin l.maxHeight) E := .X ⟨l.maxHeight - 1 - k.val, by have := l.height_le_maxHeight t; omega⟩
      (1 - MvPolynomial.C (o.point.getD k.val 0)) * (1 - X) +
        MvPolynomial.C (o.point.getD k.val 0) * X) *
      ∏ k : Fin (l.maxHeight - l.height t),
        MvPolynomial.X ⟨l.maxHeight - 1 - (l.height t + k.val), by have := k.isLt; omega⟩)

/-- The table weight uses each physical coordinate exactly once. -/
theorem weightPolynomial_degree (l : Layout) (o : Bus.Output) (t : Fin 6)
    (j : Fin l.maxHeight) : (weightPolynomial l o t).degreeOf j ≤ 1 := by
  classical
  let f : Fin (l.height t) ⊕ Fin (l.maxHeight - l.height t) → Fin l.maxHeight :=
    Sum.elim (fun k ↦ ⟨l.maxHeight - 1 - k.val, by have := l.height_le_maxHeight t; omega⟩)
      (fun k ↦ ⟨l.maxHeight - 1 - (l.height t + k.val), by have := k.isLt; omega⟩)
  have hf : Function.Injective f := by
    intro a b hab
    have hv := congrArg Fin.val hab
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        apply congrArg Sum.inl
        apply Fin.ext
        have := a.isLt
        have := b.isLt
        have := l.height_le_maxHeight t
        dsimp only [f, Sum.elim_inl] at hv
        omega
      | inr b =>
        have := a.isLt
        have := b.isLt
        have := l.height_le_maxHeight t
        dsimp only [f, Sum.elim_inl, Sum.elim_inr] at hv
        omega
    | inr a =>
      cases b with
      | inl b =>
        have := a.isLt
        have := b.isLt
        have := l.height_le_maxHeight t
        dsimp only [f, Sum.elim_inl, Sum.elim_inr] at hv
        omega
      | inr b =>
        apply congrArg Sum.inr
        apply Fin.ext
        have := a.isLt
        have := b.isLt
        dsimp only [f, Sum.elim_inr] at hv
        omega
  let p : Fin (l.height t) ⊕ Fin (l.maxHeight - l.height t) → MvPolynomial (Fin l.maxHeight) E :=
    Sum.elim (fun k ↦ singleEqPolynomial (o.point.getD k.val 0) (X (f (.inl k))))
      (fun k ↦ X (f (.inr k)))
  have h := prod_degree_one f hf p j (by
    intro k
    cases k with
    | inl k => exact singleEqPolynomial_degreeOf _ j _
    | inr k => simp only [p, Sum.elim_inr, degreeOf_X, le_refl])
  simpa only [p, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, f,
    weightPolynomial, singleEqPolynomial] using h

/-- The actual cubic summand polynomial, including the back-loading monomial in unused high variables. -/
noncomputable def polynomial {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E)
    (q : Stack prog) : MvPolynomial (Fin l.maxHeight) E :=
  ∑ t : Fin 6, weightPolynomial l o t *
      ((∑ i : Fin (constraints t).length,
        MvPolynomial.C (ξ ^ (constraintOffset t + i.val)) *
          MvPolynomial.bind₁ (columnPolynomial l q t) (constraints t)[i]) +
        ∑ side : Fin 3, MvPolynomial.C (ξ ^ (constraintCount + side.val)) *
          -- The bus form is quadratic in row columns; coefficients are public at this prefix.
          MvPolynomial.bind₁ (columnPolynomial l q t)
            (Bus.tableFormPolynomial prog l o.alpha o.beta o.point side t))

/-- Individual degree is three: quadratic AIR/bus formulas times one equality factor. -/
theorem polynomial_degree {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E)
    (q : Stack prog) : polynomial l o ξ q ∈ MvPolynomial.restrictDegree (Fin l.maxHeight) E 3 := by
  classical
  rw [mem_restrictDegree_iff_degreeOf_le]
  intro j
  unfold polynomial
  refine (degreeOf_sum_le j _ _).trans (Finset.sup_le fun t _ ↦ ?_)
  refine (degreeOf_mul_le j _ _).trans ?_
  have hair : (∑ i : Fin (constraints t).length,
      C (ξ ^ (constraintOffset t + i.val)) *
        bind₁ (columnPolynomial l q t) (constraints t)[i]).degreeOf j ≤ 2 := by
    refine (degreeOf_sum_le j _ _).trans (Finset.sup_le fun i _ ↦ ?_)
    refine (degreeOf_mul_le j _ _).trans ?_
    rw [degreeOf_C, zero_add]
    obtain ⟨e, he, hpoly⟩ := List.mem_map.mp (List.getElem_mem (l := constraints t) i.isLt)
    simp only [Fin.getElem_fin]
    rw [← hpoly]
    exact (rowPolynomial_substitute_degreeOf t e _ j (fun c ↦ columnPolynomial_degree l q t c j)).trans
      (constraint_expression_degree t e he)
  have hbus : (∑ side : Fin 3, C (ξ ^ (constraintCount + side.val)) *
      bind₁ (columnPolynomial l q t) (Bus.tableFormPolynomial prog l o.alpha o.beta o.point side t)).degreeOf j ≤ 2 := by
    refine (degreeOf_sum_le j _ _).trans (Finset.sup_le fun side _ ↦ ?_)
    refine (degreeOf_mul_le j _ _).trans ?_
    rw [degreeOf_C, zero_add]
    exact Bus.tableForm_substitute_degree prog l o.alpha o.beta o.point side t _ j
      (fun c ↦ columnPolynomial_degree l q t c j)
  exact (Nat.add_le_add (weightPolynomial_degree l o t j)
    ((degreeOf_add_le j _ _).trans (max_le hair hbus)))


/-- ArkLib's bounded polynomial determined by the retained stack. -/
noncomputable def summand {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E)
    (q : Stack prog) : Sumcheck.Spec.OracleStatement E l.maxHeight 3 () :=
  ⟨polynomial l o ξ q, polynomial_degree l o ξ q⟩

/-- Reversing the challenges agrees with the physical low-variable-first summand. -/
theorem summand_eval {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E)
    (q : Stack prog) (r : Fin l.maxHeight → E) :
    (summand l o ξ q).val.eval r = summandValue l o ξ q (List.ofFn r).reverse := by
  classical
  change MvPolynomial.eval r (polynomial l o ξ q) = _
  have hb (t : Fin 6) (P : MvPolynomial ℕ E) :
      MvPolynomial.eval r (MvPolynomial.bind₁ (columnPolynomial l q t) P) =
        MvPolynomial.eval (fun c ↦ column q l t c
          ((List.ofFn r).reverse.take (l.height t))) P := by
    exact (MvPolynomial.eval₂Hom_bind₁ (RingHom.id E) r _ P).trans
      (congrArg (fun f ↦ MvPolynomial.eval f P) (funext fun c ↦ columnPolynomial_eval l q t c r))
  simp only [polynomial, summandValue, rowValue, map_sum, map_mul, map_add,
    MvPolynomial.eval_C, hb, ← Bus.tableForm_eq_eval]
  apply Finset.sum_congr rfl
  intro t _
  apply congrArg (fun w : E ↦ w * rowValue prog l o ξ t
    (fun c ↦ column q l t c ((List.ofFn r).reverse.take (l.height t))))
  unfold tableWeight weightPolynomial
  rw [map_mul, map_prod, map_prod]
  congr 1
  · apply Finset.prod_congr rfl
    intro k _
    simp only [map_add, map_mul, map_sub, map_one, MvPolynomial.eval_C,
      MvPolynomial.eval_X, eqFactor, reversed_getD r k.val (k.isLt.trans_le (l.height_le_maxHeight t))]
  · apply Finset.prod_congr rfl
    intro k _
    rw [MvPolynomial.eval_X, reversed_getD r (l.height t + k.val) (by have := k.isLt; omega)]

/-- The verifier-derived target contains only the three bus remainders. -/
def target (o : Bus.Output) (ξ : E) : E :=
  ∑ s : Fin 3, ξ ^ (constraintCount + s.val) * o.remainders s

/-- Witness binding fixes the summand before any sumcheck challenge. -/
theorem bindsSummand {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E) (q₀ : Stack prog) :
    Sumcheck.Interaction.Knowledge.BindsSummand (fun q ↦ q = q₀)
      (summand l o ξ) (summand l o ξ q₀) := by
  intro q hq
  exact congrArg (summand l o ξ) hq

/-- Initial statement for the existing ArkLib cubic certificate. -/
def initialStatement (l : Layout) (o : Bus.Output) (ξ : E) :
    Sumcheck.Spec.StatementRound E l.maxHeight ⟨0, by omega⟩ :=
  ⟨target o ξ, Fin.elim0⟩

/-- The actual ArkLib sumcheck knowledge certificate, with the logical stack retained and `BindsSummand` discharged. -/
noncomputable def coreCertificate {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E) (q₀ : Stack prog) :=
  Sumcheck.Interaction.Knowledge.certificate messageOps booleanDomain messageModel
    (fun q ↦ q = q₀) (summand l o ξ) (summand l o ξ q₀) (bindsSummand l o ξ q₀)
    l.maxHeight 0 (by omega) (initialStatement l o ξ) o.active

/-- Each column claim is evaluated at the final sumcheck point's low coordinates. -/
def finalClaims (l : Layout) (r : List E) (vals : Values) : List ColumnClaim :=
  (List.finRange 6).flatMap fun t ↦
    (List.finRange (tableValueWidth t)).map fun c ↦
      ⟨.table t (tableValueColumn t c), r.take (l.height t), vals t c⟩

/-- Every exported table column claim is true exactly when all supplied values match the retained stack. -/
theorem finalClaims_holds_iff {prog : Program} (l : Layout) (r : List E) (vals : Values) (q : Stack prog) :
    (∀ c ∈ finalClaims l r vals, c.Holds q l) ↔
      ∀ t c, vals t c = column q l t (tableValueColumn t c) (r.take (l.height t)) := by
  simp only [finalClaims, List.forall_mem_flatMap, List.forall_mem_map, List.mem_finRange,
    forall_const, ColumnClaim.Holds]

/-- True transmitted values recover every semantic coordinate used by AIR and bus formulas. -/
theorem valuesAt_eq_column {prog : Program} (l : Layout) (q : Stack prog)
    (r : List E) (vals : Values)
    (hvals : ∀ t c, vals t c = column q l t (tableValueColumn t c) (r.take (l.height t)))
    (t : Fin 6) (c : ℕ) (hc : tableValueUsed t c) :
    valuesAt vals t c = column q l t c (r.take (l.height t)) := by
  rw [valuesAt, dite_eq_left hc, hvals, tableValueColumn_index]

set_option backward.isDefEq.respectTransparency false in
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000 in
/-- The batched row formula only depends on transmitted semantic coordinates. -/
theorem rowValue_congr (prog : Program) (l : Layout) (o : Bus.Output) (ξ : E)
    (t : Fin 6) (v w : ℕ → E) (agree : ∀ c, tableValueUsed t c → v c = w c) :
    rowValue prog l o ξ t v = rowValue prog l o ξ t w := by
  unfold rowValue
  apply congrArg₂ (fun a b : E => a + b)
  · apply Finset.sum_congr rfl
    intro i _
    apply congrArg (fun value : E => ξ ^ (constraintOffset t + i.val) * value)
    obtain ⟨e, he, eq⟩ := List.mem_map.mp (List.getElem_mem i.isLt : (constraints t)[i] ∈ constraints t)
    simp only [Fin.getElem_fin, ← eq]
    exact rowPolynomial_eval_congr t e (constraint_expression_transmitted t e he) v w agree
  · apply Finset.sum_congr rfl
    intro s _
    rw [Bus.tableForm_congr prog l o.alpha o.beta o.point s t v w agree]

/-- True exported claims make the verifier formula the retained stack's summand without middle-lane messages. -/
theorem formula_eq_summandValue {prog : Program} (l : Layout) (q : Stack prog)
    (o : Bus.Output) (ξ : E) (r : List E) (vals : Values)
    (hvals : ∀ c ∈ finalClaims l r vals, c.Holds q l) :
    formula prog l o ξ r vals = summandValue l o ξ q r := by
  unfold formula summandValue
  apply Finset.sum_congr rfl
  intro t _
  rw [rowValue_congr prog l o ξ t (valuesAt vals t) _
    (valuesAt_eq_column l q r vals ((finalClaims_holds_iff l r vals q).mp hvals) t)]

/-- The table output extends the claim pool after reducing the bus endpoint's riders and debts. -/
structure Output where
  /-- Actual original bus endpoint. -/
  bus : Bus.Output
  /-- Batched-sumcheck column claims, including virtual Keccak outputs. -/
  columns : List ColumnClaim
  /-- Public checks, including the terminal formula check. -/
  active : Bool

/-- Exact table endpoint: all old boundary claims and all newly exported logical column claims. -/
def Terminal {prog : Program} (l : Layout) (o : Output) (q : Stack prog) : Prop :=
  o.active = true ∧ q.Fits l ∧ o.bus.point.length = l.busDepth prog ∧
    (∀ c ∈ o.bus.claims prog l, c.Holds q l) ∧ (∀ c ∈ o.columns, c.Holds q l)

/-- Truth of the reduced scalar sumcheck claim after a concrete challenge prefix. -/
def reduced {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E)
    (χ : List E) (current : E) (q : Stack prog) : Prop :=
  current = ∑ i : Fin (2 ^ (l.maxHeight - χ.length)),
    summandValue l o ξ q
      ((χ ++ List.ofFn (fun k : Fin (l.maxHeight - χ.length) ↦ bit i.val k.val)).reverse)

/-- Boundary claims and public shape retained through xi and all sumcheck rounds; riders are included in the xi batch. -/
def sideRelation {prog : Program} (l : Layout) (o : Bus.Output) (q : Stack prog) : Prop :=
  q.Fits l ∧ o.point.length = l.busDepth prog ∧ ∀ c ∈ o.claims prog l, c.Holds q l

/-- Knowledge state at a cubic round; the committed object is additionally fixed by `Retained.state`. -/
def roundRelation {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E)
    (χ : List E) (current : E) (active : Bool) (q : Stack prog) : Prop :=
  active = true ∧ sideRelation l o q ∧ reduced l o ξ χ current q

/-- Final column-value message. -/
def terminalProtocol : Protocol := .public .sender Values fun _ ↦ .done

/-- Cubic rounds on the existing claim-aware oracle-message interface, followed by column values. -/
def roundsProtocol : ℕ → Protocol
  | 0 => terminalProtocol
  | n + 1 => .oracleWith Message (Sumcheck.Interaction.Knowledge.messageInterface messageOps)
      (.public .receiver (Option E) fun | none => .done | some _ => roundsProtocol n)

/-- Xi batching followed by a single maximum-height sumcheck; no zerocheck-point draw. -/
def protocol (l : Layout) : Protocol := .public .receiver E fun _ ↦ roundsProtocol l.maxHeight

/-- Complete table round annotations with identity stack maps. -/
def roundsLabels {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E) :
    (n : ℕ) → List E → E → Bool → Retained.Labels (Stack prog) (roundsProtocol n).tree
  | 0, χ, current, active =>
      ⟨roundRelation l o ξ χ current active, fun vals ↦
        Terminal l ⟨o, finalClaims l χ.reverse vals,
          active && decide (formula prog l o ξ χ.reverse vals = current)⟩⟩
  | n + 1, χ, current, active =>
      ⟨roundRelation l o ξ χ current active, fun message ↦
        ⟨roundRelation l o ξ χ current active, fun
          | none => fun _ ↦ False
          | some r => roundsLabels l o ξ n (χ ++ [r])
              (messageOps.evaluate current message r) (active && messageOps.accept current message)⟩⟩

/-- Input is precisely the bus leaf-decomposition endpoint. -/
def labels {prog : Program} (l : Layout) (o : Bus.Output) :
    Retained.Labels (Stack prog) (protocol l).tree :=
  ⟨Bus.Terminal l o, fun ξ ↦ roundsLabels l o ξ l.maxHeight [] (target o ξ) o.active⟩

/-- Named table extractor, retaining the committed stack rather than a scalar or an existential polynomial. -/
def extractor {prog : Program} (l : Layout) (o : Bus.Output) (q₀ : Stack prog) :
    RoundExtractor (protocol l).tree (Retained.state q₀ (Bus.Terminal l o)) :=
  Retained.extractor q₀ (labels l o)

/-- Cubic round samplers are exactly those of the ArkLib certificate. -/
noncomputable def roundsChallenges : (n : ℕ) → E → RoundExtractor.ChallengeSchedule
    (roundsProtocol n).tree (roundsProtocol n).roles
  | 0, _ => ⟨PUnit.unit, fun _ ↦ PUnit.unit⟩
  | n + 1, current => fun message ↦
      ⟨⟨Sumcheck.Interaction.Knowledge.nextChallenge messageOps current message, overE 3⟩, fun
        | none => PUnit.unit
        | some r => roundsChallenges n (messageOps.evaluate current message r)⟩

/-- Degree `B + 2` for `B + 3` claims: the `B` constraints use exponents `0,…,B-1` and the push, pull, and count forms use `B,B+1,B+2` (specification §5.5; §8.5, “Table sumcheck”). The rounds have degree three. -/
noncomputable def challenges (l : Layout) (o : Bus.Output) :
    RoundExtractor.ChallengeSchedule (protocol l).tree (protocol l).roles :=
  ⟨⟨$ᵗ E, overE (constraintCount + 2)⟩, fun ξ ↦ roundsChallenges l.maxHeight (target o ξ)⟩

/-- Parse the table endpoint from its actual compressed messages and final column values. -/
def roundsOutput (prog : Program) (l : Layout) (o : Bus.Output) (ξ : E) :
    (n : ℕ) → List E → E → Bool → (roundsProtocol n).tree.ExecutionPath → Option Output
  | 0, χ, current, active, path => some
      ⟨o, finalClaims l χ.reverse path.1,
        active && decide (formula prog l o ξ χ.reverse path.1 = current)⟩
  | n + 1, χ, current, active, path => match path with
    | ⟨_, none, _⟩ => none
    | ⟨message, some r, rest⟩ => roundsOutput prog l o ξ n (χ ++ [r])
        (messageOps.evaluate current message r) (active && messageOps.accept current message) rest

/-- Complete parsed table claim, with public rejection represented by none. -/
def outputClaim (prog : Program) (l : Layout) (o : Bus.Output)
    (path : (protocol l).tree.ExecutionPath) : Option Output :=
  roundsOutput prog l o path.1 l.maxHeight [] (target o path.1) o.active path.2

/-- Table endpoint claim family. -/
def claimFamily : ClaimFamily Unit := ⟨fun _ ↦ Option Output⟩

/-- The actual table/claim-pool endpoint, bound to the fixed committed stack. -/
def terminalProblem (prog : Program) (l : Layout) (q₀ : Stack prog) : Problem claimFamily where
  Witness _ _ := Stack prog
  admissible _ _ := True
  rel _ claim q := q = q₀ ∧ match claim with | none => False | some o => Terminal l o q
  rel_admissible := by intros; trivial

/-- Parsing cubic rounds identifies terminal knowledge, including the public abort branches. -/
theorem rounds_terminal_iff {prog : Program} (l : Layout) (o : Bus.Output) (q₀ : Stack prog)
    (ξ : E) (n : ℕ) (χ : List E) (current : E) (active : Bool)
    (path : (roundsProtocol n).tree.ExecutionPath)
    (w : ((Retained.extractor q₀ (roundsLabels l o ξ n χ current active)).terminalState path).Witness) :
    ((Retained.extractor q₀ (roundsLabels l o ξ n χ current active)).terminalState path).holds w ↔
      (terminalProblem prog l q₀).rel () (roundsOutput prog l o ξ n χ current active path)
        (Retained.terminalEquiv q₀ (roundsLabels l o ξ n χ current active) path w) := by
  induction n generalizing χ current active with
  | zero => rfl
  | succ n ih =>
    rcases path with ⟨message, choice, path⟩
    cases choice with
    | none =>
        change (_ ∧ False) ↔ (_ ∧ False)
        rfl
    | some r => exact ih _ _ _ path w

/-- Explicit identification of terminal stack knowledge with the table column-claim pool. -/
def terminalRelation (prog : Program) (l : Layout) (o : Bus.Output) (q₀ : Stack prog) :
    TerminalRelation (extractor l o q₀) (terminalProblem prog l q₀) (fun _ ↦ ())
      (outputClaim prog l o) where
  witnessEquiv := Retained.terminalEquiv q₀ (labels l o)
  knowledge_iff path witness := rounds_terminal_iff l o q₀ path.1 l.maxHeight []
    (target o path.1) o.active path.2 witness

/-- Sum over an embedded finite cube. -/
theorem sum_embedded_cube {M : Type} [AddCommMonoid M] (n : ℕ)
    (D : Fin 2 ↪ E) (hD : ∀ i, D i = if i.val = 1 then 1 else 0)
    (f : (Fin n → E) → M) :
    (∑ i : Fin (2 ^ n), f (fun k ↦ bit i.val k.val)) =
      ∑ x ∈ (Finset.univ.map D) ^ᶠ n, f x := by
  classical
  have he (i : Fin (2 ^ n)) :
      (fun k : Fin n ↦ bit i.val k.val) = D ∘ finFunctionFinEquiv.symm i := by
    funext k
    rw [Function.comp_apply, hD]
    change (if i.val.testBit k.val then (1 : E) else 0) =
      if i.val / 2 ^ k.val % 2 = 1 then 1 else 0
    rw [Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_true_eq]
  simp_rw [he]
  rw [show (∑ i : Fin (2 ^ n), f (D ∘ finFunctionFinEquiv.symm i)) =
    ∑ g : Fin n → Fin 2, f (D ∘ g) from finFunctionFinEquiv.symm.sum_comp (fun g ↦ f (D ∘ g))]
  apply Finset.sum_bij (fun g _ ↦ D ∘ g)
  · intro g _
    apply Fintype.mem_piFinset.mpr
    intro k
    exact Finset.mem_map.mpr ⟨g k, Finset.mem_univ _, rfl⟩
  · intro a _ b _ hab
    funext k
    exact D.injective (congrFun hab k)
  · intro x hx
    have hx := Fintype.mem_piFinset.mp hx
    have hx : ∀ k, ∃ a : Fin 2, D a = x k := fun k ↦ by
      obtain ⟨a, _, ha⟩ := Finset.mem_map.mp (hx k)
      exact ⟨a, ha⟩
    choose g hg using hx
    exact ⟨g, Finset.mem_univ _, funext hg⟩
  · intro _ _
    rfl
/-- Boolean coordinates enumerate exactly the embedded domain. -/
theorem booleanDomain_apply (i : Fin 2) : booleanDomain i = if i.val = 1 then 1 else 0 := by
  fin_cases i <;> rfl

/-- List-indexed prefix coordinates recover the original prefix. -/
theorem ofFn_getD (χ : List E) : List.ofFn (fun k : Fin χ.length ↦ χ.getD k.val 0) = χ := by
  have h : (fun k : Fin χ.length ↦ χ.getD k.val 0) = fun k : Fin χ.length ↦ χ[k.val] := by
    funext k
    exact List.getD_eq_getElem _ _ k.isLt
  rw [h, List.ofFn_getElem]
/-- Evaluation through the sumcheck oracle is polynomial evaluation. -/
theorem behavior_eval (n d : ℕ) (p : Sumcheck.Spec.OracleStatement E n d ()) (r : Fin n → E) :
    (polynomialFamily E n d).behaviorOfRealizations (fun _ ↦ p) ⟨(), r⟩ =
      MvPolynomial.eval r p.val := by rfl
set_option backward.isDefEq.respectTransparency false in
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000 in
/-- The retained scalar reduction is ArkLib's closed polynomial claim. -/
theorem reduced_core_iff {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E)
    (q : Stack prog) (χ : List E) (hlen : χ.length ≤ l.maxHeight) (current : E) :
    reduced l o ξ χ current q ↔
      closedRelation E l.maxHeight 3 booleanDomain ⟨χ.length, by omega⟩
        ⟨⟨current, fun k ↦ χ.getD k.val 0⟩,
          (polynomialFamily E l.maxHeight 3).behaviorOfRealizations (fun _ ↦ summand l o ξ q)⟩ := by
  classical
  unfold reduced closedRelation
  simp only [behavior_eval]
  rw [← sum_embedded_cube (l.maxHeight - χ.length) booleanDomain booleanDomain_apply]
  rw [eq_comm]
  apply (fun (a b : E) (h : a = b) ↦ show a = current ↔ b = current from h ▸ Iff.rfl)
  apply Finset.sum_congr rfl
  intro a _
  rw [summand_eval]
  congr 1
  congr 1
  rw [List.ofFn_congr (by omega : l.maxHeight = χ.length + (l.maxHeight - χ.length))]
  simp only [Function.comp_def, Fin.cast_cast, Fin.cast_refl, id_eq, List.ofFn_fin_append, ofFn_getD]
/-- Finite-vector prefixes give the same closed-relation adapter. -/
theorem reduced_core_ofFn_iff {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E)
    (q : Stack prog) (i : Fin (l.maxHeight + 1)) (stmt : Sumcheck.Spec.StatementRound E l.maxHeight i) :
    reduced l o ξ (List.ofFn stmt.challenges) stmt.target q ↔
      closedRelation E l.maxHeight 3 booleanDomain i
        ⟨stmt, (polynomialFamily E l.maxHeight 3).behaviorOfRealizations (fun _ ↦ summand l o ξ q)⟩ := by
  have h := reduced_core_iff l o ξ q (List.ofFn stmt.challenges)
    (by simp only [List.length_ofFn]; omega) stmt.target
  have hi : (⟨(List.ofFn stmt.challenges).length, by simp only [List.length_ofFn]; omega⟩ :
      Fin (l.maxHeight + 1)) = i := Fin.ext List.length_ofFn
  have he (j : Fin (l.maxHeight + 1)) (hj : j = i)
      (p : Fin j.val → E)
      (hp : ∀ k : Fin j.val, p k = stmt.challenges ⟨k.val, by have := k.isLt; have := congrArg Fin.val hj; omega⟩) :
      closedRelation E l.maxHeight 3 booleanDomain j
        ⟨⟨stmt.target, p⟩, (polynomialFamily E l.maxHeight 3).behaviorOfRealizations (fun _ ↦ summand l o ξ q)⟩ ↔
      closedRelation E l.maxHeight 3 booleanDomain i
        ⟨stmt, (polynomialFamily E l.maxHeight 3).behaviorOfRealizations (fun _ ↦ summand l o ξ q)⟩ := by
    subst j
    have hfun : p = stmt.challenges := funext hp
    rw [hfun]
  exact h.trans (he _ hi _ (fun k ↦ by
    rw [List.getD_eq_getElem _ _ k.isLt, List.getElem_ofFn]))
/-- Boolean cube coordinates in low-first list order. -/
def cubeList {n : ℕ} (x : Fin n → Fin 2) : List E := List.ofFn fun k ↦ (x k).val
/-- Boolean coordinate reversal is an involutive cube permutation. -/
def reverseCube (n : ℕ) : (Fin n → Fin 2) ≃ (Fin n → Fin 2) where
  toFun x k := x k.rev
  invFun x k := x k.rev
  left_inv x := funext fun k ↦ by dsimp only; rw [Fin.rev_rev]
  right_inv x := funext fun k ↦ by dsimp only; rw [Fin.rev_rev]
/-- Integer cube indices give the same coordinate lists. -/
theorem cubeList_index (n : ℕ) (i : Fin (2 ^ n)) :
    cubeList (finFunctionFinEquiv.symm i) = List.ofFn (fun k : Fin n ↦ bit i.val k.val) := by
  apply congrArg List.ofFn
  funext k
  exact finFunction_bits n i k
/-- Reversing a coordinate list applies the cube permutation. -/
theorem cubeList_reverse (n : ℕ) (x : Fin n → Fin 2) :
    (cubeList x).reverse = cubeList (reverseCube n x) := by
  apply List.ext_getElem
  · simp only [List.length_reverse, cubeList, List.length_ofFn]
  · intro i hi hj
    simp only [cubeList, List.getElem_reverse, List.length_ofFn, List.getElem_ofFn,
      reverseCube, Equiv.coe_fn_mk, Fin.rev]
    apply congrArg (fun j : Fin n ↦ ((x j).val : E))
    apply Fin.ext
    change n - 1 - i = n - (i + 1)
    omega
/-- Coordinate reversal permutes a Boolean sum. -/
theorem sum_bits_reverse (n : ℕ) (f : List E → E) :
    (∑ i : Fin (2 ^ n), f (List.ofFn (fun k : Fin n ↦ bit i.val k.val)).reverse) =
      ∑ i : Fin (2 ^ n), f (List.ofFn (fun k : Fin n ↦ bit i.val k.val)) := by
  simp_rw [← cubeList_index]
  rw [finFunctionFinEquiv.symm.sum_comp (fun x ↦ f (cubeList x).reverse),
    finFunctionFinEquiv.symm.sum_comp (fun x ↦ f (cubeList x))]
  simp_rw [cubeList_reverse]
  exact (reverseCube n).sum_comp (fun x ↦ f (cubeList x))
/-- Low coordinates of a split cube point are the low cube point. -/
theorem bits_cubeIndex_take (h k : ℕ) (i : Fin (2 ^ h)) (j : Fin (2 ^ k)) :
    (List.ofFn fun a : Fin (h + k) ↦ bit (Algebra.cubeIndex i j).val a.val).take h =
      List.ofFn fun a : Fin h ↦ bit i.val a.val := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_ofFn]; omega
  · intro a ha hb
    simp only [List.getElem_take, List.getElem_ofFn, bit, Algebra.testBit_cubeIndex,
      show a < h from by simpa only [List.length_ofFn] using hb, ↓reduceIte]
/-- High-coordinate all-one back-loading has total Boolean weight one. -/
theorem sum_high_bits (k : ℕ) : (∑ j : Fin (2 ^ k), ∏ a : Fin k, bit j.val a.val) = (1 : E) := by
  have h := mle_const k (1 : E) (List.replicate k 1)
  have hz (a : Fin k) : (List.replicate k (1 : E)).getD a.val 0 = 1 := by
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_replicate] using a.isLt), List.getElem_replicate]
  unfold mle at h
  simp_rw [hz] at h
  simpa only [eqFactor, sub_self, zero_mul, one_mul, zero_add] using h
/-- Back-loading sums out high coordinates and leaves the low equality-weighted extension. -/
theorem backload_sum (h k : ℕ) (ζ : List E) (f : List E → E) :
    (∑ x : Fin (2 ^ (h + k)),
      ((∏ a : Fin h, eqFactor (ζ.getD a.val 0) (bit x.val a.val)) *
        ∏ a : Fin k, bit x.val (h + a.val)) *
          f ((List.ofFn fun a : Fin (h + k) ↦ bit x.val a.val).take h)) =
      mle h (fun i ↦ f (List.ofFn fun a : Fin h ↦ bit i a.val)) ζ := by
  rw [Algebra.sum_cube_split]
  simp_rw [bits_cubeIndex_take]
  have hlo (i : Fin (2 ^ h)) (j : Fin (2 ^ k)) (a : Fin h) :
      bit (Algebra.cubeIndex i j).val a.val = bit i.val a.val := by
    simp only [bit, Algebra.testBit_cubeIndex, a.isLt, ↓reduceIte]
  have hhi (i : Fin (2 ^ h)) (j : Fin (2 ^ k)) (a : Fin k) :
      bit (Algebra.cubeIndex i j).val (h + a.val) = bit j.val a.val := by
    simp only [bit, Algebra.testBit_cubeIndex, Nat.not_lt.mpr (Nat.le_add_right _ _),
      ↓reduceIte, Nat.add_sub_cancel_left]
  simp_rw [hlo, hhi]
  rw [Finset.sum_comm]
  unfold mle
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_high_bits, mul_one]
  exact mul_comm _ _
/-- High-coordinate product with its dimension as an explicit argument. -/
def highBits (h k i : ℕ) : E := ∏ a : Fin k, bit i (h + a.val)
/-- The equality and high-coordinate monomial weights on an ambient cube. -/
def backloadCube (m h : ℕ) (ζ : List E) (f : List E → E) : E :=
  ∑ x : Fin (2 ^ m),
    ((∏ a : Fin h, eqFactor (ζ.getD a.val 0) (bit x.val a.val)) *
      highBits h (m - h) x.val) *
        f ((List.ofFn fun a : Fin m ↦ bit x.val a.val).take h)
/-- Back-loading works at every table height below the ambient height. -/
theorem backloadCube_eq (m h : ℕ) (hh : h ≤ m) (ζ : List E) (f : List E → E) :
    backloadCube m h ζ f = mle h (fun i ↦ f (List.ofFn fun a : Fin h ↦ bit i a.val)) ζ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hh
  unfold backloadCube
  rw [Nat.add_sub_cancel_left]
  exact backload_sum h k ζ f
/-- The Boolean cube sum of a table's summand share is its row-value extension. -/
theorem table_cube_sum {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E)
    (q : Stack prog) (t : Fin 6) :
    (∑ i : Fin (2 ^ l.maxHeight),
      tableWeight l o t (List.ofFn fun k : Fin l.maxHeight ↦ bit i.val k.val) *
        rowValue prog l o ξ t (fun c ↦ column q l t c
          ((List.ofFn fun k : Fin l.maxHeight ↦ bit i.val k.val).take (l.height t)))) =
      mle (l.height t) (fun i ↦ rowValue prog l o ξ t
        (fun c ↦ ofK (((q.rows t)[i]?.getD #[])[c]?.getD 0))) o.point := by
  have hw (i : Fin (2 ^ l.maxHeight)) :
      tableWeight l o t (List.ofFn fun k : Fin l.maxHeight ↦ bit i.val k.val) =
        (∏ a : Fin (l.height t), eqFactor (o.point.getD a.val 0) (bit i.val a.val)) *
        ∏ a : Fin (l.maxHeight - l.height t), bit i.val (l.height t + a.val) := by
    unfold tableWeight
    apply congrArg₂ (fun a b : E ↦ a * b)
    · apply Finset.prod_congr rfl
      intro a _
      rw [List.getD_eq_getElem (List.ofFn fun k : Fin l.maxHeight ↦ bit i.val k.val) 0 (by simpa only [List.length_ofFn] using a.isLt.trans_le (l.height_le_maxHeight t)), List.getElem_ofFn]
    · apply Finset.prod_congr rfl
      intro a _
      rw [List.getD_eq_getElem (List.ofFn fun k : Fin l.maxHeight ↦ bit i.val k.val) 0 (by have := a.isLt; have := l.height_le_maxHeight t; simp only [List.length_ofFn]; omega), List.getElem_ofFn]
  simp_rw [hw]
  rw [show (∑ i : Fin (2 ^ l.maxHeight),
      ((∏ a : Fin (l.height t), eqFactor (o.point.getD a.val 0) (bit i.val a.val)) *
      ∏ a : Fin (l.maxHeight - l.height t), bit i.val (l.height t + a.val)) *
      rowValue prog l o ξ t (fun c ↦ column q l t c
        ((List.ofFn fun k : Fin l.maxHeight ↦ bit i.val k.val).take (l.height t)))) =
      backloadCube l.maxHeight (l.height t) o.point (fun z ↦ rowValue prog l o ξ t
        (fun c ↦ column q l t c z)) from rfl,
    backloadCube_eq _ _ (l.height_le_maxHeight t)]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun x : E ↦ x * ∏ k : Fin (l.height t), eqFactor (o.point.getD k.val 0) (bit i.val k.val))
  apply congrArg (rowValue prog l o ξ t)
  funext c
  exact mle_bits _ _ i
/-- The full Boolean summand sum is the xi batch of riders and bus forms. -/
theorem summand_cube_sum {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E) (q : Stack prog) :
    (∑ i : Fin (2 ^ l.maxHeight),
      summandValue l o ξ q (List.ofFn (fun k : Fin l.maxHeight ↦ bit i.val k.val)).reverse) =
      ∑ t : Fin 6, mle (l.height t) (fun i ↦ rowValue prog l o ξ t
        (fun c ↦ ofK (((q.rows t)[i]?.getD #[])[c]?.getD 0))) o.point := by
  rw [sum_bits_reverse]
  unfold summandValue
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ ↦ table_cube_sum l o ξ q t

/-- Constraint counts sum to the batch's declared constraint length. -/
theorem constraintCount_sum : (∑ t : Fin 6, (constraints t).length) = constraintCount := by
  simp only [constraintCount, List.finRange, List.map_ofFn, Function.comp_def, List.sum_ofFn]
/-- The public constraint offset sums exactly the preceding tables. -/
theorem constraintOffset_sum (t : Fin 6) :
    constraintOffset t = ∑ j : Fin t.val, (constraints (Fin.castLE t.isLt.le j)).length := by
  unfold constraintOffset
  have h : ((List.finRange 6).take t.val).map (fun j ↦ (constraints j).length) =
      List.ofFn (fun j : Fin t.val ↦ (constraints (Fin.castLE t.isLt.le j)).length) := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_take, List.length_finRange, List.length_ofFn]
      exact Nat.min_eq_left t.isLt.le
    · intro i hi hj
      simp only [List.getElem_map, List.getElem_take, List.getElem_finRange, List.getElem_ofFn]
      rfl
  rw [h, List.sum_ofFn]
/-- Consecutive constraint powers enumerate every table's residuals exactly once. -/
noncomputable def constraintPosition : (Σ t : Fin 6, Fin (constraints t).length) ≃ Fin constraintCount :=
  finSigmaFinEquiv.trans (finCongr constraintCount_sum)
/-- The batch enumeration has exactly the specification's offset-plus-index exponent. -/
theorem constraintPosition_val (p : Σ t : Fin 6, Fin (constraints t).length) :
    (constraintPosition p).val = constraintOffset p.1 + p.2.val := by
  simp only [constraintPosition, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply,
    constraintOffset_sum]

/-- A constraint debt at its table-and-index position. -/
noncomputable def constraintDebt {prog : Program} (l : Layout) (o : Bus.Output) (q : Stack prog)
    (p : Σ t : Fin 6, Fin (constraints t).length) : E :=
  GrandProduct.rider l q p.1 (constraints p.1)[p.2] (o.point.take (l.height p.1))
/-- All constraint and bus debts in their consecutive xi-power order. -/
noncomputable def debtValues {prog : Program} (l : Layout) (o : Bus.Output) (q : Stack prog) : Fin (constraintCount + 3) → E :=
  Fin.append (fun j ↦ constraintDebt l o q (constraintPosition.symm j))
    (fun side ↦ (∑ t : Fin 6, mle (l.height t) (fun i ↦ Bus.tableForm prog l o.alpha o.beta o.point side t
      (fun c ↦ ofK (((q.rows t)[i]?.getD #[])[c]?.getD 0))) (o.point.take (l.height t))) - o.remainders side)
/-- The fixed polynomial whose roots are false xi batches. -/
noncomputable def debtPolynomial {prog : Program} (l : Layout) (o : Bus.Output) (q : Stack prog) : Polynomial E :=
  GrandProduct.messagePolynomial (constraintCount + 2) (debtValues l o q)
/-- The xi polynomial has degree at most the largest transmitted power. -/
theorem debtPolynomial_degree {prog : Program} (l : Layout) (o : Bus.Output) (q : Stack prog) :
    (debtPolynomial l o q).natDegree ≤ constraintCount + 2 :=
  GrandProduct.messagePolynomial_degree _ _
/-- A debt polynomial vanishes identically exactly when all its debts vanish. -/
theorem debtPolynomial_eq_zero_iff {prog : Program} (l : Layout) (o : Bus.Output) (q : Stack prog) :
    debtPolynomial l o q = 0 ↔ ∀ i, debtValues l o q i = 0 := by
  constructor
  · intro h i
    have hc := GrandProduct.messagePolynomial_coeff (constraintCount + 2) (debtValues l o q) i
    rw [show GrandProduct.messagePolynomial (constraintCount + 2) (debtValues l o q) = 0 from h,
      Polynomial.coeff_zero] at hc
    exact hc.symm
  · intro h
    unfold debtPolynomial GrandProduct.messagePolynomial
    simp only [h, Polynomial.C_0, zero_mul, Finset.sum_const_zero]
/-- Constraint positions recover every authored residual rider. -/
theorem constraint_debts_zero_iff {prog : Program} (l : Layout) (o : Bus.Output) (q : Stack prog) :
    (∀ j : Fin constraintCount, constraintDebt l o q (constraintPosition.symm j) = 0) ↔ Bus.RidersAt l o q := by
  constructor
  · intro h t C hC
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hC
    have hp := h (constraintPosition ⟨t, ⟨i, hi⟩⟩)
    rw [Equiv.symm_apply_apply] at hp
    exact hp
  · intro h j
    exact h _ _ (List.getElem_mem _)
/-- The complete debt vector vanishes exactly when riders and all three bus debts hold. -/
theorem debtValues_zero_iff {prog : Program} (l : Layout) (o : Bus.Output) (q : Stack prog) :
    (∀ i, debtValues l o q i = 0) ↔
      Bus.RidersAt l o q ∧ ∀ side, o.remainders side = ∑ t : Fin 6,
        mle (l.height t) (fun i ↦ Bus.tableForm prog l o.alpha o.beta o.point side t
          (fun c ↦ ofK (((q.rows t)[i]?.getD #[])[c]?.getD 0))) (o.point.take (l.height t)) := by
  unfold debtValues
  rw [Fin.forall_fin_add]
  simp only [Fin.append_left, Fin.append_right, sub_eq_zero]
  rw [constraint_debts_zero_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ eq_comm
/-- Constraint enumeration preserves the offset powers in xi. -/
theorem constraint_batch_sum {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E) (q : Stack prog) :
    (∑ j : Fin constraintCount, ξ ^ j.val *
      constraintDebt l o q (constraintPosition.symm j)) =
      ∑ t : Fin 6, ∑ i : Fin (constraints t).length, ξ ^ (constraintOffset t + i.val) *
        GrandProduct.rider l q t (constraints t)[i] (o.point.take (l.height t)) := by
  rw [← constraintPosition.sum_comp]
  simp only [Equiv.symm_apply_apply, constraintPosition_val]
  exact Fintype.sum_sigma _
/-- The cube sum minus the claimed target evaluates the fixed debt polynomial. -/
theorem debtPolynomial_eval {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E) (q : Stack prog) :
    (debtPolynomial l o q).eval ξ =
      (∑ i : Fin (2 ^ l.maxHeight), summandValue l o ξ q
        (List.ofFn (fun k : Fin l.maxHeight ↦ bit i.val k.val)).reverse) - target o ξ := by
  rw [summand_cube_sum]
  have ht (t : Fin 6) :
      mle (l.height t) (fun i ↦ rowValue prog l o ξ t
        (fun c ↦ ofK (((q.rows t)[i]?.getD #[])[c]?.getD 0))) o.point =
      (∑ i : Fin (constraints t).length, ξ ^ (constraintOffset t + i.val) *
        GrandProduct.rider l q t (constraints t)[i] (o.point.take (l.height t))) +
      ∑ side : Fin 3, ξ ^ (constraintCount + side.val) * mle (l.height t)
        (fun i ↦ Bus.tableForm prog l o.alpha o.beta o.point side t
          (fun c ↦ ofK (((q.rows t)[i]?.getD #[])[c]?.getD 0))) (o.point.take (l.height t)) := by
    unfold rowValue
    rw [mle_add, mle_sum, mle_sum]
    simp_rw [mle_smul]
    apply congrArg₂ (fun x y : E ↦ x + y)
    · apply Finset.sum_congr rfl
      intro i _
      unfold GrandProduct.rider
      rw [LeanVmSecurity.Protocol.mle_take]
    · apply Finset.sum_congr rfl
      intro side _
      rw [LeanVmSecurity.Protocol.mle_take]
  simp_rw [ht]
  unfold debtPolynomial
  rw [GrandProduct.messagePolynomial_eval]
  change (∑ i : Fin (constraintCount + 3), debtValues l o q i * ξ ^ i.val) = _
  rw [Fin.sum_univ_add]
  simp only [debtValues, Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [show (∑ i : Fin constraintCount, constraintDebt l o q (constraintPosition.symm i) * ξ ^ i.val) =
      ∑ t : Fin 6, ∑ i : Fin (constraints t).length, ξ ^ (constraintOffset t + i.val) *
        GrandProduct.rider l q t (constraints t)[i] (o.point.take (l.height t)) from by
    simp_rw [mul_comm]; exact constraint_batch_sum l o ξ q]
  simp only [Finset.sum_add_distrib, target]
  have hb : (∑ side : Fin 3, (∑ t : Fin 6, mle (l.height t)
        (fun i ↦ Bus.tableForm prog l o.alpha o.beta o.point side t
          (fun c ↦ ofK (((q.rows t)[i]?.getD #[])[c]?.getD 0))) (o.point.take (l.height t))) * ξ ^ (constraintCount + side.val)) =
      ∑ t : Fin 6, ∑ side : Fin 3, ξ ^ (constraintCount + side.val) * mle (l.height t)
        (fun i ↦ Bus.tableForm prog l o.alpha o.beta o.point side t
          (fun c ↦ ofK (((q.rows t)[i]?.getD #[])[c]?.getD 0))) (o.point.take (l.height t)) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun side _ ↦ mul_comm _ _
  have hr : (∑ side : Fin 3, o.remainders side * ξ ^ (constraintCount + side.val)) =
      ∑ side : Fin 3, ξ ^ (constraintCount + side.val) * o.remainders side :=
    Finset.sum_congr rfl fun side _ ↦ mul_comm _ _
  rw [hb, hr]
  ring
/-- Every round annotation starts at its scalar claim relation. -/
theorem roundsLabels_input_eq {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E)
    (n : ℕ) (χ : List E) (current : E) (active : Bool) :
    Retained.input (roundsLabels (prog := prog) l o ξ n χ current active) = roundRelation l o ξ χ current active := by
  cases n <;> rfl

/-- A false vector of AIR and bus debts survives xi batching only at a root of degree at most B+2. -/
theorem xi_local_le {prog : Program} (l : Layout) (o : Bus.Output) (q₀ : Stack prog) :
    Pr{let ξ ← ($ᵗ E)}[RoundExtractor.badChallenge (extractor l o q₀) ξ] ≤
      overE (constraintCount + 2) :=by
  classical
  have next (ξ : E) (bad : RoundExtractor.badChallenge (extractor l o q₀) ξ) :
      ¬ Bus.Terminal l o q₀ ∧ (o.active = true ∧ sideRelation l o q₀) ∧
        (debtPolynomial l o q₀).eval ξ = 0 := by
    change ∃ q, ¬ (q = q₀ ∧ Bus.Terminal l o q) ∧ q = q₀ ∧
      Retained.input (roundsLabels l o ξ l.maxHeight [] (target o ξ) o.active) q at bad
    obtain ⟨q, wrong, rfl, good⟩ := bad
    rw [roundsLabels_input_eq] at good
    obtain ⟨active, side, scalar⟩ := good
    refine ⟨fun h ↦ wrong ⟨rfl, h⟩, ⟨active, side⟩, ?_⟩
    rw [debtPolynomial_eval]
    apply sub_eq_zero.mpr
    exact (show target o ξ = _ from scalar).symm
  by_cases hzero : debtPolynomial l o q₀ = 0
  · apply le_trans (prEvent_mono _ _ (fun _ ↦ False) fun ξ bad ↦ ?_)
    · simp only [prEvent_false, zero_le]
    · obtain ⟨wrong, ⟨active, fits, point, claims⟩, _⟩ := next ξ bad
      obtain ⟨riders, debts⟩ := (debtValues_zero_iff l o q₀).mp ((debtPolynomial_eq_zero_iff l o q₀).mp hzero)
      exact wrong ⟨active, fits, point, riders, claims, debts⟩
  · have bound := sumcheck_polynomial_eval_eq_le (constraintCount + 2)
      (debtPolynomial l o q₀) 0 hzero (debtPolynomial_degree l o q₀)
      (by simp only [Polynomial.natDegree_zero]; omega)
    simp only [Polynomial.eval_zero] at bound
    exact (prEvent_mono _ _ _ fun ξ bad ↦ (next ξ bad).2.2).trans bound


/-- Every compressed cubic round has fixed-prefix error 3/card E, with the same retained stack. -/
theorem round_local_le {prog : Program} (l : Layout) (o : Bus.Output) (q₀ : Stack prog)
    (ξ : E) (n : ℕ) (χ : List E) (current : E) (active : Bool) (message : Message)
    (hlen : χ.length + (n + 1) = l.maxHeight) :
    Pr{let r ← Sumcheck.Interaction.Knowledge.nextChallenge messageOps current message}[
      RoundExtractor.badChallenge
        ((Retained.extractor q₀ (roundsLabels l o ξ (n + 1) χ current active) message).2.2) r] ≤
        overE 3 := by
  classical
  let valid := fun q : Stack prog ↦ q = q₀ ∧ sideRelation l o q
  let stmt : Sumcheck.Spec.StatementRound E l.maxHeight ⟨χ.length, by omega⟩ :=
    ⟨current, fun k ↦ χ.getD k.val 0⟩
  have binding : Sumcheck.Interaction.Knowledge.BindsSummand valid
      (summand l o ξ) (summand l o ξ q₀) := fun q h ↦ congrArg (summand l o ξ) h.1
  have bound := Sumcheck.Interaction.Knowledge.local_badChallenge_le messageOps booleanDomain
    messageModel valid (summand l o ξ) (summand l o ξ q₀) binding n χ.length hlen stmt active message
  apply le_trans (prEvent_mono _ _ _ ?_) bound
  intro choice bad
  cases choice with
  | none =>
    obtain ⟨q, _, good⟩ := bad
    exact good.2.elim
  | some r =>
    change ∃ q : Stack prog, ¬ (q = q₀ ∧ roundRelation l o ξ χ current active q) ∧
      q = q₀ ∧ Retained.input (roundsLabels l o ξ n (χ ++ [r])
        (messageOps.evaluate current message r) (active && messageOps.accept current message)) q at bad
    obtain ⟨q, bad, same, good⟩ := bad
    have hg : Retained.input (roundsLabels (prog := prog) l o ξ n (χ ++ [r])
        (messageOps.evaluate current message r) (active && messageOps.accept current message)) =
        roundRelation l o ξ (χ ++ [r]) (messageOps.evaluate current message r)
          (active && messageOps.accept current message) := by cases n <;> rfl
    rw [hg] at good
    obtain ⟨ha, side, reducedNext⟩ := good
    change ∃ q : Stack prog,
      ¬ (Sumcheck.Interaction.Knowledge.claimState booleanDomain valid (summand l o ξ)
        ⟨χ.length, by omega⟩ stmt active).holds q ∧
      (Sumcheck.Interaction.Knowledge.claimState booleanDomain valid (summand l o ξ)
        ⟨χ.length + 1, by omega⟩
        ⟨messageOps.evaluate current message r, Fin.snoc stmt.challenges r⟩
        (active && messageOps.accept current message)).holds q
    refine ⟨q, ?_, ha, ⟨same, side⟩, ?_⟩
    · rintro ⟨active, valid, related⟩
      exact bad ⟨valid.1, active, valid.2, (reduced_core_iff l o ξ q χ (by omega) current).mpr related⟩
    · have h := reduced_core_ofFn_iff l o ξ q ⟨χ.length + 1, by omega⟩
        ⟨messageOps.evaluate current message r, Fin.snoc stmt.challenges r⟩
      have hp : List.ofFn (Fin.snoc stmt.challenges r) = χ ++ [r] := by
        rw [List.ofFn_succ_last]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, stmt, ofFn_getD]
      rw [hp] at h
      exact h.mp reducedNext

/-- The initial cubic state agrees with ArkLib's closed-relation state, retaining the boundary side relation. -/
theorem core_state_iff {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E)
    (q₀ q : Stack prog) :
    (Retained.state q₀ (roundRelation l o ξ [] (target o ξ) o.active)).holds q ↔
      sideRelation l o q ∧
        (Sumcheck.Interaction.Knowledge.claimState booleanDomain (fun w ↦ w = q₀)
          (summand l o ξ) ⟨0, by omega⟩ (initialStatement l o ξ) o.active).holds q := by
  have hr := reduced_core_iff l o ξ q [] (by simp only [List.length_nil, Nat.zero_le]) (target o ξ)
  change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
  constructor
  · rintro ⟨same, active, side, reduced⟩
    exact ⟨side, active, same, hr.mp reduced⟩
  · rintro ⟨side, active, same, closed⟩
    exact ⟨same, active, side, hr.mpr closed⟩

/-- A zero-dimensional remaining cube has one assignment. -/
theorem remaining_cube_zero (n : ℕ) (hn : n = 0) (f : List E → E) (χ : List E) :
    (∑ i : Fin (2 ^ n), f (χ ++ List.ofFn (fun k : Fin n ↦ bit i.val k.val))) = f χ := by
  subst n
  simp only [List.ofFn_zero, List.append_nil]
  change (∑ _ : Fin 1, f χ) = f χ
  exact Fin.sum_univ_one _
/-- The final table values preserve the retained scalar claim. -/
theorem rounds_prover_preserving {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E)
    (q₀ : Stack prog) (n : ℕ) (χ : List E) (current : E) (active : Bool)
    (hlen : χ.length + n = l.maxHeight) :
    (Retained.extractor q₀ (roundsLabels l o ξ n χ current active)).IsProverPreserving
      (roundsProtocol n).roles := by
  induction n generalizing χ current active with
  | zero =>
    refine ⟨?_, fun _ ↦ trivial⟩
    intro vals _ q known
    change q = q₀ ∧ Terminal l ⟨o, finalClaims l χ.reverse vals,
      active && decide (formula prog l o ξ χ.reverse vals = current)⟩ q at known
    obtain ⟨same, checks, fits, point, boundary, columns⟩ := known
    obtain ⟨ha, hc⟩ := Bool.and_eq_true_iff.mp checks
    refine ⟨same, ha, ⟨fits, point, boundary⟩, ?_⟩
    change reduced l o ξ χ current q
    unfold reduced
    have hr : l.maxHeight - χ.length = 0 := by omega
    rw [remaining_cube_zero _ hr (fun z ↦ summandValue l o ξ q z.reverse) χ]
    exact (of_decide_eq_true hc).symm.trans
      (formula_eq_summandValue l q o ξ χ.reverse vals columns)
  | succ n ih =>
    refine ⟨fun _ _ known ↦ known, fun message ↦ ⟨?_, ?_⟩⟩
    · intro choice impossible
      cases impossible
    · intro choice
      cases choice with
      | none => trivial
      | some r =>
        apply ih
        simp only [List.length_append, List.length_singleton]
        omega
/-- The final value message creates no knowledge under identity backward maps. -/
theorem prover_preserving {prog : Program} (l : Layout) (o : Bus.Output) (q₀ : Stack prog) :
    (extractor l o q₀).IsProverPreserving (protocol l).roles := by
  refine ⟨?_, fun ξ ↦ rounds_prover_preserving l o ξ q₀ l.maxHeight [] (target o ξ) o.active (by simp only [List.length_nil, Nat.zero_add])⟩
  intro ξ impossible
  cases impossible

/-- Every retained cubic-round prefix satisfies the inherited local challenge bound. -/
theorem rounds_locally_bounded {prog : Program} (l : Layout) (o : Bus.Output) (q₀ : Stack prog)
    (ξ : E) (n : ℕ) (χ : List E) (current : E) (active : Bool)
    (hlen : χ.length + n = l.maxHeight) :
    (Retained.extractor q₀ (roundsLabels l o ξ n χ current active)).IsLocallyBounded
      (roundsProtocol n).roles (roundsChallenges n current) := by
  induction n generalizing χ current active with
  | zero => intro vals; trivial
  | succ n ih =>
    intro message
    constructor
    · rw [_root_.RoundByRound.GameFamily.isBounded_iff]
      intro _ _
      exact round_local_le l o q₀ ξ n χ current active message hlen
    · intro choice
      cases choice with
      | none => trivial
      | some r =>
        apply ih
        simp only [List.length_append, List.length_singleton]
        omega
/-- All authored table prefixes satisfy the xi and compressed-cubic local bounds. -/
theorem locally_bounded {prog : Program} (l : Layout) (o : Bus.Output) (q₀ : Stack prog) :
    (extractor l o q₀).IsLocallyBounded (protocol l).roles (challenges l o) := by
  constructor
  · rw [_root_.RoundByRound.GameFamily.isBounded_iff]
    intro _ _
    exact xi_local_le l o q₀
  · intro ξ
    exact rounds_locally_bounded l o q₀ ξ l.maxHeight [] (target o ξ) o.active
      (by simp only [List.length_nil, Nat.zero_add])

/-- Named six-table certificate with an equality-bound committed-stack witness. -/
noncomputable def certificate {prog : Program} (l : Layout) (o : Bus.Output) (q₀ : Stack prog) :
    KnowledgeCertificate (protocol l).tree (protocol l).roles
      (Retained.state q₀ (Bus.Terminal l o)) where
  extractor := extractor l o q₀
  challenges := challenges l o
  prover_preserving := prover_preserving l o q₀
  local_bound := locally_bounded l o q₀

/-- Total table error: xi batching plus one degree-three error per maximum-height round. -/
noncomputable def error (l : Layout) : ENNReal := overE (constraintCount + 2 + 3 * l.maxHeight)

/-- Each compressed cubic round consumes three units of the field-size denominator. -/
theorem rounds_budget (n : ℕ) (current : E) :
    Retained.Budget (roundsProtocol n).roles (roundsChallenges n current) (overE (3 * n)) := by
  induction n generalizing current with
  | zero => intro vals; trivial
  | succ n ih =>
    intro message
    refine ⟨overE (3 * n), le_of_eq ?_, ?_⟩
    · simp only [roundsChallenges, Nat.mul_succ, overE_add]
      exact add_comm _ _
    · intro choice
      cases choice with
      | none => trivial
      | some r => exact ih _

/-- The table schedule charges the xi degree plus all cubic round errors. -/
theorem challenges_budget (l : Layout) (o : Bus.Output) :
    Retained.Budget (protocol l).roles (challenges l o) (error l) := by
  refine ⟨overE (3 * l.maxHeight), le_of_eq ?_, fun ξ ↦ rounds_budget _ _⟩
  simp only [challenges, error, overE_add]

/-- The local certificate bounds extraction failure against every adaptive prover with its private coins fixed. -/
theorem knowledgeSoundness {prog : Program} (l : Layout) (o : Bus.Output) (q₀ : Stack prog)
    (prover : Retained.Strategy (protocol l).tree (protocol l).roles) :
    Pr{let path ← Retained.play (protocol l).roles (challenges l o) prover}[
      Retained.Failure (extractor l o q₀) path] ≤ error l :=
  Retained.failure_le (extractor l o q₀) (protocol l).roles (challenges l o)
    (prover_preserving l o q₀) (locally_bounded l o q₀) (error l)
    (challenges_budget l o) prover

/-- Execute the two public-coin phases in order, using the actual bus output to seed the table phase. -/
noncomputable def combinedPlay (prog : Program) (l : Layout)
    (busProver : Retained.Strategy (Bus.protocol prog l).tree (Bus.protocol prog l).roles)
    (tableProver : Bus.Output → Retained.Strategy (protocol l).tree (protocol l).roles) :
    ProbComp (Option ((Bus.protocol prog l).tree.ExecutionPath × (protocol l).tree.ExecutionPath)) := do
  let busPath ← Retained.play (Bus.protocol prog l).roles (Bus.challenges prog l) busProver
  match Bus.outputClaim prog l busPath with
  | none => return none
  | some o =>
      let tablePath ← Retained.play (protocol l).roles (challenges l o) (tableProver o)
      return some (busPath, tablePath)

/-- Both phases accepted and their final claim pool is true of the fixed committed stack. -/
def CombinedAccepted (prog : Program) (l : Layout) (q₀ : Stack prog)
    (paths : Option ((Bus.protocol prog l).tree.ExecutionPath × (protocol l).tree.ExecutionPath)) : Prop :=
  match paths with
  | none => False
  | some (busPath, tablePath) => ∃ o final,
      Bus.outputClaim prog l busPath = some o ∧ outputClaim prog l o tablePath = some final ∧
        Terminal l final q₀

/-- Current §8 bus soundness: unequal executed-row multisets pass only with the fingerprint, GKR, and table errors. The final PCS/Keccak claim pool is represented by its true terminal relation. -/
theorem unbalanced_combined_acceptance_le (prog : Program) (l : Layout) (q₀ : Stack prog)
    (hne : ¬ q₀.execution.bus.Balanced)
    (busProver : Retained.Strategy (Bus.protocol prog l).tree (Bus.protocol prog l).roles)
    (tableProver : Bus.Output → Retained.Strategy (protocol l).tree (protocol l).roles) :
    Pr{let paths ← combinedPlay prog l busProver tableProver}[
      CombinedAccepted prog l q₀ paths] ≤ Bus.error prog l + error l := by
  classical
  unfold combinedPlay
  apply le_trans (prEvent_bind_le_prEvent_add
    (Retained.play (Bus.protocol prog l).roles (Bus.challenges prog l) busProver) _
    (Retained.Failure (Bus.extractor prog l q₀)) _ (ε := error l) ?_)
  · exact add_le_add (Bus.knowledgeSoundness prog l q₀ busProver) (le_refl _)
  · intro busPath busGood
    cases hout : Bus.outputClaim prog l busPath with
    | none => simp only [prEvent_pure, CombinedAccepted, ↓reduceIte, zero_le]
    | some o =>
      simp only [bind_pure_comp, prEvent_map]
      apply le_trans (prEvent_mono _ _ (Retained.Failure (extractor l o q₀)) ?_)
      · exact knowledgeSoundness l o q₀ (tableProver o)
      · intro tablePath accepted
        change ∃ out final, Bus.outputClaim prog l busPath = some out ∧
          outputClaim prog l out tablePath = some final ∧ Terminal l final q₀ at accepted
        obtain ⟨out, final, outEq, finalEq, finalGood⟩ := accepted
        have same : out = o := Option.some.inj (outEq.symm.trans hout)
        subst out
        have endpoint : (terminalProblem prog l q₀).rel () (outputClaim prog l o tablePath) q₀ := by
          change q₀ = q₀ ∧ _
          refine ⟨rfl, ?_⟩
          rw [finalEq]
          exact finalGood
        obtain ⟨w, hw⟩ := Retained.terminal_known (terminalRelation prog l o q₀) tablePath q₀ endpoint
        refine ⟨w, hw, ?_⟩
        intro inputGood
        have hi : (Retained.state q₀ (Bus.Terminal l o)).holds q₀ := by
          rw [inputGood.1] at inputGood
          exact inputGood
        have busEndpoint : (Bus.terminalProblem prog l q₀).rel ()
            (Bus.outputClaim prog l busPath) q₀ := by
          change q₀ = q₀ ∧ _
          refine ⟨rfl, ?_⟩
          rw [hout]
          exact hi.2
        obtain ⟨v, hv⟩ := Retained.terminal_known (Bus.terminalRelation prog l q₀) busPath q₀ busEndpoint
        apply busGood
        refine ⟨v, hv, ?_⟩
        change ¬ (_ = q₀ ∧ Bus.Input l _)
        rintro ⟨eq, input⟩
        rw [eq] at input
        exact hne input.2.1

/-- Bus and table input knowledge supply all arithmetization hypotheses except the separately certified Keccak and public-input relations. -/
theorem inputs_to_satisfiedBy {prog : Program} {input : PublicInput} (l : Layout)
    (q₀ q : Stack prog) (o : Bus.Output)
    (hbus : (Retained.state q₀ (Bus.Input l)).holds q)
    (_htable : (Retained.state q₀ (Bus.Terminal l o)).holds q)
    (hk : q.execution.KeccakRowsValid) (hb : q.execution.PublicBoundary input) :
    SatisfiedBy prog input q.execution := by
  exact ⟨hbus.2.2.2.2.tableConstraints hbus.2.1, hbus.2.2.1,
    hbus.2.2.2.1, Stack.caps hbus.2.1, hk, hb⟩

/-- The same extracted stack recovers a valid execution through the existing constraints-to-execution theorem. -/
theorem inputs_to_execution {prog : Program} {input : PublicInput} (l : Layout)
    (q₀ q : Stack prog) (o : Bus.Output) (hwf : WellFormedBytecode prog)
    (hbus : (Retained.state q₀ (Bus.Input l)).holds q)
    (_htable : (Retained.state q₀ (Bus.Terminal l o)).holds q)
    (hk : q.execution.KeccakRowsValid) (hb : q.execution.PublicBoundary input) :
    ∃ trace : Trace prog, ValidExecution prog input trace ∧ AssignmentRepresents q.execution trace := by
  exact constraints_to_execution hwf (inputs_to_satisfiedBy l q₀ q o hbus _htable hk hb)

/-- Accepted bus and table endpoints recover the same semantic witness unless an actual named-extractor bad challenge occurred. PCS/Keccak supply the terminal column witness and permutation relation. -/
theorem paths_to_execution_or_bad {prog : Program} {input : PublicInput} (l : Layout)
    (q₀ : Stack prog) (busPath : (Bus.protocol prog l).tree.ExecutionPath)
    (o : Bus.Output) (hout : Bus.outputClaim prog l busPath = some o)
    (tablePath : (protocol l).tree.ExecutionPath)
    (w : ((extractor l o q₀).terminalState tablePath).Witness)
    (known : ((extractor l o q₀).terminalState tablePath).holds w)
    (hwf : WellFormedBytecode prog) (hk : q₀.execution.KeccakRowsValid)
    (hb : q₀.execution.PublicBoundary input) :
    (∃ trace : Trace prog, ValidExecution prog input trace ∧ AssignmentRepresents q₀.execution trace) ∨
      Retained.Failure (Bus.extractor prog l q₀) busPath ∨
      Retained.Failure (extractor l o q₀) tablePath := by
  classical
  by_cases htbad : Retained.Failure (extractor l o q₀) tablePath
  · exact Or.inr (Or.inr htbad)
  by_cases hbbad : Retained.Failure (Bus.extractor prog l q₀) busPath
  · exact Or.inr (Or.inl hbbad)
  have ht : (Retained.state q₀ (Bus.Terminal l o)).holds
      ((extractor l o q₀).extractWitness tablePath w) := by
    by_contra hn
    exact htbad ⟨w, known, hn⟩
  have ht₀ : (Retained.state q₀ (Bus.Terminal l o)).holds q₀ := by
    rw [ht.1] at ht
    exact ht
  have endpoint : (Bus.terminalProblem prog l q₀).rel () (Bus.outputClaim prog l busPath) q₀ := by
    change q₀ = q₀ ∧ _
    refine ⟨rfl, ?_⟩
    rw [hout]
    exact ht₀.2
  obtain ⟨v, hv⟩ := Retained.terminal_known (Bus.terminalRelation prog l q₀) busPath q₀ endpoint
  have hb₀ : (Retained.state q₀ (Bus.Input l)).holds
      ((Bus.extractor prog l q₀).extractWitness busPath v) := by
    by_contra hn
    exact hbbad ⟨v, hv, hn⟩
  rw [hb₀.1] at hb₀
  exact Or.inl (inputs_to_execution l q₀ q₀ o hwf hb₀ ht₀ hk hb)

end LeanVmSecurity.Protocol.TableSumcheck
