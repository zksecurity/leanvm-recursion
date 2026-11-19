/-
  Recursion.Seg.TableSpec

  leanVM's table sumcheck with the candidates' columns read by a column reader and the Keccak
  predicate given along the challenges.
-/

module

public import Recursion.Seg.BusSpec

/-!
# The table sumcheck on a column reader

leanVM's table sumcheck (`LeanVM.Protocol.TableSumcheck`, `EndToEnd/Front/TableArk`,
`EndToEnd/Front/TablePhase`) with the columns of a candidate read by `rd` and the Keccak predicate
given as three predicates: `ax` on the stack (`M3Instance.aux`), `axs ch` along the challenges
`ch` (`M3Instance.auxStage`) and `axAt pt` at a point (`M3Instance.auxAt`), related as leanVM's are
(`StageLaws`: before the first challenge it is `ax`, after the last it is `axAt` at the reversed
challenges, and a failing stage passes after a fresh challenge at one value at most). The proofs
are leanVM's on the reader:

* `tableSummand`, `trueValues`, `sum_tableSummand`, `trueValues_eq_claimed_iff`,
  `tableSummand_degree`, `inv`, `inv_sound`, `finalClaims_holds_iff`;
* `xi_escape`, `tableFamily`, `tableFamily_consistent`, `tableFamily_sound`, `finalValues_keep`;
* `tableSumcheckSpec`, `tablePhaseSpec`, at leanVM's fidelity `TableFid`, which reads no
  candidate.
-/

namespace Recursion.Seg

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.TableSumcheck
open CompPoly CPoly CMlPolynomialEval
open scoped NNReal ENNReal

@[expose] public section

variable {I : M3Instance} (rd : Column I.μ → (c : I.ColumnId) → Column (I.κ c))
  (ax : Column I.μ → Prop) (axs axAt : List E → Column I.μ → Prop)

/-- **The laws of the Keccak predicate along the table sumcheck**: before the first challenge it
is the predicate, after the last it is the predicate at the reversed challenges, and a failing
stage passes after a fresh challenge at one value at most. -/
structure StageLaws : Prop where
  nil : ∀ q, axs [] q ↔ ax q
  full : ∀ q (ch : List E), ch.length = I.τmax → (axs ch q ↔ axAt ch.reverse q)
  card_push_le : ∀ q (ch : List E), ch.length < I.τmax → ¬ axs ch q →
    Nat.card {x : E // axs (ch ++ [x]) q} ≤ 1

namespace Read

/-! ## The virtual polynomial -/

/-- `TableSumcheck.tableSummand` on the reader. -/
def tableSummand : Sumcheck.Virtual E (Data I) (TheOracle I) Unit I.τmax I.tableColumns where
  tables := fun ctx ↦ Seg.table I (rd (theStack ctx.1.2))
  formula := formula I

theorem evalMle_table (q : Column I.μ) (k : Fin I.tableColumns) (z : Vector E I.τmax) :
    evalMle (Seg.table I (rd q) k) z =
      eval₂Mle (rd q ⟨((columnPos I).symm k).1.1, ((columnPos I).symm k).2⟩).values
        (algebraMap K E) (I.lowPoint z ((columnPos I).symm k).1) :=
  evalMle_repeatHigh _ _ z

theorem tableValues_values (ctx : SumcheckRound.Ctx (Data I) (TheOracle I) Unit)
    (z : Vector E I.τmax) (t : I.SumcheckTables) (i : Fin (I.width t.1)) :
    tableValues I ((tableSummand rd).values ctx z) t i =
      eval₂Mle (rd (theStack ctx.1.2) ⟨t.1, i⟩).values (algebraMap K E) (I.lowPoint z t) := by
  simp only [tableValues, Sumcheck.Virtual.values, Fin.getElem_fin, Vector.getElem_ofFn,
    tableSummand]
  rw [evalMle_table, Equiv.symm_apply_apply]

/-- `TableSumcheck.constraintValue` on the reader. -/
def constraintValue (s : I.Stmt × BusOut I) (q : Column I.μ)
    (p : Σ t : I.SumcheckTables, Fin (I.constraints t.1).length) : E :=
  evalMle (virtualTable I (rd q) p.1.1 (I.constraints p.1.1)[p.2]) (I.lowPoint s.2.point p.1)

/-- `TableSumcheck.formTotal` on the reader. -/
def formTotal (s : I.Stmt × BusOut I) (q : Column I.μ) (side : Fin 3) : E :=
  ∑ t, formEval I (rd q) (s.2.forms side t) (I.lowPoint s.2.point t)

/-- `TableSumcheck.trueValues` on the reader. -/
def trueValues (s : I.Stmt × BusOut I) (q : Column I.μ) : Fin (I.B + 3) → E :=
  Fin.append (fun k ↦ constraintValue rd s q ((constraintPos I).symm k)) (formTotal rd s q)

theorem evalMle_virtualTable (q : Column I.μ) (j : Fin I.ntab) (P : CMvPolynomial (I.width j) K)
    (z : Vector E (I.τ j)) :
    evalMle (virtualTable I (rd q) j P) z =
      ∑ x, (lagrangeBasis z)[x] * ofK (P.eval (row I (rd q) j x)) := by
  rw [evalMle_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [virtualTable, mul_comm]

theorem sum_formAt (q : Column I.μ) (j : Fin I.ntab) (f : I.Form j) (z : Vector E (I.τ j)) :
    ∑ x, (lagrangeBasis z)[x] * formAt f (fun i ↦ ofK (row I (rd q) j x i)) =
      formEval I (rd q) f z := by
  induction f with
  | nil => simp [formAt, formEval]
  | cons p f ih =>
    simp only [formAt, formEval, List.map_cons, List.sum_cons] at ih ⊢
    rw [← ih, evalMle_virtualTable, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [evalRow_ofK]
    ring

theorem weightedCubeSum_table (x : Data I) (o : ∀ i, TheOracle I i) (t : I.SumcheckTables) :
    weightedCubeSum (fun _ ↦ ((1 : E), (1 : E))) (fun z ↦
        prodWeight (TableSumcheck.tableWeights I x.1.2.point t) z *
          rowValue I x t (tableValues I ((tableSummand rd).values ((x, o), ()) z) t)) =
      (∑ i, x.2 ^ (constraintPos I ⟨t, i⟩ : ℕ) * constraintValue rd x.1 (theStack o) ⟨t, i⟩) +
        ∑ s : Fin 3, x.2 ^ (I.B + s.val) *
          formEval I (rd (theStack o)) (x.1.2.forms s t) (I.lowPoint x.1.2.point t) := by
  rw [weightedCubeSum_one_prodWeight]
  have hv : (fun z ↦ rowValue I x t (tableValues I ((tableSummand rd).values ((x, o), ()) z) t)) =
      fun z ↦ (fun y ↦ rowValue I x t fun i ↦
        eval₂Mle (rd (theStack o) ⟨t.1, i⟩).values (algebraMap K E) y)
          (lowCoords (I.τ_le_τmax t) z) := by
    funext z
    congr 1
    funext i
    exact tableValues_values rd _ z t i
  rw [hv, weightedCubeSum_lowCoords (I.τ_le_τmax t) _
    (fun b hb ↦ by simp [TableSumcheck.tableWeights, not_lt.mpr hb]) (fun y ↦ rowValue I x t fun i ↦
      eval₂Mle (rd (theStack o) ⟨t.1, i⟩).values (algebraMap K E) y)]
  have hw : (fun a : Fin (I.τ t.1) ↦
      TableSumcheck.tableWeights I x.1.2.point t (Fin.castLE (I.τ_le_τmax t) a)) =
      fun a : Fin (I.τ t.1) ↦
        (1 - (I.lowPoint x.1.2.point t)[a], (I.lowPoint x.1.2.point t)[a]) := by
    funext a
    have h : (I.lowPoint x.1.2.point t)[a] = x.1.2.point[a.val]'(a.isLt.trans_le (I.τ_le_τmax t)) :=
      getElem_lowCoords (I.τ_le_τmax t) _ a.isLt
    simp only [TableSumcheck.tableWeights, Fin.val_castLE, a.isLt, ite_true, Fin.getElem_fin, h]
  rw [hw, weightedCubeSum_eq]
  have hrow : ∀ (y : Fin (2 ^ I.τ t.1)) (i : Fin (I.width t.1)),
      eval₂Mle (rd (theStack o) ⟨t.1, i⟩).values (algebraMap K E) (boolVec y) =
        ofK (row I (rd (theStack o)) t.1 y i) := fun y i ↦ by
    rw [eval₂Mle, evalMle_boolVec]
    simp [CMlPolynomialEval.map, row, Vector.get_eq_getElem]
  simp only [hrow, rowValue, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [constraintValue, evalMle_virtualTable, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [evalRow_ofK]
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← sum_formAt rd (theStack o) t.1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring

omit rd in
theorem powerBatch_append (A : Fin I.B → E) (S : Fin 3 → E) (ξ : E) :
    powerBatch (Fin.append A S) ξ =
      (∑ k, A k * ξ ^ (k : ℕ)) + ∑ s : Fin 3, S s * ξ ^ (I.B + s.val) := by
  simp [powerBatch, Fin.sum_univ_add]

/-- **The sum of the summand over the cube** on the reader (`sum_tableSummand`). -/
theorem sum_tableSummand (x : Data I) (o : ∀ i, TheOracle I i) :
    Sumcheck.weightedSum (tableSummand rd) Sumcheck.unitWeights ((x, o), ()) =
      powerBatch (trueValues rd x.1 (theStack o)) x.2 := by
  have h : Sumcheck.weightedSum (tableSummand rd) Sumcheck.unitWeights ((x, o), ()) =
      weightedCubeSum (fun _ ↦ ((1 : E), (1 : E))) fun z ↦ ∑ t : I.SumcheckTables,
        prodWeight (TableSumcheck.tableWeights I x.1.2.point t) z *
          rowValue I x t (tableValues I ((tableSummand rd).values ((x, o), ()) z) t) := rfl
  rw [h, weightedCubeSum_finsetSum]
  simp only [weightedCubeSum_table]
  rw [trueValues, powerBatch_append, Finset.sum_add_distrib]
  congr 1
  · rw [← (constraintPos I).sum_comp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Equiv.symm_apply_apply, mul_comm]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [formTotal, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mul_comm]

theorem trueValues_eq_claimed_iff (s : I.Stmt × BusOut I) (q : Column I.μ) :
    trueValues rd s q = claimed I s ↔
      (∀ j : I.SumcheckTables, ∀ C ∈ I.constraints j.1,
        evalMle (virtualTable I (rd q) j.1 C) (I.lowPoint s.2.point j) = 0) ∧
      ∀ side, ∑ j : I.SumcheckTables,
        formEval I (rd q) (s.2.forms side j) (I.lowPoint s.2.point j) = s.2.totals side := by
  constructor
  · intro h
    refine ⟨fun j C hC ↦ ?_, fun side ↦ ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hC
      have := congrFun h (Fin.castAdd 3 (constraintPos I ⟨j, ⟨i, hi⟩⟩))
      simp only [trueValues, claimed, Fin.append_left] at this
      rw [Equiv.symm_apply_apply] at this
      exact this
    · have := congrFun h (Fin.natAdd I.B side)
      simpa [trueValues, claimed, formTotal] using this
  · rintro ⟨hc, hf⟩
    funext k
    cases k using Fin.addCases with
    | left k =>
      simp only [trueValues, claimed, Fin.append_left, constraintValue]
      exact hc _ _ (List.getElem_mem _)
    | right side =>
      simp only [trueValues, claimed, Fin.append_right]
      exact hf side

/-! ## The degree -/

omit rd in
theorem degreeLEAt_formAt (hd : I.d ≤ 2) {j : Fin I.ntab} (f : I.Form j) {k : ℕ}
    {e : Fin (I.width j) → Vector E I.τmax → E} (he : ∀ i, DegreeLEAt (e i) k 1) :
    DegreeLEAt (fun z ↦ formAt f fun i ↦ e i z) k 2 := by
  induction f with
  | nil => simpa [formAt] using (DegreeLEAt.const (0 : E)).mono (Nat.zero_le 2)
  | cons p f ih =>
    simp only [formAt, List.map_cons, List.sum_cons] at ih ⊢
    exact (((DegreeLEAt.const p.1).mul
      (DegreeLEAt.cmvPolynomial_eval₂ (algebraMap K E) p.2.1 (p.2.2.trans hd) he)).mono
        (by omega)).add ih

theorem tableSummand_degree (hd : I.d ≤ 2) (ctx : SumcheckRound.Ctx (Data I) (TheOracle I) Unit) :
    IndividualDegreeLE ((tableSummand rd).summand ctx) 3 := by
  intro k
  have hval : ∀ (t : I.SumcheckTables) (i : Fin (I.width t.1)),
      DegreeLEAt (fun z ↦ tableValues I ((tableSummand rd).values ctx z) t i) k 1 := fun t i ↦ by
    have e : (fun z ↦ tableValues I ((tableSummand rd).values ctx z) t i) =
        fun z ↦ evalMle ((tableSummand rd).tables ctx (columnPos I ⟨t, i⟩)) z := by
      funext z
      simp [tableValues, Sumcheck.Virtual.values]
    rw [e]
    exact DegreeLEAt.evalMle _
  have hrow : ∀ t : I.SumcheckTables, DegreeLEAt
      (fun z ↦ rowValue I ctx.1.1 t (tableValues I ((tableSummand rd).values ctx z) t)) k 2 :=
    fun t ↦ (DegreeLEAt.sum _ fun i _ ↦ ((DegreeLEAt.const _).mul
      (DegreeLEAt.cmvPolynomial_eval₂ (algebraMap K E) _
        ((I.constraints_degree t.1 _ (List.getElem_mem _)).trans hd) (hval t))).mono
          (by omega)).add
      (DegreeLEAt.sum _ fun s _ ↦ ((DegreeLEAt.const _).mul
        (degreeLEAt_formAt hd _ (hval t))).mono (by omega))
  show DegreeLEAt (fun z ↦ ∑ t : I.SumcheckTables,
    prodWeight (TableSumcheck.tableWeights I ctx.1.1.1.2.point t) z *
      rowValue I ctx.1.1 t (tableValues I ((tableSummand rd).values ctx z) t)) k (1 + 2)
  exact DegreeLEAt.sum _ fun t _ ↦ (DegreeLEAt.prodWeight _).mul (hrow t)

/-! ## The invariant -/

/-- `TableSumcheck.sideRest` on the reader. -/
def sideRest (ctx : SumcheckRound.Ctx (Data I) (TheOracle I) Unit) : Prop :=
  (∀ c ∈ ctx.1.1.1.2.columns.toList, Seg.Holds I (rd (theStack ctx.1.2)) c) ∧
    PublicLinesHold I (rd (theStack ctx.1.2)) ctx.1.1.1.1

/-- `TableSumcheck.side` on the reader. -/
def side (ctx : SumcheckRound.Ctx (Data I) (TheOracle I) Unit) : Prop :=
  (∀ c ∈ ctx.1.1.1.2.columns.toList, Seg.Holds I (rd (theStack ctx.1.2)) c) ∧
    PublicLinesHold I (rd (theStack ctx.1.2)) ctx.1.1.1.1 ∧ ax (theStack ctx.1.2)

/-- `TableSumcheck.inv` on the reader. -/
def inv (ctx : SumcheckRound.Ctx (Data I) (TheOracle I) Unit) (j : ℕ) (c : Vector E j) : Prop :=
  sideRest rd ctx ∧ axs c.toList (theStack ctx.1.2)

theorem inv_zero (hS : StageLaws ax axs axAt)
    (ctx : SumcheckRound.Ctx (Data I) (TheOracle I) Unit) :
    inv rd axs ctx 0 #v[] ↔ side rd ax ctx := by
  simp only [inv, sideRest, side, Vector.toList_mk, hS.nil, and_assoc]

/-- **A round restores a broken invariant at one challenge at most** (`inv_sound`). -/
theorem inv_sound (hS : StageLaws ax axs axAt) (ctx : SumcheckRound.Ctx (Data I) (TheOracle I) Unit)
    (j : ℕ) (c : Vector E j) (hj : j < I.τmax) (hne : ¬ inv rd axs ctx j c) :
    Nat.card {x // inv rd axs ctx (j + 1) (c.push x)} ≤ 3 := by
  by_cases hr : sideRest rd ctx
  · have ha : ¬ axs c.toList (theStack ctx.1.2) := fun ha ↦ hne ⟨hr, ha⟩
    refine le_trans ?_ ((hS.card_push_le (theStack ctx.1.2) c.toList (by simpa using hj) ha).trans
      (by norm_num))
    have := Fintype.ofFinite E
    exact Nat.card_mono (Set.toFinite _) fun x hx ↦ by
      have h2 := hx.2
      rwa [Vector.toList_push] at h2
  · have : IsEmpty {x // inv rd axs ctx (j + 1) (c.push x)} := ⟨fun x ↦ hr x.2.1⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

theorem finalClaims_holds_iff (ctx : SumcheckRound.Ctx (Data I) (TheOracle I) Unit)
    (r : Vector E I.τmax) (v : Vector E I.tableColumns) :
    (∀ c ∈ (finalClaims I r v).toList, Seg.Holds I (rd (theStack ctx.1.2)) c) ↔
      (tableSummand rd).values ctx r = v := by
  have hk : ∀ k : Fin I.tableColumns, Seg.Holds I (rd (theStack ctx.1.2)) (finalClaims I r v)[k] ↔
      ((tableSummand rd).values ctx r)[k] = v[k] := fun k ↦ by
    simp only [finalClaims, Fin.getElem_fin, Vector.getElem_ofFn, Sumcheck.Virtual.values,
      tableSummand]
    rw [evalMle_table]
    rfl
  constructor
  · intro h
    apply Vector.ext
    intro k hk'
    exact (hk ⟨k, hk'⟩).mp (h _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem hk')))
  · rintro hv c hc
    obtain ⟨k, hk', rfl⟩ := Vector.getElem_of_mem (Vector.mem_toList_iff.mp hc)
    exact (hk ⟨k, hk'⟩).mpr (by rw [hv])

/-! ## The seams -/

/-- `Seam.table` on the reader. -/
def tableSeam : Set (((I.Stmt × TableOut I) × ∀ i, TheOracle I i) × Unit) :=
  {p | (∀ c ∈ p.1.1.2.columns.toList, Seg.Holds I (rd (theStack p.1.2)) c) ∧
    PublicLinesHold I (rd (theStack p.1.2)) p.1.1.1 ∧ axAt p.1.1.2.point.toList (theStack p.1.2)}

/-! ## The batching challenge and the final values -/

theorem xi_batch (s : I.Stmt × BusOut I) (o : ∀ i, TheOracle I i) :
    ∃ a : Fin (I.B + 3) → E, ∀ w ρ, ((s, o), w) ∉ busSeam rd ax →
      ((start I s ρ (powerBatch (claimed I s) ρ), o), w) ∈
        Sumcheck.relIn (tableSummand rd) Sumcheck.unitWeights (side rd ax) →
        a ≠ claimed I s ∧ powerBatch (claimed I s) ρ = powerBatch a ρ :=
  ⟨trueValues rd s (theStack o), fun w ρ hin hout ↦ by
    cases w
    obtain ⟨hsum, hside⟩ := hout
    have hsum : powerBatch (claimed I s) ρ = powerBatch (trueValues rd s (theStack o)) ρ :=
      hsum.trans (sum_tableSummand rd (s, ρ) o)
    refine ⟨fun heq ↦ hin ?_, hsum⟩
    obtain ⟨hzero, htotals⟩ := (trueValues_eq_claimed_iff rd s (theStack o)).mp heq
    exact ⟨hzero, htotals, hside⟩⟩

/-- The batching challenge's security on the reader (`xiSecurity`). -/
def xiSecurity :
    Typed.Security (batchStep I) (busSeam rd ax)
      (Sumcheck.relIn (tableSummand rd) Sumcheck.unitWeights (side rd ax))
      (Typed.drawErrors E (((I.B + 3 - 1 : ℕ) : ℝ≥0) / (Nat.card E : ℝ≥0))) :=
  Typed.batchSecurity (xi_batch rd ax)

theorem finalValues_reflect (hS : StageLaws ax axs axAt) (s : SumcheckRound.Stmt (Data I) E I.τmax)
    (o : ∀ i, TheOracle I i) (w : Unit) (v : Vector E I.tableColumns)
    (h : ((tableOut I s v, o), w) ∈ tableSeam rd axAt) :
    (tableSummand rd).values ((s.1, o), w) s.2.1.reverse = v ∧
      inv rd axs ((s.1, o), w) I.τmax s.2.1 := by
  cases w
  obtain ⟨hcols, hlines, haux⟩ := h
  simp only [tableOut, Vector.toList_append, List.mem_append] at hcols
  refine ⟨(finalClaims_holds_iff rd ((s.1, o), ()) _ v).mp fun c hc ↦ hcols c (Or.inr hc),
    ⟨fun c hc ↦ hcols c (Or.inl hc), hlines⟩, ?_⟩
  rw [hS.full _ _ (by simp)]
  simpa [tableOut, Vector.toList_reverse] using haux

/-- The final values' security on the reader (`finalValuesSecurity`). -/
def finalValuesSecurity (hS : StageLaws ax axs axAt) :
    Typed.Security (Sumcheck.final (tableSummand rd) (tableOut I))
      (SumcheckRound.rel (Sumcheck.familyInv (tableSummand rd) Sumcheck.unitWeights nodes
        (inv rd axs)) I.τmax) (tableSeam rd axAt) (Typed.sayErrors _) :=
  Sumcheck.finalSecurityInv (tableSummand rd) Sumcheck.unitWeights nodes (inv rd axs) (tableOut I)
    (finalValues_reflect rd ax axs axAt hS)

/-! ## The rounds' family -/

/-- `TableArk.tableFamily` on the reader. -/
noncomputable abbrev tableFamily : SumcheckRound.Family E (Data I) (TheOracle I) Unit 3 :=
  Sumcheck.familyInv (tableSummand rd) Sumcheck.unitWeights nodes (inv rd axs)

theorem tableFamily_consistent (hd : I.d ≤ 2) : (tableFamily rd axs).Consistent I.τmax :=
  Sumcheck.familyInv_consistent (tableSummand rd) Sumcheck.unitWeights nodes
    (tableSummand_degree rd hd) nodes_injective (inv rd axs)

theorem tableFamily_sound (hS : StageLaws ax axs axAt) : (tableFamily rd axs).Sound I.τmax :=
  fun ctx j c hj h ↦ inv_sound rd ax axs axAt hS ctx j c hj h

theorem tableFamily_rel_zero (hS : StageLaws ax axs axAt) :
    SumcheckRound.rel (tableFamily rd axs) 0 =
      Sumcheck.relIn (tableSummand rd) Sumcheck.unitWeights (side rd ax) := by
  refine (Sumcheck.rel_zero_inv (tableSummand rd) Sumcheck.unitWeights nodes (inv rd axs)).trans ?_
  congr 1
  funext ctx
  exact propext (inv_zero rd ax axs axAt hS ctx)

open Classical in
/-- **The batching challenge escapes** on the reader (`xi_escape`). -/
theorem xi_escape {L₀ : ℕ} {C : Set (∀ i, TheOracle I i)} (hfin : C.Finite)
    (hcard : C.ncard ≤ L₀) (s : I.Stmt × BusOut I) (hpre : RelDoom C (busSeam rd ax) s) :
    (Fintype.card E : ℝ≥0∞)⁻¹ * ((Finset.univ.filter fun ξ ↦ ¬ RelDoom C
      (Sumcheck.relIn (tableSummand rd) Sumcheck.unitWeights (side rd ax))
      (start I s ξ (powerBatch (claimed I s) ξ))).card : ℝ≥0∞) ≤ xiError I L₀ :=
  draw_escape_le (xiSecurity rd ax) hfin hcard hpre rfl

/-- **The final values keep doom** on the reader (`finalValues_keep`). -/
theorem finalValues_keep (hS : StageLaws ax axs axAt) {C : Set (∀ i, TheOracle I i)}
    {s : SumcheckRound.Stmt (Data I) E I.τmax}
    (hpre : RelDoom C (SumcheckRound.rel (tableFamily rd axs) I.τmax) s)
    (v : Vector E I.tableColumns) (hc : Sumcheck.finalCheck (tableSummand rd) s v = true) :
    RelDoom C (tableSeam rd axAt) (tableOut I s v) :=
  say_keep (finalValuesSecurity rd ax axs axAt hS) hpre v hc

/-! ## The table phase -/

variable (cands : Word → Set (∀ i, TheOracle I i)) [DecidablePred ax] (hI : Bus.Conditions I)
  (input : I.Stmt) (layout : Verifier.Layout) {εmax : ℝ≥0∞}

/-- The table sumcheck's postcondition on the reader (`TableSumcheckPost`). -/
def TableSumcheckPost (w : BusWit) (ξ : E) (claims' : List Verifier.ColumnClaim) (h : List Ev) :
    Prop :=
  ∃ ch claim evs, ReadShape (rowsOf layout (w.result layout) ch.reverse) evs ∧
    ch.length = I.τmax ∧
    claims' = (refTableTerms (cpsOf ξ) (fpsOf ξ) ch.reverse
      (rowsOf layout (w.result layout) ch.reverse) evs 0 0 []).2 ∧
    HDoom cands (tableSeam rd axAt) (tableOut I (tableStmt I hI input w ξ ch claim)
      (vecOf I.tableColumns evs.flatten)) h

/-- The table seam on the wire, on the reader (`TablePost`). -/
def TablePost (colOf : I.ColumnId → ℕ) (claims : List Verifier.ColumnClaim) (h : List Ev) : Prop :=
  ∃ (W : Word) (tout : I.Stmt × TableOut I), firstWord h = some W ∧
    RelDoom (cands W) (tableSeam rd axAt) tout ∧ tout.1 = input ∧
    (∀ c ∈ tout.2.columns.toList, (⟨colOf c.col, c.point.toList, c.value⟩ : Verifier.ColumnClaim) ∈
      claims) ∧
    ∃ (st : SumcheckRound.Stmt (Data I) E I.τmax) (v : Vector E I.tableColumns),
      tout = tableOut I st v

/-- **The table sumcheck's rounds and final values**, on the reader (`tableSumcheckSpec`). -/
noncomputable def tableSumcheckSpec (hS : StageLaws ax axs axAt) (colOf : I.ColumnId → ℕ)
    (w : BusWit) (fid : TableFid I hI input layout colOf w) (hd : I.d ≤ 2) {L₀ : ℕ}
    (hfin : ∀ W, (cands W).Finite) (hcard : ∀ W, (cands W).ncard ≤ L₀) {T : ℝ≥0∞}
    (he : roundError L₀ 3 + T ≤ εmax) (hT : T ≤ εmax) (ξ : E) :
    Spec (Verifier.tableSumcheckClaims layout.tableLogHeights (w.result layout).forms (cpsOf ξ)
        (fpsOf ξ) (w.result layout).point (dot (fpsOf ξ) (w.result layout).totals))
      (HDoom cands (SumcheckRound.rel (tableFamily rd axs) 0)
        ((busStmt I hI input w, ξ), (#v[], dot (fpsOf ξ) (w.result layout).totals)))
      (TableSumcheckPost rd axAt cands hI input layout w ξ) εmax
      (sumcheckLead (List.replicate (layout.tableLogHeights.foldl max 0) none) T) T :=
  let s := busStmt I hI input w
  let bus := w.result layout
  let n := layout.tableLogHeights.foldl max 0
  (wireSumcheckSpec (T := T) (tableFamily rd axs) cands (tableFamily_consistent rd axs hd)
    (tableFamily_sound rd ax axs axAt hS) hfin hcard (by norm_num) he (s, ξ) (List.replicate n none)
    0 #v[] (dot (fpsOf ξ) bus.totals) (by simp [n, fid.rounds]) (fun k hk ↦ by
      have hk' : k < I.τmax := by simpa [n, fid.rounds] using hk
      simp [tableFamily, Sumcheck.familyInv, Sumcheck.domain, Sumcheck.unitWeights, wireDomain,
        hk'])).bind' fun ⟨ch, claim⟩ ↦
    let P := SumcheckPost (tableFamily rd axs) cands (s, ξ) I.τmax #v[] (ch, claim)
    let rows := rowsOf layout bus ch.reverse
    ((tableTermsSpec hT P (fun _ _ hp ↦ ⟨hp.1, hp.2.append _⟩) (cpsOf ξ) (fpsOf ξ) ch.reverse
      rows (rowsOf_width_pos layout bus _) 0 0 []).mono (fun _ hp ↦ hp) (fun _ _ hp ↦ hp) le_rfl
      (rowsLead_le _ _) le_rfl).bind' fun ⟨final, claims⟩ ↦
    (Spec.require (c := final = claim) (Post := fun _ h ↦ ∃ evs, ReadShape rows evs ∧
        ch.length = I.τmax ∧
        claims = (refTableTerms (cpsOf ξ) (fpsOf ξ) ch.reverse rows evs 0 0 []).2 ∧
        HDoom cands (tableSeam rd axAt) (tableOut I (tableStmt I hI input w ξ ch claim)
          (vecOf I.tableColumns evs.flatten)) h)
      (fun _ hp hc ↦ by
        obtain ⟨evs, hs, heq, hlen, W, hW, hR⟩ := hp
        have hl : ch.length = I.τmax := by simpa using hlen
        have hfst := congrArg Prod.fst heq
        have hsnd := congrArg Prod.snd heq
        simp only at hfst hsnd
        refine ⟨evs, hs, hl, hsnd, W, hW, finalValues_keep rd ax axs axAt hS hR _ ?_⟩
        rw [Sumcheck.finalCheck, decide_eq_true_eq]
        show formula I (s, ξ) (vecOf I.τmax ch).reverse (vecOf I.tableColumns evs.flatten) = claim
        rw [← fid.formula ξ ch evs hl hs, ← hfst, hc])).bind' fun _ ↦
    (Spec.ret (Post := TableSumcheckPost rd axAt cands hI input layout w ξ) claims).mono
      (fun _ ⟨evs, hs, hl, hc, hD⟩ ↦ ⟨ch, claim, evs, hs, hl, hc, hD⟩) (fun _ _ h ↦ h) le_rfl
      le_rfl le_rfl

open Classical in
/-- **The table sumcheck**, on the reader (`tablePhaseSpec`). -/
noncomputable def tablePhaseSpec (hS : StageLaws ax axs axAt) (colOf : I.ColumnId → ℕ)
    (w : BusWit) (fid : TableFid I hI input layout colOf w) (hd : I.d ≤ 2) {L₀ : ℕ}
    (hfin : ∀ W, (cands W).Finite) (hcard : ∀ W, (cands W).ncard ≤ L₀) {T : ℝ≥0∞}
    (he : roundError L₀ 3 + T ≤ εmax) (hT : T ≤ εmax) :
    Spec (tablePhaseClaims layout (w.result layout)) (BusAt rd ax cands hI input w)
      (TablePost rd axAt cands input colOf) εmax
      (xiError I L₀ + sumcheckLead (List.replicate (layout.tableLogHeights.foldl max 0) none) T)
      T :=
  let s := busStmt I hI input w
  (Spec.sampleE (xiError I L₀) (Post := fun ξ h ↦ HDoom cands
      (SumcheckRound.rel (tableFamily rd axs) 0)
      ((s, ξ), (#v[], dot (fpsOf ξ) (w.result layout).totals)) h)
    (fun h₀ hp ↦ by
      obtain ⟨-, -, -, W, hW, hR⟩ := hp
      refine le_trans ?_ (xi_escape rd ax (hfin W) (hcard W) s hR)
      gcongr with ξ _
      intro hD
      refine ⟨W, firstWord_append hW _, ?_⟩
      rw [fid.target ξ, tableFamily_rel_zero rd ax axs axAt hS]
      exact hD)).bind' fun ξ ↦
  (tableSumcheckSpec rd ax axs axAt cands hI input layout hS colOf w fid hd hfin hcard he hT
    ξ).bind' fun tableClaims ↦
  (Spec.ret (Post := TablePost rd axAt cands input colOf)
      ((w.result layout).claims ++ tableClaims)).mono
    (fun _ hp ↦ by
      obtain ⟨ch, claim, evs, hs, hl, rfl, W, hW, hR⟩ := hp
      exact ⟨W, _, hW, hR, rfl, fid.claims ξ ch claim evs hl hs, _, _, rfl⟩) (fun _ _ h ↦ h)
      le_rfl le_rfl
    le_rfl

end Read

end
end Recursion.Seg
