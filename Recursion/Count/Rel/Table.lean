/-
  Recursion.Count.Rel.Table

  The counted bus seam and table sumcheck relations decide leanVM's, on a stack read by a counted
  reader.
-/

module

public import RecursionStatement.Count.Rel.Table
public import Recursion.Count.Rel.Bus
public import Recursion.Count.Rel.KeccakZero

/-!
# The bus seam and the table sumcheck, counted: values

On a reader of the stack `q`, `seamBusC` decides `Seam.bus` (`seamBusC_val`) and `tableRelC`
decides the table sumcheck's stage relation (`tableRelC_val`), at an oracle whose stack is `q`.
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.TableSumcheck
open CPoly CompPoly Recursion.Counted Recursion.Doom

@[expose] public section

theorem sum_dite_subtype {n : ℕ} {P : Fin n → Prop} [DecidablePred P] {M : Type}
    [AddCommMonoid M] (f : {j // P j} → M) :
    (∑ j, if h : P j then f ⟨j, h⟩ else 0) = ∑ j : {j // P j}, f j := by
  let g : Fin n → M := fun i ↦ if h : P i then f ⟨i, h⟩ else 0
  have h1 : ∑ j : {j // P j}, f j = ∑ j : {j // P j}, g j.1 :=
    Finset.sum_congr rfl fun j _ ↦ by simp [g, j.2]
  have h2 : ∑ j : {j // P j}, g j.1 = ∑ j ∈ Finset.univ.filter P, g j :=
    (Finset.sum_subtype (Finset.univ.filter P) (by simp) g).symm
  rw [h1, h2, Finset.sum_filter_of_ne fun i _ hi ↦ by by_contra h; simp [g, h] at hi]

theorem forallFin_dite_iff {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    (f : (j : Fin n) → P j → Counted Bool) (Q : {j // P j} → Prop)
    (hf : ∀ j h, (f j h).val = true ↔ Q ⟨j, h⟩) :
    (forallFin n fun j ↦ if h : P j then f j h else step true).val = true ↔ ∀ j, Q j := by
  rw [forallFin_val]
  constructor
  · intro H j
    have := H j.1
    simp only [j.2, ↓reduceDIte] at this
    exact (hf j.1 j.2).mp this
  · intro H j
    split
    · rename_i h
      exact (hf j h).mpr (H ⟨j, h⟩)
    · rfl

variable {I : M3Instance} {cell : CellReader I} {q : Column I.μ}

theorem claimHoldsC_iff (hc : ReadsAs I cell q) (c : ColumnClaim I) :
    (claimHoldsC I cell c).val = true ↔ c.Holds q := by
  simp only [claimHoldsC, bind_val, step_val, decide_eq_true_eq, eval₂MleC_val, ofFn_cell_val hc,
    ColumnClaim.Holds]

theorem formEvalC_val (hc : ReadsAs I cell q) {j : Fin I.ntab} (f : I.Form j)
    (z : Vector E (I.τ j)) : (formEvalC I cell f z).val = M3Instance.Form.eval I f q z := by
  simp only [formEvalC, bind_val, map_val, priced_val, virtualTableC_val hc, evalMleValuesC_val,
    M3Instance.Form.eval]
  rfl

theorem seamBusC_val (hc : ReadsAs I cell q) (s : I.Stmt × BusOut I) {o : ∀ i, TheOracle I i}
    (ho : theStack o = q) : (seamBusC I cell s).val = memB (Seam.bus I) s o := by
  subst ho
  refine bool_eq_decide ?_
  simp only [seamBusC, andC_val, Bool.and_eq_true]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · refine forallFin_dite_iff _ _ fun j hj ↦ ?_
    simp only [all_val, List.all_eq_true, bind_val, step_val, decide_eq_true_eq,
      virtualTableC_val hc, evalMleValuesC_val, mLowPointC, priced_val]
    rfl
  · rw [forallFin_val]
    refine forall_congr' fun side ↦ ?_
    simp only [bind_val, step_val, decide_eq_true_eq]
    rw [sumFin_val, ← sum_dite_subtype]
    refine Iff.of_eq (congrArg (· = s.2.totals side) (Finset.sum_congr rfl fun j _ ↦ ?_))
    split
    · simp only [bind_val, mLowPointC, priced_val, formEvalC_val hc]
    · rfl
  · simp only [all_val, List.all_eq_true, claimHoldsC_iff hc]
  · rw [publicLinesHoldC_val hc, decide_eq_true_eq]
  · rw [auxC_val hc, decide_eq_true_eq]

theorem tableColC_val (hc : ReadsAs I cell q) (k : Fin I.tableColumns) :
    (tableColC I cell k).val = TableSumcheck.table I q k := by
  simp only [tableColC, bind_val, priced_val, ofFn_cell_val hc, TableSumcheck.table]

theorem formAtC_val {j : Fin I.ntab} (f : I.Form j) (e : Fin (I.width j) → E) :
    (formAtC I f e).val = formAt f e := by
  simp only [formAtC, bind_val, map_val, priced_val, eval₂C_val, formAt, evalRow]

theorem rowValueC_val (x : TableSumcheck.Data I) (t : I.SumcheckTables)
    (e : Fin (I.width t.1) → E) : (rowValueC I x t e).val = rowValue I x t e := by
  simp only [rowValueC, bind_val, sumFin_val, priced_val, pow_val, eval₂C_val, formAtC_val,
    rowValue, evalRow]

theorem formulaC_val (x : TableSumcheck.Data I) (z : Vector E I.τmax)
    (v : Vector E I.tableColumns) : (formulaC I x z v).val = formula I x z v := by
  simp only [formulaC, sumFin_val, formula]
  rw [← sum_dite_subtype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split
  · simp only [bind_val, priced_val, ofFn_val, step_val, rowValueC_val, Vector.get_ofFn]
    rfl
  · rfl

theorem weightedCubeSumC_val {k : ℕ} (w : Fin k → E × E) {g : Vector E k → Counted E}
    {g' : Vector E k → E} (hg : ∀ y, (g y).val = g' y) :
    (weightedCubeSumC w g).val = weightedCubeSum w g' := by
  simp only [weightedCubeSumC, sumFin_val, bind_val, priced_val, hg, weightedCubeSum]

theorem tableClaimC_val (hc : ReadsAs I cell q) (x : TableSumcheck.Data I) (j : ℕ) (c : Vector E j)
    {o : ∀ i, TheOracle I i} (ho : theStack o = q) :
    (tableClaimC I cell x j c).val =
      Sumcheck.claim (tableSummand I) Sumcheck.unitWeights ((x, o), ()) j c := by
  subst ho
  unfold tableClaimC Sumcheck.claim
  split
  · rename_i hj
    simp only [bind_val, fnC_val]
    refine weightedCubeSumC_val _ fun z ↦ ?_
    simp only [bind_val, priced_val, ofFn_val, evalMleValuesC_val, tableColC_val hc, formulaC_val,
      Sumcheck.Virtual.summand, Sumcheck.Virtual.values]
    rfl
  · rfl

theorem auxStageC_iff (hc : ReadsAs I cell q) (ch : List E) :
    (auxStageC I cell ch).val = true ↔ I.auxStage ch q := by
  unfold auxStageC M3Instance.auxStage
  split
  · rename_i h
    simp only [step_val, h, Option.mem_def, reduceCtorEq, false_implies, implies_true]
  · rename_i r h
    simp only [bind_val, priced_val, holdsOnC_iff hc, h, Option.mem_def, Option.some.injEq,
      forall_eq']

theorem tableRelC_val (hc : ReadsAs I cell q) (j : ℕ)
    (x : SumcheckRound.Stmt (TableSumcheck.Data I) E j) {o : ∀ i, TheOracle I i}
    (ho : theStack o = q) : (tableRelC I cell j x).val = tableRelB I j x o := by
  simp only [tableRelC, tableRelB, andC_val, bind_val, step_val, tableClaimC_val hc x.1 j x.2.1 ho]
  congr 1
  refine bool_eq_decide ?_
  subst ho
  simp only [Bool.and_eq_true, all_val, List.all_eq_true, claimHoldsC_iff hc,
    publicLinesHoldC_val hc, decide_eq_true_eq, auxStageC_iff hc]
  rfl

end
end Recursion.Steps
