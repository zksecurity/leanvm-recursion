/-
  Recursion.Count.Rel.M3

  The counted `M3Holds` decides `M3Holds`, on a stack read by a counted reader.
-/

module

public import RecursionStatement.Count.Rel.M3
public import Recursion.Count.Rel.Poly

/-!
# `M3Holds`, counted: values

On a reader whose cells are the stack's (`ReadsAs I cell q`) and the instance's boundary blocks,
each counted clause decides its clause (`constraintsVanishC_val`, …, `auxC_val`), and
`m3HoldsC` decides `M3Holds` (`m3HoldsC_val`).
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol CPoly CompPoly Recursion.Counted

@[expose] public section

/-- **A reader of the stack `q`**: its cells are the stack's. -/
def ReadsAs (I : M3Instance) (cell : CellReader I) (q : Column I.μ) : Prop :=
  ∀ c x, (cell c x).val = (I.column q c).values.get x

theorem ReadsAs.eq {I : M3Instance} {cell : CellReader I} {q : Column I.μ} (hc : ReadsAs I cell q)
    (c : I.ColumnId) (x : Fin (2 ^ I.κ c)) : (cell c x).val = (I.column q c).values.get x :=
  hc c x

theorem isPermC_val {α : Type} [BEq α] (w : ℕ) :
    ∀ l₁ l₂ : List α, (isPermC w l₁ l₂).val = l₁.isPerm l₂
  | [], l₂ => rfl
  | a :: l₁, l₂ => by
    simp only [isPermC, bind_val, priced_val, List.isPerm]
    cases l₂.contains a
    · rfl
    · simp only [↓reduceIte, bind_val, priced_val, isPermC_val w l₁, Bool.true_and]

theorem ofFn_get_eq_map {α β : Type} {n : ℕ} (v : Vector α n) (g : α → β) :
    (Vector.ofFn fun k ↦ g (v.get k)) = v.map g := by
  apply Vector.ext
  intro i hi
  simp [Vector.get]

theorem evalAtC_val {m : ℕ} (P : CMvPolynomial m K) (r : Vector K m) :
    (evalAtC P r).val = P.eval fun i ↦ r.get i :=
  eval₂C_val _ _ _

variable {I : M3Instance} {cell : CellReader I} {q : Column I.μ}

theorem rowC_val (hc : ReadsAs I cell q) (j : Fin I.ntab) (x : Fin (2 ^ I.τ j))
    (i : Fin (I.width j)) : (rowC I cell j x).val.get i = I.row q j x i := by
  simp only [rowC, ofFn_val, Vector.get_ofFn]
  exact hc _ _

theorem constraintsVanishC_val (hc : ReadsAs I cell q) :
    (constraintsVanishC I cell).val = decide (I.ConstraintsVanish q) := by
  refine Bool.eq_iff_iff.mpr (Iff.trans ?_ decide_eq_true_iff.symm)
  simp only [constraintsVanishC, forallFin_val, all_val, List.all_eq_true, bind_val, step_val,
    decide_eq_true_iff, evalAtC_val, rowC_val hc]
  exact Iff.rfl

theorem executedC_val (j : Fin I.ntab) : (executedC I j).val = I.executed j := by
  simp only [executedC, bind_val, priced_val, filter_val, step_val]
  rfl

theorem flushTuplesC_val (hc : ReadsAs I cell q) (s : Side) :
    (flushTuplesC I cell s).val = I.flushTuples q s := by
  simp only [flushTuplesC, flatMap_val, bind_val, filter_val, step_val, executedC_val, map_val,
    ofFn_val, evalAtC_val, rowC_val hc, M3Instance.flushTuples, ofFn_get_eq_map]

theorem coordCellC_val (hc : ReadsAs I cell q) {κ : ℕ} (co : Coord I.toShape κ) (x : Fin (2 ^ κ)) :
    (coordCellC I cell co x).val = I.coordCell q co x := by
  cases co
  · rfl
  · rfl
  · exact hc _ _

theorem boundaryTuplesC_val (hc : ReadsAs I cell q) (s : Side) :
    (boundaryTuplesC I cell I.boundary s).val = I.boundaryTuples q s := by
  simp only [boundaryTuplesC, bind_val, filter_val, step_val, flatMap_val, priced_val, map_val,
    ofFn_val, coordCellC_val hc, M3Instance.boundaryTuples]
  congr 1
  funext b
  congr 1
  funext x
  exact ofFn_get_eq_map b.coords (fun co ↦ I.coordCell q co x)

theorem tuplesC_val (hc : ReadsAs I cell q) (s : Side) :
    (tuplesC I cell I.boundary s).val = I.tuples q s := by
  simp only [tuplesC, bind_val, append_val, flushTuplesC_val hc, boundaryTuplesC_val hc,
    M3Instance.tuples]

theorem balancedC_val (hc : ReadsAs I cell q) :
    (balancedC I cell I.boundary).val = decide (I.Balanced q) := by
  refine Bool.eq_iff_iff.mpr (Iff.trans ?_ decide_eq_true_iff.symm)
  simp only [balancedC, bind_val, isPermC_val, tuplesC_val hc, M3Instance.Balanced,
    List.isPerm_iff]

theorem countsNonzeroC_val (hc : ReadsAs I cell q) :
    (countsNonzeroC I cell).val = decide (I.CountsNonzero q) := by
  refine Bool.eq_iff_iff.mpr (Iff.trans ?_ decide_eq_true_iff.symm)
  simp only [countsNonzeroC, forallFin_val, all_val, List.all_eq_true, bind_val,
    M3Instance.CountsNonzero]
  refine forall_congr' fun j ↦ forall_congr' fun i ↦ imp_congr_right fun _ ↦
    forall_congr' fun x ↦ ?_
  split
  · rename_i h
    simp only [bind_val, step_val, decide_eq_true_iff, hc.eq, h, true_implies]
  · rename_i h
    simp only [step_val, h, false_implies]

theorem publicLinesHoldC_val (hc : ReadsAs I cell q) (input : I.Stmt) :
    (publicLinesHoldC I cell input).val = decide (I.PublicLinesHold input q) := by
  refine Bool.eq_iff_iff.mpr (Iff.trans ?_ decide_eq_true_iff.symm)
  simp only [publicLinesHoldC, bind_val, priced_val, all_val, List.all_eq_true, step_val,
    decide_eq_true_iff, hc.eq, M3Instance.PublicLinesHold]

theorem wordC_val (hc : ReadsAs I cell q) (r : KeccakRegion I.toShape) (slot : ℕ)
    (x : Fin (2 ^ r.logSteps)) :
    (wordC I cell r slot x).val = r.word (I.keccakColumn r q) slot x := by
  unfold wordC KeccakRegion.word M3Instance.keccakColumn
  split
  · rename_i h
    rw [hc]
    show _ = (I.column q r.col).values.toArray.getD _ 0
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using h),
      Option.getD_some]
    rfl
  · rename_i h
    show (0 : K) = (I.column q r.col).values.toArray.getD _ 0
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by simpa using h), Option.getD_none]

theorem stateC_val (hc : ReadsAs I cell q) (r : KeccakRegion I.toShape) (base : ℕ)
    (x : Fin (2 ^ r.logSteps)) :
    (stateC I cell r base x).val = r.state (I.keccakColumn r q) base x := by
  simp only [stateC, ofFn_val, bind_val, step_val, wordC_val hc]
  rfl

theorem segTestC_iff (A B : Counted KeccakState) :
    (segTestC A B).val = true ↔ A.val = keccakSegment 0 B.val := by
  simp only [segTestC, bind_val, priced_val, keccakSegmentC]
  exact decide_eq_true_iff

theorem regionHoldsC_val (hc : ReadsAs I cell q) (r : KeccakRegion I.toShape) :
    (regionHoldsC I cell r).val = decide (r.Holds (I.keccakColumn r q)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  unfold regionHoldsC
  rw [forallFin_val]
  refine forall_congr' fun x ↦ ?_
  rw [segTestC_iff, stateC_val hc, stateC_val hc]

theorem auxC_val (hc : ReadsAs I cell q) : (auxC I cell).val = decide (I.aux q) := by
  refine Bool.eq_iff_iff.mpr (Iff.trans ?_ decide_eq_true_iff.symm)
  unfold auxC M3Instance.aux
  split
  · rename_i h
    simp only [step_val, h, Option.mem_def, reduceCtorEq, false_implies, implies_true]
  · rename_i r h
    simp only [regionHoldsC_val hc, decide_eq_true_iff, h, Option.mem_def, Option.some.injEq,
      forall_eq']

theorem m3HoldsC_val (hc : ReadsAs I cell q) (input : I.Stmt) :
    (m3HoldsC I cell I.boundary input).val = decide (M3Holds I input q) := by
  refine Bool.eq_iff_iff.mpr (Iff.trans ?_ decide_eq_true_iff.symm)
  simp only [m3HoldsC, andC_val, constraintsVanishC_val hc, balancedC_val hc,
    countsNonzeroC_val hc, publicLinesHoldC_val hc, auxC_val hc, Bool.and_eq_true,
    decide_eq_true_iff, M3Holds]

end
end Recursion.Steps
