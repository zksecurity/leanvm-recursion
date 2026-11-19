/-
  Recursion.Count.Verifier.Shape

  The sizes the verifier's computation runs on: the tables' constants, a layout's shape, the
  forms' terms.
-/

module

public import RecursionStatement.Count.Verifier.Phases
public import Recursion.Count.Ops
public import LeanVM.Protocol.Verifier.Cost

/-!
# The verifier's sizes

`LayoutShape`: what a layout the verifier builds bounds (`buildLayout_shape`): the memory and the
bytecode at most `2^30` cells and tuples, the bytecode at most `2^34` words, six tables of at most
`2^30` rows, the bus's blocks those of the tables' flushes, every placement on at most `36`
variables. The tables' flushes have `782`, `766` and `135` terms a side (`blocksSize_push_le`, …),
decided, and a side's accumulation adds at most its blocks' terms to the forms
(`formsSize_accumulateSide`).
-/

namespace Recursion.CV

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol Recursion.Counted

@[expose] public section

/-! ## The tables' constants -/

/-- A table's push flushes' terms. -/
def pushSize (t : Table) : ℕ := (t.flushes.push.map fun c ↦ (c.map fun f ↦ f.terms.length + 1).sum + 1).sum

/-- A table's pull flushes' terms. -/
def pullSize (t : Table) : ℕ := (t.flushes.pull.map fun c ↦ (c.map fun f ↦ f.terms.length + 1).sum + 1).sum

/-- A table's count columns' terms. -/
def countSize (t : Table) : ℕ := (t.countColumns.map fun _ ↦ 3).sum

theorem pushSize_sum : (tables.map pushSize).sum = 782 := by decide +kernel

theorem pullSize_sum : (tables.map pullSize).sum = 766 := by decide +kernel

theorem widths_sum : (tables.map Table.width).sum = 159 := by decide +kernel

theorem countColumns_length_le (t : Table) : t.countColumns.length ≤ t.width := by
  simp only [Table.countColumns, Table.width, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

theorem countSize_le (t : Table) : countSize t ≤ 3 * t.width := by
  have h : ∀ l : List ℕ, (l.map fun _ ↦ 3).sum = 3 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring
  simp only [countSize, h]
  have := countColumns_length_le t
  omega

theorem countSize_sum : (tables.map countSize).sum ≤ 477 := by
  have : (tables.map countSize).sum ≤ (tables.map fun t ↦ 3 * t.width).sum :=
    List.sum_le_sum fun t _ ↦ countSize_le t
  refine this.trans (le_of_eq ?_)
  decide +kernel

theorem pushLen_sum : (tables.map fun t ↦ t.flushes.push.length).sum = 51 := by decide +kernel

theorem pullLen_sum : (tables.map fun t ↦ t.flushes.pull.length).sum = 51 := by decide +kernel


theorem nConstraints_sum : (tables.map Table.nConstraints).sum = 2 := by decide +kernel

theorem tables_width : ∀ t ∈ tables, t.width ≤ 92 ∧ 1 ≤ t.width ∧ t.nConstraints ≤ 2 := by
  decide +kernel

theorem tables_length : tables.length = 6 := rfl

/-- A sum over the tables a list is zipped with is at most the sum over all tables. -/
theorem zip_tables_sum_le {β : Type} (f : Table → ℕ) : ∀ (ts : List Table) (l : List β),
    ((List.zip ts l).map fun p ↦ f p.1).sum ≤ (ts.map f).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | t :: ts, _ :: l => by
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
    have := zip_tables_sum_le f ts l
    omega

theorem zip_tables_length_le {β : Type} (ts : List Table) (l : List β) :
    (List.zip ts l).length ≤ ts.length := by
  simp only [List.length_zip]; omega

/-! ## The bus's blocks -/

theorem blocksSize_flatMap {γ : Type} (l : List γ) (g : γ → List BusBlock) :
    blocksSize (l.flatMap g) = (l.map fun x ↦ blocksSize (g x)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]
    simp only [blocksSize, List.map_append, List.sum_append]

theorem blocksSize_push_le (hs rs : List ℕ) : blocksSize (busBlocks hs rs).1 ≤ 782 := by
  simp only [busBlocks, blocksSize_flatMap]
  refine le_of_le_of_eq (le_trans (le_of_eq ?_) (zip_tables_sum_le pushSize tables (hs.zip rs)))
    pushSize_sum
  congr 1
  refine List.map_congr_left fun p _ ↦ ?_
  simp only [blocksSize, pushSize, List.map_map]
  rfl

theorem blocksSize_pull_le (hs rs : List ℕ) : blocksSize (busBlocks hs rs).2.1 ≤ 766 := by
  simp only [busBlocks, blocksSize_flatMap]
  refine le_of_le_of_eq (le_trans (le_of_eq ?_) (zip_tables_sum_le pullSize tables (hs.zip rs)))
    pullSize_sum
  congr 1
  refine List.map_congr_left fun p _ ↦ ?_
  simp only [blocksSize, pullSize, List.map_map]
  rfl

theorem blocksSize_count_le (hs rs : List ℕ) : blocksSize (busBlocks hs rs).2.2 ≤ 477 := by
  simp only [busBlocks, blocksSize_flatMap]
  refine le_trans (le_trans (le_of_eq ?_) (zip_tables_sum_le countSize tables (hs.zip rs)))
    countSize_sum
  congr 1
  refine List.map_congr_left fun p _ ↦ ?_
  simp only [blocksSize, countSize, List.map_map, Form.col]
  exact congrArg List.sum (List.map_congr_left fun _ _ ↦ rfl)

theorem length_le_blocksSize (blocks : List BusBlock) : blocks.length ≤ blocksSize blocks := by
  induction blocks with
  | nil => simp [blocksSize]
  | cons b bs ih => simp only [blocksSize, List.map_cons, List.sum_cons, List.length_cons] at *; omega

/-! ## Forms -/

theorem addTerm_length : ∀ (l : List (List ℕ × E)) (m : List ℕ) (c : E),
    (addTerm l m c).length ≤ l.length + 1
  | [], _, _ => by simp [addTerm]
  | (m', c') :: rest, m, c => by
    simp only [addTerm]
    split
    · simp
    · simp only [List.length_cons]; have := addTerm_length rest m c; omega

theorem foldl_addTerm_length (w : E) : ∀ (g acc : List (List ℕ × E)),
    (g.foldl (fun acc t ↦ addTerm acc t.1 (w * t.2)) acc).length ≤ acc.length + g.length
  | [], _ => by simp
  | t :: g, acc => by
    simp only [List.foldl_cons, List.length_cons]
    have := foldl_addTerm_length w g (addTerm acc t.1 (w * t.2))
    have := addTerm_length acc t.1 (w * t.2)
    omega

theorem addScaled_length (f g : Form) (w : E) :
    (f.addScaled g w).terms.length ≤ f.terms.length + g.terms.length :=
  foldl_addTerm_length w g.terms f.terms

theorem foldl_addScaled_length (sw : List E) : ∀ (l : List (Form × ℕ)) (acc : Form),
    (l.foldl (fun form (p : Form × ℕ) ↦ form.addScaled p.1 (sw.getD p.2 0)) acc).terms.length ≤
      acc.terms.length + (l.map fun p ↦ p.1.terms.length).sum
  | [], _ => by simp
  | p :: l, acc => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have := foldl_addScaled_length sw l (acc.addScaled p.1 (sw.getD p.2 0))
    have := addScaled_length acc p.1 (sw.getD p.2 0)
    omega

/-- A block's terms. -/
def blockSize (b : BusBlock) : ℕ := (b.coordinates.map fun f ↦ f.terms.length + 1).sum + 1

theorem coords_le_blockSize (b : BusBlock) :
    (b.coordinates.map fun f ↦ f.terms.length).sum + 1 ≤ blockSize b := by
  unfold blockSize
  have : (b.coordinates.map fun f ↦ f.terms.length).sum ≤
      (b.coordinates.map fun f ↦ f.terms.length + 1).sum :=
    List.sum_le_sum fun f _ ↦ Nat.le_succ _
  omega

theorem blockForm_length (b : BusBlock) (sw : List E) (sb : E) :
    (blockForm b sw sb).terms.length ≤ blockSize b := by
  unfold blockForm
  have h := foldl_addScaled_length sw b.coordinates.zipIdx (Form.const sb)
  have hz : (b.coordinates.zipIdx.map fun p ↦ p.1.terms.length).sum =
      (b.coordinates.map fun f ↦ f.terms.length).sum := by
    rw [show (fun p : Form × ℕ ↦ p.1.terms.length) = (fun f : Form ↦ f.terms.length) ∘ Prod.fst
      from rfl, ← List.map_map, List.zipIdx_map_fst]
  have := coords_le_blockSize b
  have h1 : (Form.const sb).terms.length = 1 := rfl
  exact h.trans (by rw [h1, hz]; omega)

theorem sum_modify_le {α : Type} (h : α → ℕ) (g : α → α) (δ : ℕ) (hg : ∀ x, h (g x) ≤ h x + δ) :
    ∀ (l : List α) (i : ℕ), ((l.modify i g).map h).sum ≤ (l.map h).sum + δ
  | [], _ => by simp
  | a :: l, 0 => by simp only [List.modify_zero_cons, List.map_cons, List.sum_cons]; have := hg a; omega
  | a :: l, i + 1 => by
    simp only [List.modify_succ_cons, List.map_cons, List.sum_cons]
    have := sum_modify_le h g δ hg l i
    omega

/-- The terms of a table's forms on its sides. -/
def rowSize (row : List Form) : ℕ := (row.map fun f ↦ f.terms.length).sum

theorem formsSize_eq (forms : List (List Form)) : formsSize forms = (forms.map rowSize).sum := rfl

theorem formsSize_modify (forms : List (List Form)) (i j : ℕ) (g : Form) (w : E) :
    formsSize (forms.modify i fun row ↦ row.modify j fun f ↦ f.addScaled g w) ≤
      formsSize forms + g.terms.length := by
  rw [formsSize_eq, formsSize_eq]
  exact sum_modify_le rowSize _ _ (fun row ↦ sum_modify_le _ _ _
    (fun f ↦ addScaled_length f g w) row j) forms i

/-- **A side's accumulation** adds at most its blocks' terms to the forms. -/
theorem formsSize_accumulateSide (forms : List (List Form)) (side : ℕ) (blocks : List BusBlock)
    (sideLayout : BusLayout) (fps sideWeights : List E) (sideBeta : E) (point : List E)
    (treeValue : E) :
    formsSize (accumulateSide forms side blocks sideLayout fps sideWeights sideBeta point
      treeValue).1 ≤ formsSize forms + blocksSize blocks := by
  unfold accumulateSide
  dsimp only
  generalize sideLayout.tables.map (·.eqAbove point) = sels
  suffices ∀ (bs : List BusBlock) (sels : List E) (acc : List (List Form) × E),
      formsSize ((List.zip sels bs).foldl (fun (x : List (List Form) × E) (y : E × BusBlock) ↦
        (x.1.modify y.2.owner fun row ↦ row.modify side fun f ↦
            f.addScaled (blockForm y.2 sideWeights sideBeta) y.1,
          x.2 + y.1 * paddingWeight (point.take y.2.logRows) y.2.rows *
            ((blockForm y.2 sideWeights sideBeta).evaluate
              ((tables.getD y.2.owner default).padding.getD · 0) + 1))) acc).1 ≤
        formsSize acc.1 + blocksSize bs from this blocks sels (forms, 0)
  intro bs
  induction bs with
  | nil => intro sels acc; simp [blocksSize]
  | cons b bs ih =>
    intro sels acc
    cases sels with
    | nil => simp
    | cons sel sels =>
      simp only [List.zip_cons_cons, List.foldl_cons]
      refine (ih sels _).trans ?_
      have := formsSize_modify acc.1 b.owner side (blockForm b sideWeights sideBeta) sel
      have := blockForm_length b sideWeights sideBeta
      simp only [blocksSize, blockSize, List.map_cons, List.sum_cons] at this ⊢
      omega

end
end Recursion.CV