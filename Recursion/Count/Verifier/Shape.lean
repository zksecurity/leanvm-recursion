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
def pushSize (t : Table) : ℕ :=
  (t.flushes.push.map fun c ↦ (c.map fun f ↦ termsWeight f + 1).sum + 1).sum

/-- A table's pull flushes' terms. -/
def pullSize (t : Table) : ℕ :=
  (t.flushes.pull.map fun c ↦ (c.map fun f ↦ termsWeight f + 1).sum + 1).sum

/-- A table's count columns' terms. -/
def countSize (t : Table) : ℕ := (t.countColumns.map fun _ ↦ 4).sum

theorem pushSize_sum : (tables.map pushSize).sum = 1247 := by decide +kernel

theorem pullSize_sum : (tables.map pullSize).sum = 1199 := by decide +kernel

theorem widths_sum : (tables.map Table.width).sum = 159 := by decide +kernel

theorem countColumns_length_le (t : Table) : t.countColumns.length ≤ t.width := by
  simp only [Table.countColumns, Table.width, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

theorem countSize_le (t : Table) : countSize t ≤ 4 * t.width := by
  have h : ∀ l : List ℕ, (l.map fun _ ↦ 4).sum = 4 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring
  simp only [countSize, h]
  have := countColumns_length_le t
  omega

theorem countSize_sum : (tables.map countSize).sum ≤ 636 := by
  have : (tables.map countSize).sum ≤ (tables.map fun t ↦ 4 * t.width).sum :=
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

theorem blocksSize_push_le (hs rs : List ℕ) : blocksSize (busBlocks hs rs).1 ≤ 1247 := by
  simp only [busBlocks, blocksSize_flatMap]
  refine le_of_le_of_eq (le_trans (le_of_eq ?_) (zip_tables_sum_le pushSize tables (hs.zip rs)))
    pushSize_sum
  congr 1
  refine List.map_congr_left fun p _ ↦ ?_
  simp only [blocksSize, pushSize, List.map_map]
  rfl

theorem blocksSize_pull_le (hs rs : List ℕ) : blocksSize (busBlocks hs rs).2.1 ≤ 1199 := by
  simp only [busBlocks, blocksSize_flatMap]
  refine le_of_le_of_eq (le_trans (le_of_eq ?_) (zip_tables_sum_le pullSize tables (hs.zip rs)))
    pullSize_sum
  congr 1
  refine List.map_congr_left fun p _ ↦ ?_
  simp only [blocksSize, pullSize, List.map_map]
  rfl

theorem blocksSize_count_le (hs rs : List ℕ) : blocksSize (busBlocks hs rs).2.2 ≤ 636 := by
  simp only [busBlocks, blocksSize_flatMap]
  refine le_trans (le_trans (le_of_eq ?_) (zip_tables_sum_le countSize tables (hs.zip rs)))
    countSize_sum
  congr 1
  refine List.map_congr_left fun p _ ↦ ?_
  simp only [blocksSize, countSize, List.map_map, Form.col, termsWeight]
  exact congrArg List.sum (List.map_congr_left fun _ _ ↦ rfl)

theorem length_le_blocksSize (blocks : List BusBlock) : blocks.length ≤ blocksSize blocks := by
  induction blocks with
  | nil => simp [blocksSize]
  | cons b bs ih =>
    simp only [blocksSize, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

/-! ## Forms -/

/-- The weight of a list of terms. -/
def tw (l : List (List ℕ × E)) : ℕ := (l.map fun t ↦ t.1.length + 1).sum

theorem addTerm_weight : ∀ (l : List (List ℕ × E)) (m : List ℕ) (c : E),
    tw (addTerm l m c) ≤ tw l + m.length + 1
  | [], _, _ => by simp [addTerm, tw]
  | (m', c') :: rest, m, c => by
    simp only [addTerm]
    split
    · simp only [tw, List.map_cons, List.sum_cons]; omega
    · simp only [tw, List.map_cons, List.sum_cons] at *
      have := addTerm_weight rest m c
      simp only [tw] at this
      omega

theorem foldl_addTerm_weight (w : E) : ∀ (g acc : List (List ℕ × E)),
    tw (g.foldl (fun acc t ↦ addTerm acc t.1 (w * t.2)) acc) ≤ tw acc + tw g
  | [], _ => by simp [tw]
  | t :: g, acc => by
    simp only [List.foldl_cons]
    have := foldl_addTerm_weight w g (addTerm acc t.1 (w * t.2))
    have := addTerm_weight acc t.1 (w * t.2)
    simp only [tw, List.map_cons, List.sum_cons] at *
    omega

theorem addScaled_weight (f g : Form) (w : E) :
    termsWeight (f.addScaled g w) ≤ termsWeight f + termsWeight g :=
  foldl_addTerm_weight w g.terms f.terms

theorem foldl_addScaled_weight (sw : List E) : ∀ (l : List (Form × ℕ)) (acc : Form),
    termsWeight (l.foldl (fun form (p : Form × ℕ) ↦ form.addScaled p.1 (sw.getD p.2 0)) acc) ≤
      termsWeight acc + (l.map fun p ↦ termsWeight p.1).sum
  | [], _ => by simp
  | p :: l, acc => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have := foldl_addScaled_weight sw l (acc.addScaled p.1 (sw.getD p.2 0))
    have := addScaled_weight acc p.1 (sw.getD p.2 0)
    omega

/-- A block's weighed terms. -/
def blockSize (b : BusBlock) : ℕ := (b.coordinates.map fun f ↦ termsWeight f + 1).sum + 1

theorem coords_le_blockSize (b : BusBlock) :
    (b.coordinates.map fun f ↦ termsWeight f).sum + 1 ≤ blockSize b := by
  unfold blockSize
  have : (b.coordinates.map fun f ↦ termsWeight f).sum ≤
      (b.coordinates.map fun f ↦ termsWeight f + 1).sum :=
    List.sum_le_sum fun f _ ↦ Nat.le_succ _
  omega

theorem blockForm_weight (b : BusBlock) (sw : List E) (sb : E) :
    termsWeight (blockForm b sw sb) ≤ blockSize b := by
  unfold blockForm
  have h := foldl_addScaled_weight sw b.coordinates.zipIdx (Form.const sb)
  have hz : (b.coordinates.zipIdx.map fun p ↦ termsWeight p.1).sum =
      (b.coordinates.map fun f ↦ termsWeight f).sum := by
    rw [show (fun p : Form × ℕ ↦ termsWeight p.1) = termsWeight ∘ Prod.fst
      from rfl, ← List.map_map, List.zipIdx_map_fst]
  have := coords_le_blockSize b
  have h1 : termsWeight (Form.const sb) = 1 := rfl
  exact h.trans (by rw [h1, hz]; omega)

theorem sum_modify_le {α : Type} (h : α → ℕ) (g : α → α) (δ : ℕ) (hg : ∀ x, h (g x) ≤ h x + δ) :
    ∀ (l : List α) (i : ℕ), ((l.modify i g).map h).sum ≤ (l.map h).sum + δ
  | [], _ => by simp
  | a :: l, 0 => by
    simp only [List.modify_zero_cons, List.map_cons, List.sum_cons]
    have := hg a
    omega
  | a :: l, i + 1 => by
    simp only [List.modify_succ_cons, List.map_cons, List.sum_cons]
    have := sum_modify_le h g δ hg l i
    omega

theorem formsSize_modify (forms : List (List Form)) (i j : ℕ) (g : Form) (w : E) :
    formsSize (forms.modify i fun row ↦ row.modify j fun f ↦ f.addScaled g w) ≤
      formsSize forms + termsWeight g :=
  sum_modify_le (fun row ↦ (row.map termsWeight).sum) _ _ (fun row ↦ sum_modify_le _ _ _
    (fun f ↦ addScaled_weight f g w) row j) forms i

/-- **A side's accumulation** adds at most its blocks' weighed terms to the forms. -/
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
      have := blockForm_weight b sideWeights sideBeta
      simp only [blocksSize, blockSize, List.map_cons, List.sum_cons] at this ⊢
      omega

theorem forall_modify {α : Type} (P : α → Prop) (g : α → α) (hg : ∀ x, P x → P (g x)) :
    ∀ (l : List α) (i : ℕ), (∀ x ∈ l, P x) → ∀ x ∈ l.modify i g, P x
  | [], _, _ => by simp
  | a :: l, 0, h => by
    simp only [List.modify_zero_cons, List.mem_cons, forall_eq_or_imp] at h ⊢
    exact ⟨hg a h.1, h.2⟩
  | a :: l, i + 1, h => by
    simp only [List.modify_succ_cons, List.mem_cons, forall_eq_or_imp] at h ⊢
    exact ⟨h.1, forall_modify P g hg l i h.2⟩

/-- **A side's accumulation keeps three forms per table.** -/
theorem rows_accumulateSide (forms : List (List Form)) (side : ℕ) (blocks : List BusBlock)
    (sideLayout : BusLayout) (fps sideWeights : List E) (sideBeta : E) (point : List E)
    (treeValue : E) (h : ∀ row ∈ forms, row.length = 3) :
    ∀ row ∈ (accumulateSide forms side blocks sideLayout fps sideWeights sideBeta point
      treeValue).1, row.length = 3 := by
  unfold accumulateSide
  dsimp only
  generalize sideLayout.tables.map (·.eqAbove point) = sels
  suffices ∀ (bs : List BusBlock) (sels : List E) (acc : List (List Form) × E),
      (∀ row ∈ acc.1, row.length = 3) →
      ∀ row ∈ ((List.zip sels bs).foldl (fun (x : List (List Form) × E) (y : E × BusBlock) ↦
        (x.1.modify y.2.owner fun row ↦ row.modify side fun f ↦
            f.addScaled (blockForm y.2 sideWeights sideBeta) y.1,
          x.2 + y.1 * paddingWeight (point.take y.2.logRows) y.2.rows *
            ((blockForm y.2 sideWeights sideBeta).evaluate
              ((tables.getD y.2.owner default).padding.getD · 0) + 1))) acc).1, row.length = 3
    from this blocks sels (forms, 0) h
  intro bs
  induction bs with
  | nil => intro sels acc h; simpa using h
  | cons b bs ih =>
    intro sels acc h
    cases sels with
    | nil => simpa using h
    | cons sel sels =>
      simp only [List.zip_cons_cons, List.foldl_cons]
      exact ih sels _ (forall_modify _ _ (fun row hr ↦ by rw [List.length_modify]; exact hr)
        acc.1 b.owner h)

/-! ## Layouts -/

/-- **What a layout the verifier builds bounds.** -/
structure LayoutShape (layout : Layout) : Prop where
  logMemory_le : layout.logMemory ≤ 30
  logBytecode_le : layout.logBytecode ≤ 30
  bytecode_le : layout.bytecode.length ≤ 2 ^ 35
  heights_length : layout.tableLogHeights.length = 6
  heights_le : ∀ h ∈ layout.tableLogHeights, h ≤ 30
  blocks : ∃ rs, rs.length = 6 ∧
    (layout.push, layout.pull, layout.count) = busBlocks layout.tableLogHeights rs
  placements : ∀ p ∈ layout.placements, ∀ pl ∈ p, pl.variableCount ≤ 36

theorem placementsOf_vc {kappas : List ℕ} {B : ℕ} (hk : ∀ k ∈ kappas, k ≤ B) :
    ∀ p ∈ (placementsOf kappas).1, ∀ pl ∈ p, pl.variableCount ≤ B := by
  intro p hp pl hpl
  unfold placementsOf at hp
  simp only [List.mem_map] at hp
  obtain ⟨⟨kappa, column⟩, hmem, rfl⟩ := hp
  have hkm : kappa ∈ kappas := by
    have := List.mem_map_of_mem (f := Prod.fst) hmem
    rwa [List.zipIdx_map_fst] at this
  dsimp only at hpl
  split at hpl
  · simp only [Option.mem_def, Option.some.injEq] at hpl; subst hpl; exact hk _ hkm
  · split at hpl
    · simp at hpl
    · simp only [Option.mem_def, Option.some.injEq] at hpl; subst hpl; exact hk _ hkm

theorem qkeccakSlotBits_eq : qkeccakSlotBits = 6 := by decide

theorem columnKappas_le {lm lb : ℕ} {hs : List ℕ} (hlm : lm ≤ 30) (hlb : lb ≤ 30)
    (hh : ∀ h ∈ hs, h ≤ 30) : ∀ k ∈ columnKappas lm lb hs, k ≤ 36 := by
  have hg : ∀ i, hs.getD i 0 ≤ 30 := fun i ↦ by
    rw [List.getD_eq_getElem?_getD]
    cases h : hs[i]? with
    | none => simp
    | some x => exact hh x (List.mem_of_getElem? h)
  intro k hk
  simp only [columnKappas, qkeccakSlotBits_eq, List.cons_append, List.nil_append, List.mem_cons,
    List.mem_flatMap, List.mem_replicate] at hk
  have := hg opKeccak
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | ⟨t, _, _, rfl⟩
  all_goals first | omega | (have := hg t.opcode; omega)

/-- **A layout `buildLayout` returns** has the verifier's shape. -/
theorem buildLayout_shape {bytecode : List K} {logMemory : ℕ} {tableRows : List ℕ}
    {layout : Layout} (h : buildLayout bytecode logMemory tableRows = some layout) :
    LayoutShape layout := by
  have hb := layoutBounds_of_buildLayout h
  unfold buildLayout at h
  split at h
  · cases h
  · rename_i logLength hlog
    split_ifs at h with hc
    obtain ⟨-, -, -, -, hl30, hrows⟩ := hc
    simp only [Option.some.injEq] at h
    subst h
    have hlen : bytecode.length ≤ 2 ^ 35 := by
      unfold log2Strict at hlog
      split_ifs at hlog with hp
      simp only [Option.some.injEq] at hlog
      unfold bitLength at hlog
      split_ifs at hlog with h0
      · omega
      · have := Nat.lt_log2_self (n := bytecode.length)
        have hbb : busBits = 4 := rfl
        have h35 : bytecode.length.log2 + 1 ≤ 35 := by omega
        exact this.le.trans (Nat.pow_le_pow_right (by omega) h35)
    exact ⟨hb.logMemory_le, hb.logBytecode_le, hlen, hb.heights_length, hb.heights_le,
      ⟨tableRows, hrows, rfl⟩, placementsOf_vc (columnKappas_le hb.logMemory_le hb.logBytecode_le
        hb.heights_le)⟩

end
end Recursion.CV