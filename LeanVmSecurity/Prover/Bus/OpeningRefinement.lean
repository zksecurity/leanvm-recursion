/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.SourceRefinement
public import LeanVmSecurity.Prover.Bus.TableRefinement
/-! Terminal packed openings interpreted as columns of the retained logical witness. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Arithmetization
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- Native padded rows are precisely the rows of their retained logical stack. -/
theorem Input.Refines.stackRows {prog : Semantics.Program} (input : Input prog)
    (w : Witness prog) (refines : input.Refines w) (t : Fin 6) :
    (Prover.logicalStack w).rows t = (input.rows[t].map (Array.map BF64.Word.toField)).toList := by
  rw [refines.rows t]
  simp only [Stack.rows, Prover.logicalStack, Prover.paddedRows, Array.toList_append,
    Array.toList_replicate, List.size_toArray]

/-- Native row and column lookup, including default zeros, agrees with the logical stack. -/
theorem Input.Refines.rowColumn {prog : Semantics.Program} (input : Input prog)
    (w : Witness prog) (refines : input.Refines w) (t : Fin 6) (i c : Nat) :
    (((Prover.logicalStack w).rows t)[i]?.getD #[])[c]?.getD 0 =
      ((input.rows[t][i]!)[c]!).toField := by
  rw [refines.stackRows input w t]
  simp only [Array.getElem?_toList, Array.getElem?_map, getElem!_def]
  cases input.rows[t][i]? with
  | none => rfl
  | some row =>
    simp only [Option.map_some, Option.getD_some, Array.getElem?_map]
    cases row[c]? <;> rfl

/-- Every padded native table has its retained power-of-two row count. -/
theorem Input.Refines.rowCount {prog : Semantics.Program} (input : Input prog)
    (w : Witness prog) (refines : input.Refines w) (t : Fin 6) :
    input.rows[t].size = 2 ^ input.layout.height t := by
  have sizes := congrArg Array.size (refines.rows t)
  simpa only [Array.size_map, Prover.paddedRows_size, refines.layout] using sizes

/-- A successful packed opening on an honest native input is the retained logical column MLE. -/
theorem columnOpening_protocol {prog : Semantics.Program} (input : Input prog)
    (w : Witness prog) (refines : input.Refines w) (t : Fin 6) (c : Nat)
    (point : Array Scalar) (dimension : point.size = input.layout.height t)
    (value : Scalar)
    (success : columnOpening input.rows[t] c (point.map CompStark.Sumcheck.prepare) = .ok value) :
    value.toField = Protocol.column (Prover.logicalStack w) input.layout t c
      (point.toList.map BF64.WordExt3.toField) := by
  rw [columnOpening_refines _ _ _ _ success, mleBasePrepared_eq]
  have size : (input.rows[t].map fun row => row[c]!).size = 2 ^ point.toList.length := by
    simp only [Array.size_map, Array.length_toList, dimension, refines.rowCount input w t]
  have evaluates := mleBase_protocol point.toList (input.rows[t].map fun row => row[c]!) size
  rw [Array.toArray_toList] at evaluates
  rw [evaluates]
  unfold Protocol.column
  rw [Array.length_toList, dimension]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [refines.rowColumn input w t i.val c]
  have bound : i.val < input.rows[t].size := by rw [refines.rowCount input w t]; exact i.isLt
  rw [getElem!_pos (input.rows[t].map fun row => row[c]!) i.val
    (by simpa only [Array.size_map] using bound), Array.getElem_map,
    getElem!_pos input.rows[t] i.val bound]


/-- A successful ordered array traversal retains its size and every executed coordinate. -/
theorem arrayMapM_coordinates {α β : Type} (f : α → Except String β)
    (xs : Array α) (ys : Array β) (success : xs.mapM f = .ok ys) :
    xs.size = ys.size ∧ ∀ i (hi : i < xs.size) (hj : i < ys.size),
      f xs[i] = .ok ys[i] := by
  have lists : xs.toList.mapM f = .ok ys.toList := by
    rw [← Array.toList_mapM, success]
    rfl
  have entries := listMapM_coordinates f xs.toList ys.toList lists
  simpa only [Array.length_toList, Array.getElem_toList] using entries

/-- The terminal value traversal contains exactly the requested column openings in production order. -/
theorem tableOpening_coordinates {prog : Semantics.Program} (input : Input prog)
    (point : Array Scalar) (values : Vector (Array Scalar) 6)
    (success : (Vector.ofFn fun t =>
      (Array.ofFn fun c : Fin (tableValueWidth t) =>
        columnOpening input.rows[t] (tableValueColumn t c)
          ((point.map CompStark.Sumcheck.prepare).extract 0 (input.layout.height t))).mapM id).mapM id = .ok values)
    (t : Fin 6) :
    values[t].size = tableValueWidth t ∧ ∀ c : Fin (tableValueWidth t),
      columnOpening input.rows[t] (tableValueColumn t c)
        ((point.map CompStark.Sumcheck.prepare).extract 0 (input.layout.height t)) = .ok (values[t][c.val]!) := by
  have table := vectorMapM_coordinates id _ values success t
  have atIndex {α : Type} (f : Fin 6 → α) : (Vector.ofFn f)[t] = f t := by
    exact Vector.getElem_ofFn t.isLt
  rw [atIndex] at table
  change (Array.ofFn fun c : Fin (tableValueWidth t) =>
    columnOpening input.rows[t] (tableValueColumn t c)
      ((point.map CompStark.Sumcheck.prepare).extract 0 (input.layout.height t))).mapM id = .ok values[t] at table
  have entries := arrayMapM_coordinates id _ _ table
  have size : values[t].size = tableValueWidth t := by
    simpa only [Array.size_ofFn] using entries.1.symm
  refine ⟨size, ?_⟩
  intro c
  have coordinate := entries.2 c.val
    (by simpa only [Array.size_ofFn] using c.isLt) (by rw [size]; exact c.isLt)
  rw [getElem!_pos (values[t]) c.val (by rw [size]; exact c.isLt)]
  simpa only [id_eq, Array.getElem_ofFn] using coordinate

/-- Actual native table outputs retain their sampled xi and all terminal opening effects. -/
theorem proveTables_openings (prog : Semantics.Program) (input : Input prog) (bus : Result)
    (writer finalWriter : Writer) (result : TableResult)
    (success : proveTables prog input bus writer = .ok (result, finalWriter)) :
    result.xi = writer.sample.1 ∧ ∀ t : Fin 6,
      result.values[t].size = tableValueWidth t ∧ ∀ c : Fin (tableValueWidth t),
      columnOpening input.rows[t] (tableValueColumn t c)
        ((result.point.map CompStark.Sumcheck.prepare).extract 0 (input.layout.height t)) =
          .ok (result.values[t][c.val]!) := by
  simp only [proveTables, Vector.forIn_pure_yield_eq_foldl, bind, Except.bind] at success
  split at success
  · cases success
  · split at success
    · cases success
    · rename_i values opened
      simp only [pure, Except.pure] at success
      cases success
      exact ⟨rfl, fun t => tableOpening_coordinates input _ values opened t⟩


/-- Every successful native table proof exports the complete shared table point dimension. -/
theorem proveTables_point_size (prog : Semantics.Program) (input : Input prog) (bus : Result)
    (writer finalWriter : Writer) (result : TableResult)
    (success : proveTables prog input bus writer = .ok (result, finalWriter)) :
    result.point.size = input.layout.maxHeight := by
  simp only [proveTables, Vector.forIn_pure_yield_eq_foldl, bind, Except.bind] at success
  split at success
  · cases success
  · rename_i state rounds
    split at success
    · cases success
    · simp only [pure, Except.pure] at success
      cases success
      simpa only [Layout.maxHeight] using (tableRounds_complete_weights input bus _ _ _ _ state rounds).1

/-- Every terminal value emitted by the actual native table prover is the retained logical column. -/
theorem proveTables_columns (prog : Semantics.Program) (input : Input prog)
    (w : Witness prog) (refines : input.Refines w) (bus : Result)
    (writer finalWriter : Writer) (result : TableResult)
    (success : proveTables prog input bus writer = .ok (result, finalWriter))
    (t : Fin 6) (c : Fin (tableValueWidth t)) :
    (result.values[t][c.val]!).toField =
      Protocol.column (Prover.logicalStack w) input.layout t (tableValueColumn t c)
        ((result.point.extract 0 (input.layout.height t)).toList.map BF64.WordExt3.toField) := by
  have opened := (proveTables_openings prog input bus writer finalWriter result success).2 t |>.2 c
  rw [← Array.map_extract] at opened
  apply columnOpening_protocol input w refines t (tableValueColumn t c) _ _ _ opened
  rw [Array.size_extract, Nat.min_eq_left, Nat.sub_zero]
  rw [proveTables_point_size prog input bus writer finalWriter result success]
  exact input.layout.height_le_maxHeight t

end
end LeanVmSecurity.Prover.Bus
