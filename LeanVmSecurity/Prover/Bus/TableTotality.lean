/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.GkrTotality
public import LeanVmSecurity.Prover.Bus.FormSize
public import LeanVmSecurity.Prover.Bus.NativeBounds
/-! Allocation and late-join totality of the native six-table sumcheck. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Arithmetization
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- An array traversal succeeds when each indexed operation succeeds. -/
theorem arrayMapM_succeeds {α β : Type} (xs : Array α) (f : α → Except String β)
    (total : ∀ i : Fin xs.size, Succeeds (f xs[i.val])) : Succeeds (xs.mapM f) := by
  obtain ⟨values, success⟩ := vectorMapM_succeeds xs.toVector f (by
    intro i
    exact total i)
  refine ⟨values.toArray, ?_⟩
  change xs.toVector.toArray.mapM f = .ok values.toArray
  rw [← Vector.toArray_mapM, success]
  rfl

/-- Effectful list loops succeed when their body succeeds at every state. -/
theorem forIn_succeeds {α β : Type} (items : List α) (state : β)
    (body : α → β → Except String (ForInStep β))
    (total : ∀ item state, Succeeds (body item state)) : Succeeds (forIn items state body) := by
  induction items generalizing state with
  | nil => exact ⟨state, rfl⟩
  | cons item items ih =>
    obtain ⟨step, success⟩ := total item state
    cases step with
    | done next => exact ⟨next, by simp only [List.forIn_cons, success, bind, Except.bind, pure, Except.pure]⟩
    | yield next => simpa only [List.forIn_cons, success, bind, Except.bind] using ih next

/-- Factor-column allocation succeeds whenever both native dimensions fit. -/
theorem packedColumns_succeeds (width : Nat) (rows : Array (Array Scalar))
    (heightBound : 8 * rows.size < USize.size) (widthBound : 8 * width < USize.size) :
    Succeeds (PackedColumns.ofRows width rows) := by
  unfold Succeeds
  simp only [PackedColumns.ofRows, dite_eq_left heightBound, dite_eq_left widthBound]
  exact ⟨_, rfl⟩

/-- A waiting table can always join when its original rows and compact factor width fit. -/
theorem joinTable_succeeds (form : Grouped) (rows : Array (Array BF64.Word))
    (height remaining : Nat) (state : Option PackedColumns)
    (heightBound : 8 * rows.size < USize.size) (widthBound : 8 * form.width < USize.size) :
    Succeeds (joinTable form rows height remaining state) := by
  by_cases active : remaining < height
  · cases state with
    | some table => exact ⟨some table, by simp only [joinTable, active, ↓reduceIte, pure, Except.pure, bind, Except.bind]⟩
    | none =>
      obtain ⟨table, packed⟩ := packedColumns_succeeds form.width (form.join rows)
        (by simpa only [Grouped.join, Array.size_map] using heightBound) widthBound
      exact ⟨some table, by simp only [joinTable, active, ↓reduceIte, packed, pure, Except.pure, bind, Except.bind]⟩
  · exact ⟨state, by simp only [joinTable, active, ↓reduceIte, pure, Except.pure]⟩

/-- Every active state is present immediately after its successful join. -/
theorem joinTable_present (form : Grouped) (rows : Array (Array BF64.Word))
    (height remaining : Nat) (state result : Option PackedColumns) (active : remaining < height)
    (success : joinTable form rows height remaining state = .ok result) : ∃ table, result = some table := by
  simp only [joinTable, active, ↓reduceIte, bind, Except.bind] at success
  cases state with
  | some table => cases success; exact ⟨table, rfl⟩
  | none =>
    cases packed : PackedColumns.ofRows form.width (form.join rows) with
    | error e => simp only [packed] at success; cases success
    | ok table => simp only [packed, pure, Except.pure] at success; cases success; exact ⟨table, rfl⟩

/-- All six joins succeed without assumptions on their incoming states. -/
theorem joinTables_succeeds {prog : Semantics.Program} (input : Input prog) (forms : Vector Grouped 6)
    (remaining : Nat) (tables : Vector (Option PackedColumns) 6)
    (heightBound : ∀ t : Fin 6, 8 * input.rows[t].size < USize.size)
    (widthBound : ∀ t : Fin 6, 8 * (forms[t]).width < USize.size) :
    Succeeds (joinTables input forms remaining tables) := by
  apply vectorMapM_succeeds
  intro ⟨t, ht⟩
  have h := joinTable_succeeds forms[(⟨t, ht⟩ : Fin 6)] input.rows[(⟨t, ht⟩ : Fin 6)] (input.layout.height ⟨t, ht⟩) remaining tables[(⟨t, ht⟩ : Fin 6)]
      (heightBound ⟨t, ht⟩) (widthBound ⟨t, ht⟩)
  simp only [Fin.getElem_fin] at h
  simpa only [Fin.getElem_fin, Vector.getElem_ofFn, id] using h

/-- Joining all tables ensures every active coordinate has packed columns. -/
theorem joinTables_present {prog : Semantics.Program} (input : Input prog) (forms : Vector Grouped 6)
    (remaining : Nat) (tables joined : Vector (Option PackedColumns) 6)
    (success : joinTables input forms remaining tables = .ok joined) :
    ∀ t : Fin 6, remaining < input.layout.height t → ∃ table, joined[t] = some table := by
  intro t active
  exact joinTable_present _ _ _ _ _ _ active (joinTables_coordinates input forms remaining tables joined success t)

/-- Active-table coefficient accumulation succeeds whenever every active state is present. -/
theorem tableCoefficients_succeeds {prog : Semantics.Program} (input : Input prog)
    (forms : Vector Grouped 6) (remaining : Nat) (tables : Vector (Option PackedColumns) 6)
    (weights : Vector Scalar 6) (equality : ScalarBuffer) (atOne : Bool)
    (present : ∀ t : Fin 6, remaining < input.layout.height t → ∃ table, tables[t] = some table) :
    Succeeds (tableCoefficients input forms remaining tables weights equality atOne) := by
  simp only [tableCoefficients, bind_pure]
  apply forIn_succeeds
  intro t p
  by_cases active : remaining < input.layout.height t
  · obtain ⟨rows, same⟩ := present t active
    unfold Succeeds
    simp only [active, ↓reduceIte, same, pure, Except.pure]
    exact ⟨_, rfl⟩
  · unfold Succeeds
    simp only [active, ↓reduceIte, pure, Except.pure]
    exact ⟨_, rfl⟩

/-- Binding a present active table has no failure branch. -/
theorem bindTable_succeeds (height remaining : Nat) (shared : CompStark.Sumcheck.Prepared)
    (state : Option PackedColumns) (present : remaining < height → ∃ table, state = some table) :
    Succeeds (bindTable height remaining shared state) := by
  by_cases active : remaining < height
  · obtain ⟨table, same⟩ := present active
    exact ⟨some (table.bindHigh shared), by simp only [bindTable, active, ↓reduceIte, same, pure, Except.pure]⟩
  · exact ⟨state, by simp only [bindTable, active, ↓reduceIte, pure, Except.pure]⟩

/-- The six active states restrict successfully after their joins. -/
theorem bindTables_succeeds {prog : Semantics.Program} (input : Input prog) (remaining : Nat)
    (shared : CompStark.Sumcheck.Prepared) (tables : Vector (Option PackedColumns) 6)
    (present : ∀ t : Fin 6, remaining < input.layout.height t → ∃ table, tables[t] = some table) :
    Succeeds (bindTables input remaining shared tables) := by
  apply vectorMapM_succeeds
  intro ⟨t, ht⟩
  have h := bindTable_succeeds (input.layout.height ⟨t, ht⟩) remaining shared tables[(⟨t, ht⟩ : Fin 6)] (present ⟨t, ht⟩)
  simp only [Fin.getElem_fin] at h
  simpa only [Fin.getElem_fin, Vector.getElem_ofFn, id] using h

/-- A descending table round succeeds from every state when its allocations fit. -/
theorem tableRoundStep_succeeds {prog : Semantics.Program} (input : Input prog) (bus : Result)
    (forms : Vector Grouped 6) (sigmas : Vector Scalar 6) (remaining : Nat) (state : TableRoundState)
    (heightBound : ∀ t : Fin 6, 8 * input.rows[t].size < USize.size)
    (widthBound : ∀ t : Fin 6, 8 * (forms[t]).width < USize.size)
    (native : 8 * 2 ^ 40 < USize.size) (bound : remaining ≤ 40) :
    Succeeds (tableRoundStep input bus forms sigmas remaining state) := by
  obtain ⟨equality, packed⟩ := equalityBuffer_succeeds (bus.gkr.point.extract 0 remaining)
    (by simp only [Array.size_extract]; omega) native
  obtain ⟨joined, join⟩ := joinTables_succeeds input forms remaining state.tables heightBound widthBound
  have present := joinTables_present input forms remaining state.tables joined join
  obtain ⟨coeffs, coefficients⟩ := tableCoefficients_succeeds input forms remaining joined state.weights equality
    (equal bus.gkr.point[remaining]! zero) present
  obtain ⟨tables, boundTables⟩ := bindTables_succeeds input remaining
    (CompStark.Sumcheck.prepare ((state.writer.writeAll
      (endpointCubic bus.gkr.point[remaining]! state.claim
        (mul state.waitingWeight ((List.finRange 6).foldl (fun acc t =>
          if input.layout.height t ≤ remaining then add acc sigmas[t] else acc) zero)) coeffs[0] coeffs[1]).toArray).sample.1)) joined present
  unfold Succeeds
  simp only [tableRoundStep, packed, join, coefficients, boundTables, bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩

/-- Every descending late-join round succeeds with the capped allocation bounds. -/
theorem tableRounds_succeeds {prog : Semantics.Program} (input : Input prog) (bus : Result)
    (forms : Vector Grouped 6) (sigmas : Vector Scalar 6) (count : Nat) (state : TableRoundState)
    (heightBound : ∀ t : Fin 6, 8 * input.rows[t].size < USize.size)
    (widthBound : ∀ t : Fin 6, 8 * (forms[t]).width < USize.size)
    (native : 8 * 2 ^ 40 < USize.size) (bound : count ≤ 40) :
    Succeeds (tableRounds input bus forms sigmas count state) := by
  induction count generalizing state with
  | zero => exact ⟨state, rfl⟩
  | succ count ih =>
    obtain ⟨next, step⟩ := tableRoundStep_succeeds input bus forms sigmas count state heightBound widthBound native (by omega)
    obtain ⟨result, rest⟩ := ih next (by omega)
    exact ⟨result, by simp only [tableRounds, step, bind, Except.bind, rest]⟩

/-- Every packed terminal table-column opening succeeds below its row-capacity guard. -/
theorem columnOpening_succeeds (rows : Array (Array BF64.Word)) (column : Nat)
    (point : Array CompStark.Sumcheck.Prepared) (fits : 8 * rows.size < USize.size) :
    Succeeds (columnOpening rows column point) := by
  unfold Succeeds
  simp only [columnOpening, dite_eq_left fits]
  exact ⟨_, rfl⟩

/-- The complete native table prover succeeds for capped tables and bounded bus forms. -/
theorem proveTables_succeeds (prog : Semantics.Program) (input : Input prog) (bus : Result) (writer : Writer)
    (valid : input.layout.Valid) (heightBound : ∀ t : Fin 6, 8 * input.rows[t].size < USize.size)
    (bounded : ∀ s : Fin 3, ∀ t : Fin 6, ((bus.forms[s])[t]).length ≤ 12288)
    (native : 8 * 2 ^ 40 < USize.size) : Succeeds (proveTables prog input bus writer) := by
  let forms := (tableForms bus writer.sample.1).map Grouped.ofForm
  let n := (List.ofFn input.layout.height).foldl max 0
  have widthBound (t : Fin 6) : 8 * (forms[t]).width < USize.size := by
    have width := tableForms_width bus writer.sample.1 bounded t
    have cap : 8 * 81921 < 8 * 2 ^ 40 := by decide +kernel
    simp only [forms, Fin.getElem_fin, Vector.getElem_map]
    simp only [Fin.getElem_fin] at width
    omega
  obtain ⟨state, rounds⟩ := tableRounds_succeeds input bus forms (tableSigmas bus writer.sample.1) n
    ⟨Vector.replicate 6 none, Vector.replicate 6 one, Array.replicate n zero,
      sum (tableSigmas bus writer.sample.1).toArray, one, writer.sample.2⟩
    heightBound widthBound native (by simpa only [n, Layout.maxHeight] using (maxHeight_cap input.layout valid).trans (by decide : 32 ≤ 40))
  let openings := Vector.ofFn fun t : Fin 6 =>
    (Array.ofFn fun c : Fin (tableValueWidth t) =>
      columnOpening input.rows[t] (tableValueColumn t c)
        ((state.point.map CompStark.Sumcheck.prepare).extract 0 (input.layout.height t))).mapM id
  obtain ⟨values, opened⟩ := vectorMapM_succeeds openings id (by
    intro t
    simp only [openings, Fin.getElem_fin, Vector.getElem_ofFn, id]
    apply arrayMapM_succeeds
    intro c
    simp only [Array.getElem_ofFn, id]
    exact columnOpening_succeeds _ _ _ (heightBound t))
  simp only [forms, n] at rounds
  simp only [openings] at opened
  have loop := Vector.forIn_pure_yield_eq_foldl (m := Except String) (xs := values)
    (fun table w => w.writeAll table) state.writer
  simp only [pure, Except.pure] at loop
  unfold Succeeds
  simp only [proveTables, rounds, opened, loop, bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩

end
end LeanVmSecurity.Prover.Bus
