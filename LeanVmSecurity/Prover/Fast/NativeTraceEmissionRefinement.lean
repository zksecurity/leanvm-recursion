/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.NativeEmissionRefinement

/-! Chronological prefix counters and complete direct trace emission. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast.Native
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol LeanVmSecurity.Instance BF64

/-- Incrementing one present table counter equals its checked in-place counter replacement. -/
theorem counter_modify (counts : Array Nat) (i : Nat) (inside : i < counts.size) :
    counts.modify i (· + 1) = counts.set! i (counts[i]! + 1) := by
  simp only [Array.modify, Array.modifyM, ↓reduceDIte, pure_bind, Id.run_pure,
    getElem!_pos counts i inside, Array.set!, Array.setIfInBounds, inside]

/-- Each chronological row emission advances precisely its own logical table prefix. -/
theorem emitStep_positions (machine : Machine n) (routes : Array (Array USize))
    (state : Bytes × Array Nat) (shape : state.2.size = 6) (step : WordStep) :
    (emitStep machine routes state step).2 = state.2.modify (table step.instruction) (· + 1) := by
  exact (counter_modify state.2 _ (by rw [shape]; exact table_bound _)).symm

/-- Complete chronological row emission computes the exact six filtered prefix lengths. -/
theorem emitSteps_positions (machine : Machine n) (routes : Array (Array USize))
    (steps : List WordStep) (state : Bytes × Array Nat) (shape : state.2.size = 6) :
    (steps.foldl (emitStep machine routes) state).2 = tableCountsFrom steps state.2 := by
  induction steps generalizing state with
  | nil => rfl
  | cons step steps ih =>
    rw [List.foldl_cons, ih _ (by simp only [emitStep, Array.size_set!]; exact shape),
      emitStep_positions machine routes state shape step]
    rfl

/-- The complete row-emission pass retains the committed buffer's allocated byte count. -/
theorem emitSteps_size (machine : Machine n) (routes : Array (Array USize))
    (steps : List WordStep) (state : Bytes × Array Nat) :
    (steps.foldl (emitStep machine routes) state).1.data.size = state.1.data.size := by
  induction steps generalizing state with
  | nil => rfl
  | cons step steps ih =>
    rw [List.foldl_cons, ih]
    exact emitRow_size ..

/-- Native table-counter reads equal the exact filtered chronological prefix lengths. -/
theorem tableCounts_get! (steps : List WordStep) (t : Fin 6) :
    (tableCountsFrom steps (Array.replicate 6 0))[t.val]! =
      (steps.filter (fun step => table step.instruction = t.val)).length := by
  have inside : t.val < (tableCountsFrom steps (Array.replicate 6 0)).size := by
    rw [tableCountsFrom_size, Array.size_replicate]
    exact t.isLt
  rw [getElem!_pos (tableCountsFrom steps (Array.replicate 6 0)) t.val inside]
  simpa only [Array.getElem?_eq_getElem inside, Option.getD_some] using tableCounts_get steps t

/-- Direct counter reads give the exact reference layout, including the recovered memory logarithm. -/
theorem builder_layout_get! (prog : Program) (machine : Machine (2 ^ memoryLog))
    (cap : memoryLog ≤ maxLogMem) :
    (Layout.mk (fun t => (tableCountsFrom machine.steps.toList (Array.replicate 6 0))[t.val]!) memoryLog) =
      witnessLayout ((machine.view memoryLog).witness prog) := by
  unfold witnessLayout
  rw [imageOf_view_log machine cap]
  congr 1
  funext t
  rw [tableCounts_get!]
  have exactCount := tableCounts_witness prog machine memoryLog t
  rw [tableCounts_get] at exactCount
  exact exactCount

/-- The reference live buffer has exactly the sum of its sorted physical piece lengths. -/
theorem liveWords_length {prog : Program} (w : Witness prog) (shape : WellShapedData w.data) :
    (liveWords w).size = ((pieces prog (witnessLayout w)).map
      (fun piece => 2 ^ piece.height prog (witnessLayout w))).sum := by
  simp only [liveWords, Array.size_flatten, List.map_toArray, List.sum_toArray,
    List.map_map, Function.comp_def, pieceWords_size w shape]

/-- The direct builder allocates and returns exactly the reference committed bytes, including PCS tail padding. -/
theorem stack_size (prog : Program) (machine : Machine (2 ^ memoryLog))
    (cap : memoryLog ≤ maxLogMem) (result : ByteArray)
    (success : stack memoryLog prog machine = .ok result) :
    result.size = 8 * committedLength ((machine.view memoryLog).witness prog) := by
  rw [stack_eq_builderModel] at success
  unfold builderModel at success
  simp only [builder_layout_get! prog machine cap] at success
  split at success
  · cases success
    rw [emitSteps_size, preparePieces_size]
    simp only [ByteArray.size_zeros, Fast.stackLog_eq, committedLength,
      liveWords_length _ (view_wellShaped machine cap)]
  · cases success

/-- Appending one row adds exactly its one new indexed value to an optional chronological read. -/
theorem getD_append_singleton (values : List Word) (value : Word) (index : Nat) (fallback : Word) :
    (values ++ [value])[index]?.getD fallback =
      if values.length = index then value else values[index]?.getD fallback := by
  by_cases before : index < values.length
  · rw [List.getElem?_append_left before, ite_eq_right (by omega)]
  · rw [List.getElem?_append_right (by omega)]
    by_cases here : values.length = index
    · subst index
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, ↓reduceIte]
    · rw [ite_eq_right here, List.getElem?_eq_none (by simp only [List.length_singleton]; omega),
        List.getElem?_eq_none (by omega)]

/-- The complete emission pass contains every executed row at its exact filtered chronological index. -/
theorem emitSteps_wordAt {prog : Program} (w : Witness prog) (shape : WellShapedData w.data)
    (machine : Machine n) (routes : Array (Array USize))
    (routed : ∀ (t : Fin 6) c (physical : c < physicalWidth t),
      (routes[t.val]!)[c]! = (8 * routeAddress w t c physical 0).toUSize)
    (capacityBound : (liveWords w).size ≤ capacity) (bytes : Bytes) (size : bytes.data.size = 8 * capacity)
    (queryTable : Fin 6) (queryColumn : Nat) (queryPhysical : queryColumn < physicalWidth queryTable)
    (queryRow : Fin (2 ^ (witnessLayout w).height queryTable)) (steps : List WordStep)
    (heights : ∀ t : Fin 6, (steps.filter (fun step => table step.instruction = t.val)).length ≤
      2 ^ (witnessLayout w).height t) :
    wordAt ((steps.foldl (emitStep machine routes) (bytes, Array.replicate 6 0)).1)
      (routeAddress w queryTable queryColumn queryPhysical queryRow.val) =
      ((steps.filter (fun step => table step.instruction = queryTable.val)).map
        (fun step => (row machine step)[queryColumn]!))[queryRow.val]?.getD
          (wordAt bytes (routeAddress w queryTable queryColumn queryPhysical queryRow.val)) := by
  revert heights
  induction steps using List.reverseRecOn with
  | nil =>
    intro heights
    rfl
  | append_singleton steps step ih =>
    intro heights
    let t : Fin 6 := ⟨table step.instruction, table_bound _⟩
    have prefixHeights : ∀ t : Fin 6, (steps.filter (fun step => table step.instruction = t.val)).length ≤
        2 ^ (witnessLayout w).height t := by
      intro t
      have bound := heights t
      rw [List.filter_append, List.length_append] at bound
      omega
    have ownBound : (steps.filter (fun s => table s.instruction = t.val)).length <
        2 ^ (witnessLayout w).height t := by
      have bound := heights t
      simp only [List.filter_append, List.filter_singleton, show table step.instruction = t.val from rfl,
        decide_true, Bool.cond_true, List.length_append, List.length_singleton] at bound
      omega
    let state := steps.foldl (emitStep machine routes) (bytes, Array.replicate 6 0)
    have position : state.2[t.val]! = (steps.filter (fun s => table s.instruction = t.val)).length := by
      rw [emitSteps_positions machine routes steps _ (Array.size_replicate ..), tableCounts_get!]
    have emitted := emitRow_wordAt w shape machine step routes[t.val]!
      (steps.filter (fun s => table s.instruction = t.val)).length ownBound
      (routed t) capacityBound state.1 (by exact (emitSteps_size ..).trans size)
      queryTable queryColumn queryPhysical queryRow
    rw [List.foldl_append]
    change wordAt (emitRow machine step routes[t.val]! state.2[t.val]!.toUSize state.1) _ = _
    rw [position, emitted, ih prefixHeights, List.filter_append]
    by_cases same : table step.instruction = queryTable.val
    · simp only [List.filter_singleton, same, decide_true, Bool.cond_true, true_and, List.map_append,
        List.map_cons, List.map_nil, getD_append_singleton]
      have tables : t = queryTable := Fin.ext same
      rw [tables]
      simp only [List.length_map]
    · simp only [List.filter_singleton, same, decide_false, Bool.cond_false, false_and, ↓reduceIte, List.append_nil]

/-- The entire chronological pass preserves memory pieces, finalization pieces and PCS tail coordinates. -/
theorem emitSteps_unrouted {prog : Program} (w : Witness prog) (shape : WellShapedData w.data)
    (machine : Machine n) (routes : Array (Array USize))
    (routed : ∀ (t : Fin 6) c (physical : c < physicalWidth t),
      (routes[t.val]!)[c]! = (8 * routeAddress w t c physical 0).toUSize)
    (capacityBound : (liveWords w).size ≤ capacity) (bytes : Bytes) (size : bytes.data.size = 8 * capacity)
    (query : Fin capacity)
    (outside : ∀ (t : Fin 6) c (physical : c < physicalWidth t)
      (i : Fin (2 ^ (witnessLayout w).height t)), routeAddress w t c physical i.val ≠ query.val)
    (steps : List WordStep)
    (heights : ∀ t : Fin 6, (steps.filter (fun step => table step.instruction = t.val)).length ≤
      2 ^ (witnessLayout w).height t) :
    wordAt ((steps.foldl (emitStep machine routes) (bytes, Array.replicate 6 0)).1) query.val =
      wordAt bytes query.val := by
  revert heights
  induction steps using List.reverseRecOn with
  | nil => intro heights; rfl
  | append_singleton steps step ih =>
    intro heights
    let t : Fin 6 := ⟨table step.instruction, table_bound _⟩
    have prefixHeights : ∀ t : Fin 6, (steps.filter (fun step => table step.instruction = t.val)).length ≤
        2 ^ (witnessLayout w).height t := by
      intro t
      have bound := heights t
      rw [List.filter_append, List.length_append] at bound
      omega
    have ownBound : (steps.filter (fun s => table s.instruction = t.val)).length <
        2 ^ (witnessLayout w).height t := by
      have bound := heights t
      simp only [List.filter_append, List.filter_singleton, show table step.instruction = t.val from rfl,
        decide_true, Bool.cond_true, List.length_append, List.length_singleton] at bound
      omega
    let state := steps.foldl (emitStep machine routes) (bytes, Array.replicate 6 0)
    have position : state.2[t.val]! = (steps.filter (fun s => table s.instruction = t.val)).length := by
      rw [emitSteps_positions machine routes steps _ (Array.size_replicate ..), tableCounts_get!]
    rw [List.foldl_append]
    change wordAt (emitRow machine step routes[t.val]! state.2[t.val]!.toUSize state.1) query.val = _
    rw [position, emitRow_unrouted w shape machine step routes[t.val]!
      (steps.filter (fun s => table s.instruction = t.val)).length ownBound (routed t)
      capacityBound state.1 (by exact (emitSteps_size ..).trans size) query
      (fun c physical => outside t c physical ⟨_, ownBound⟩), ih prefixHeights]

end LeanVmSecurity.Prover.Fast.Native
