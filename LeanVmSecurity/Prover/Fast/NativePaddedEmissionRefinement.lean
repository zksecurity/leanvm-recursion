/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.NativeBuilderRefinement

/-! Reference padded rows recovered from chronological native emission. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast.Native
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol LeanVmSecurity.Instance BF64

/-- Default-zero native row reads commute with field interpretation, including absent coordinates. -/
theorem wordAtColumn_map (words : Array Word) (index : Nat) :
    words[index]!.toField = (words.map Word.toField)[index]?.getD 0 := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases words[index]? <;> rfl

/-- Filtering native records and interpreting a column produces the exact reference executed column. -/
theorem witness_column (prog : Program) (machine : Machine (2 ^ memoryLog))
    (hf : 24 * 2 ^ memoryLog < USize.size) (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1)
    (built : WordBook.build (2 ^ memoryLog) hf = .ok machine.book)
    (addressed : machine.Addressed machine.book) (table : Fin 6) (column : Nat) :
    ((machine.steps.toList.filter (fun step => Native.table step.instruction = table.val)).map
      (fun step => (row machine step)[column]!)).map Word.toField =
      (((machine.view memoryLog).witness prog).rows (tableOpcode table)).map (fun row => row[column]?.getD 0) := by
  rw [witness_rows]
  simp only [table_opcode, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro step member
  have source : step ∈ machine.steps := by
    exact Array.mem_toList_iff.mp (List.mem_filter.mp member).1
  rw [wordAtColumn_map, row_eq memoryLog hf bound machine.book built machine step (addressed step source)]

/-- Reading a reference padded table selects its executed prefix or its exact padding row. -/
theorem paddedRows_word {prog : Program} (w : Witness prog) (table : Fin 6) (column : Nat)
    (row : Fin (2 ^ (witnessLayout w).height table)) :
    ((paddedRows w table)[row.val]?.getD #[])[column]?.getD 0 =
      if row.val < (w.rows (tableOpcode table)).length then
        ((w.rows (tableOpcode table))[row.val]?.getD #[])[column]?.getD 0
      else (paddingRow (tableOpcode table))[column]?.getD 0 := by
  unfold paddedRows
  by_cases executed : row.val < (w.rows (tableOpcode table)).length
  · rw [Array.getElem?_append_left (by simpa only [List.size_toArray] using executed)]
    simp only [List.getElem?_toArray, executed, ↓reduceIte]
  · rw [Array.getElem?_append_right (by simp only [List.size_toArray]; omega)]
    simp only [Array.getElem?_replicate, List.size_toArray, executed, ↓reduceIte]
    rw [ite_eq_left (by have hi := row.isLt; omega)]
    rfl

/-- Interpreting an optional native word read preserves both an executed value and its fallback word. -/
theorem getD_word_map (words : List Word) (index : Nat) (fallback : Word) :
    (words[index]?.getD fallback).toField = (words.map Word.toField)[index]?.getD fallback.toField := by
  rw [List.getElem?_map]
  cases words[index]? <;> rfl

/-- Reading one executed column optionally preserves the row's default-zero coordinate convention. -/
theorem getD_column_map (rows : List (Array K)) (index column : Nat) (fallback : K) :
    (rows.map (fun row => row[column]?.getD 0))[index]?.getD fallback =
      if index < rows.length then (rows[index]?.getD #[])[column]?.getD 0 else fallback := by
  rw [List.getElem?_map]
  by_cases inside : index < rows.length
  · rw [ite_eq_left inside, List.getElem?_eq_getElem inside]
    rfl
  · rw [ite_eq_right inside, List.getElem?_eq_none (by omega)]
    rfl

/-- Preparing physical pieces and emitting all native records recovers every reference padded table coordinate. -/
theorem preparedEmission_table (prog : Program) (machine : Machine (2 ^ memoryLog))
    (cap : memoryLog ≤ maxLogMem) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1)
    (built : WordBook.build (2 ^ memoryLog) hf = .ok machine.book)
    (addressed : machine.Addressed machine.book)
    (capacityBound : (liveWords ((machine.view memoryLog).witness prog)).size ≤ capacity)
    (fits : (ByteArray.zeros (8 * capacity)).size < USize.size)
    (table : Fin 6) (column : Nat) (physical : column < physicalWidth table)
    (index : Fin (2 ^ (witnessLayout ((machine.view memoryLog).witness prog)).height table)) :
    let w := (machine.view memoryLog).witness prog
    let layout := witnessLayout w
    let counts := tableCountsFrom machine.steps.toList (Array.replicate 6 0)
    let prepared := (pieces prog layout).foldl (preparePiece prog machine layout counts)
      (⟨ByteArray.zeros (8 * capacity), fits⟩, 0, initialRoutes)
    let emitted := machine.steps.toList.foldl (emitStep machine prepared.2.2) (prepared.1, Array.replicate 6 0)
    (wordAt emitted.1 (routeAddress w table column physical index.val)).toField =
      ((paddedRows w table)[index.val]?.getD #[])[column]?.getD 0 := by
  dsimp only
  let w := (machine.view memoryLog).witness prog
  let layout := witnessLayout w
  let counts := tableCountsFrom machine.steps.toList (Array.replicate 6 0)
  let initial : Bytes := ⟨ByteArray.zeros (8 * capacity), fits⟩
  let prepared := (pieces prog layout).foldl (preparePiece prog machine layout counts) (initial, 0, initialRoutes)
  have routes : ∀ (t : Fin 6) c (physical : c < physicalWidth t),
      (prepared.2.2[t.val]!)[c]! = (8 * routeAddress w t c physical 0).toUSize :=
    fun t c physical => preparePieces_placement prog machine initial t c physical
  have size : prepared.1.data.size = 8 * capacity :=
    (preparePieces_size ..).trans (ByteArray.size_zeros _)
  have heights : ∀ t : Fin 6, (machine.steps.toList.filter
      (fun step => Native.table step.instruction = t.val)).length ≤ 2 ^ layout.height t := by
    intro t
    rw [← tableCounts_get!]
    exact tableCounts_height prog machine memoryLog t
  have emitted := emitSteps_wordAt w (view_wellShaped machine cap) machine prepared.2.2 routes
    capacityBound prepared.1 size table column physical index machine.steps.toList heights
  rw [emitted, getD_word_map, witness_column prog machine hf bound built addressed table column,
    getD_column_map, paddedRows_word]
  split
  · rfl
  · next padding =>
    exact preparePieces_padding prog machine cap capacityBound fits table column physical index (by omega)

end LeanVmSecurity.Prover.Fast.Native
