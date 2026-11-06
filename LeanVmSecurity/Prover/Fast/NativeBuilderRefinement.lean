/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.NativePreparationRefinement

/-! Physical-piece preparation and complete direct-builder agreement with the reference stack. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast.Native
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol LeanVmSecurity.Instance BF64

/-- The table enumeration selects Keccak exactly at physical table index five. -/
theorem tableOpcode_keccak (table : Fin 6) : tableOpcode table = .keccak ↔ table.val = 5 := by
  fin_cases table <;> decide

/-- All native count buffers fit the padded height of their corresponding reference table. -/
theorem tableCounts_height (prog : Program) (machine : Machine n) (memoryLog : Nat) (table : Fin 6) :
    (tableCountsFrom machine.steps.toList (Array.replicate 6 0))[table.val]! ≤
      2 ^ (witnessLayout ((machine.view memoryLog).witness prog)).height table := by
  rw [tableCounts_get!]
  have counts := tableCounts_witness prog machine memoryLog table
  rw [tableCounts_get] at counts
  rw [counts]
  exact executed_le_height (witnessLayout ((machine.view memoryLog).witness prog)) table

section
attribute [local irreducible] List.foldl
set_option backward.isDefEq.respectTransparency true in
/-- Native piece preparation installs the exact reference padding at every unexecuted physical table coordinate. -/
theorem preparePieces_padding (prog : Program) (machine : Machine (2 ^ memoryLog))
    (cap : memoryLog ≤ maxLogMem) (capacityBound : (liveWords ((machine.view memoryLog).witness prog)).size ≤ capacity)
    (fits : (ByteArray.zeros (8 * capacity)).size < USize.size)
    (table : Fin 6) (column : Nat) (physical : column < physicalWidth table)
    (row : Fin (2 ^ (witnessLayout ((machine.view memoryLog).witness prog)).height table))
    (padding : (((machine.view memoryLog).witness prog).rows (tableOpcode table)).length ≤ row.val) :
    let w := (machine.view memoryLog).witness prog
    let layout := witnessLayout w
    let counts := tableCountsFrom machine.steps.toList (Array.replicate 6 0)
    let prepared := (pieces prog layout).foldl (preparePiece prog machine layout counts)
      (⟨ByteArray.zeros (8 * capacity), fits⟩, 0, initialRoutes)
    (wordAt prepared.1 (routeAddress w table column physical row.val)).toField =
      (paddingRow (tableOpcode table))[column]?.getD 0 := by
  dsimp only
  let w := (machine.view memoryLog).witness prog
  let layout := witnessLayout w
  let counts := tableCountsFrom machine.steps.toList (Array.replicate 6 0)
  let initial : Bytes := ⟨ByteArray.zeros (8 * capacity), fits⟩
  let piece := routePiece table column physical
  let localIndex := routeLocal layout table column row.val
  let index : Fin capacity := ⟨routeAddress w table column physical row.val,
    (routeAddress_live w (view_wellShaped machine cap) table column physical row).trans_le capacityBound⟩
  have totalBound : 0 + ((pieces prog layout).map (fun p => 2 ^ p.height prog layout)).sum ≤ capacity := by
    rw [Nat.zero_add, ← liveWords_length w (view_wellShaped machine cap)]
    exact capacityBound
  have memoryBound : 2 ^ memoryLog ≤ 2 ^ layout.memoryLog := by
    change 2 ^ memoryLog ≤ 2 ^ (imageOf w.data).1
    rw [imageOf_view_log machine cap]
  have countBound := tableCounts_height prog machine memoryLog 5
  have localBound := routeLocal_bound prog layout table column physical row
  have isolated := preparePieces_piece prog machine layout counts memoryBound countBound
    (pieces prog layout) piece (mem_pieces prog layout piece)
    (initial, 0, initialRoutes) (ByteArray.size_zeros _) totalBound index localIndex localBound
    (by simp only [index, routeAddress, placement, localIndex, piece, layout, w, Nat.zero_add])
  change (wordAt ((pieces prog layout).foldl (preparePiece prog machine layout counts)
    (initial, 0, initialRoutes)).1 index.val).toField = _
  rw [isolated]
  dsimp only
  simp only [Nat.zero_add]
  let origin := (((pieces prog layout).take ((pieces prog layout).idxOf piece)).map
    (fun p => 2 ^ p.height prog layout)).sum
  have pieceBound : origin + 2 ^ piece.height prog layout ≤ capacity :=
    (piecePrefix_bound prog layout (pieces prog layout) piece (mem_pieces prog layout piece)).trans
      (by simpa only [Nat.zero_add] using totalBound)
  have coordinate : index.val = origin + localIndex := rfl
  have after : counts[table.val]! ≤ row.val := by
    have count := tableCounts_witness prog machine memoryLog table
    rw [tableCounts_get] at count
    rw [tableCounts_get!]
    exact count.trans_le padding
  change (wordAt (preparePiece prog machine layout counts (initial, origin, initialRoutes) piece).1 index.val).toField = _
  by_cases ht : table.val = 5
  ·
    have tableEq : table = 5 := Fin.ext ht
    subst table
    rw [show tableOpcode 5 = .keccak from rfl]
    by_cases packed : column < 14 ∨ 40 ≤ column
    ·
      have belongs : packedColumn 5 column := ⟨rfl, by change column < 90 at physical; omega⟩
      have pieceEq : piece = .keccak := by
        simp only [piece, routePiece, ht, ↓reduceDIte, packed]
      have localEq : localIndex = keccakSlot column * 2 ^ layout.height 5 + row.val := by
        simp only [localIndex, routeLocal, belongs, ↓reduceIte]
      have region : origin + 64 * 2 ^ layout.height 5 ≤ capacity := by
        rw [pieceEq, Piece.height, pow_add] at pieceBound
        omega
      rw [coordinate, localEq, pieceEq]
      change (wordAt ((List.range 64).foldl (prepareSlot layout counts origin) (initial, initialRoutes)).1
        (origin + (keccakSlot column * 2 ^ layout.height 5 + row.val))).toField = _
      rw [← Nat.add_assoc, prepareSlots_wordAt layout counts origin (keccakSlot column) row.val
        countBound (keccakSlot_lt belongs) row.isLt region (initial, initialRoutes) (ByteArray.size_zeros _)]
      have reference := keccak_slot_padding (keccakSlot column) (keccakSlot_lt belongs)
      change (paddingRow .keccak)[slotColumn (keccakSlot column)]?.getD 0 = _ at reference
      rw [slotColumn_keccakSlot column belongs] at reference
      rw [reference]
      have afterFive : counts[5]! ≤ row.val := after
      by_cases middle : 25 ≤ keccakSlot column ∧ keccakSlot column < 50
      · rw [ite_eq_left ⟨afterFive, middle⟩, ite_eq_left middle]
      · rw [ite_eq_right (by omega), ite_eq_right middle, wordAt_zeros]
    ·
      have pieceEq : piece = .column 5 ⟨column - 14, by change column - 14 < 26; omega⟩ := by
        simp only [piece, routePiece, ht, ↓reduceDIte, packed]
      rw [pieceEq]
      change (wordAt initial index.val).toField = _
      rw [wordAt_zeros, keccak_padding_word column physical, ite_eq_right (by omega)]
      rfl
  ·
    have notKeccak : tableOpcode table ≠ .keccak := fun equal => ht ((tableOpcode_keccak table).mp equal)
    have pieceEq : piece = .column table ⟨column, by simpa only [physicalWidth, committedWidth, ht, ↓reduceIte] using physical⟩ := by
      simp only [piece, routePiece, ht, ↓reduceDIte]
    rw [pieceEq]
    change (wordAt initial index.val).toField = _
    rw [wordAt_zeros, ordinary_padding_word _ notKeccak]
    rfl
end

end LeanVmSecurity.Prover.Fast.Native
