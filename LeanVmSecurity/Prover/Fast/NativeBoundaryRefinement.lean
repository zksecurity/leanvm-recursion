/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.NativePaddedEmissionRefinement

/-! Memory and finalization pieces retained by the complete direct builder. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast.Native
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol LeanVmSecurity.Instance BF64

/-- A local coordinate of any named physical piece is inside the reference live stack. -/
theorem placement_word_live {prog : Program} (w : Witness prog) (shape : WellShapedData w.data)
    (piece : Piece) (index : Fin (2 ^ piece.height prog (witnessLayout w))) :
    (placement w piece).offset + index.val < (liveWords w).size := by
  have bound := (blocks prog (witnessLayout w)).offset_add_pow_le_total
    (pieceIndex prog (witnessLayout w) piece)
  rw [block_size, ← placement_offset, ← liveWords_size w shape] at bound
  have inside := index.isLt
  omega

/-- Memory and finalization pieces retain their standalone prepared contents through the full emission pass. -/
theorem preparedEmission_unroutedPiece (prog : Program) (machine : Machine (2 ^ memoryLog))
    (cap : memoryLog ≤ maxLogMem)
    (capacityBound : (liveWords ((machine.view memoryLog).witness prog)).size ≤ capacity)
    (fits : (ByteArray.zeros (8 * capacity)).size < USize.size)
    (piece : Piece)
    (boundary : ∀ (t : Fin 6) c (physical : c < physicalWidth t), routePiece t c physical ≠ piece)
    (index : Fin (2 ^ piece.height prog (witnessLayout ((machine.view memoryLog).witness prog)))) :
    let w := (machine.view memoryLog).witness prog
    let layout := witnessLayout w
    let counts := tableCountsFrom machine.steps.toList (Array.replicate 6 0)
    let initial : Bytes := ⟨ByteArray.zeros (8 * capacity), fits⟩
    let prepared := (pieces prog layout).foldl (preparePiece prog machine layout counts) (initial, 0, initialRoutes)
    let emitted := machine.steps.toList.foldl (emitStep machine prepared.2.2) (prepared.1, Array.replicate 6 0)
    wordAt emitted.1 ((placement w piece).offset + index.val) =
      wordAt (preparePiece prog machine layout counts (initial, (placement w piece).offset, initialRoutes) piece).1
        ((placement w piece).offset + index.val) := by
  dsimp only
  let w := (machine.view memoryLog).witness prog
  let layout := witnessLayout w
  let counts := tableCountsFrom machine.steps.toList (Array.replicate 6 0)
  let initial : Bytes := ⟨ByteArray.zeros (8 * capacity), fits⟩
  let prepared := (pieces prog layout).foldl (preparePiece prog machine layout counts) (initial, 0, initialRoutes)
  let query : Fin capacity := ⟨(placement w piece).offset + index.val,
    (placement_word_live w (view_wellShaped machine cap) piece index).trans_le capacityBound⟩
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
  have emitted := emitSteps_unrouted w (view_wellShaped machine cap) machine prepared.2.2 routes
    capacityBound prepared.1 size query
    (fun t c physical i => routeAddress_ne_piece w t c physical i piece index (boundary t c physical))
    machine.steps.toList heights
  rw [emitted]
  have memoryBound : 2 ^ memoryLog ≤ 2 ^ layout.memoryLog := by
    change 2 ^ memoryLog ≤ 2 ^ (imageOf w.data).1
    rw [imageOf_view_log machine cap]
  have isolated := preparePieces_piece prog machine layout counts memoryBound
    (tableCounts_height prog machine memoryLog 5) (pieces prog layout) piece (mem_pieces prog layout piece)
    (initial, 0, initialRoutes) (ByteArray.size_zeros _)
    (by rw [Nat.zero_add, ← liveWords_length w (view_wellShaped machine cap)]; exact capacityBound)
    query index.val index.isLt (by simp only [query, placement, Nat.zero_add, layout])
  simpa only [Nat.zero_add, placement, prepared, layout, counts, initial, query, w] using isolated

/-- The entire window of a named physical piece fits in any allocation covering the live stack. -/
theorem placement_region {prog : Program} (w : Witness prog) (shape : WellShapedData w.data)
    (capacityBound : (liveWords w).size ≤ capacity) (piece : Piece) :
    (placement w piece).offset + 2 ^ piece.height prog (witnessLayout w) ≤ capacity := by
  have bound := (blocks prog (witnessLayout w)).offset_add_pow_le_total
    (pieceIndex prog (witnessLayout w) piece)
  rw [block_size, ← placement_offset, ← liveWords_size w shape] at bound
  exact bound.trans capacityBound

/-- Logical row routes never enter a memory limb piece. -/
theorem routePiece_ne_memory (table : Fin 6) (column : Nat) (physical : column < physicalWidth table)
    (limb : Fin 3) : routePiece table column physical ≠ .memory limb := by
  unfold routePiece
  split_ifs <;> simp

/-- Logical row routes never enter the memory-finalization piece. -/
theorem routePiece_ne_memoryFinalize (table : Fin 6) (column : Nat) (physical : column < physicalWidth table) :
    routePiece table column physical ≠ .memoryFinalize := by
  unfold routePiece
  split_ifs <;> simp

/-- Logical row routes never enter the bytecode-finalization piece. -/
theorem routePiece_ne_bytecodeFinalize (table : Fin 6) (column : Nat) (physical : column < physicalWidth table) :
    routePiece table column physical ≠ .bytecodeFinalize := by
  unfold routePiece
  split_ifs <;> simp

/-- Every memory limb in the fully emitted packed buffer equals its reference physical piece word. -/
theorem fullBuffer_memory (prog : Program) (machine : Machine (2 ^ memoryLog))
    (cap : memoryLog ≤ maxLogMem)
    (capacityBound : (liveWords ((machine.view memoryLog).witness prog)).size ≤ capacity)
    (fits : (ByteArray.zeros (8 * capacity)).size < USize.size) (limb : Fin 3)
    (index : Fin (2 ^ Piece.height prog (witnessLayout ((machine.view memoryLog).witness prog)) (.memory limb))) :
    let w := (machine.view memoryLog).witness prog
    (wordAt (fullBuffer memoryLog capacity prog machine fits) ((placement w (.memory limb)).offset + index.val)).toField =
      (pieceWords w (.memory limb))[index.val]?.getD 0 := by
  dsimp only
  let w := (machine.view memoryLog).witness prog
  let origin := (placement w (.memory limb)).offset
  let initial : Bytes := ⟨ByteArray.zeros (8 * capacity), fits⟩
  have indexBound : index.val < 2 ^ memoryLog := by
    simpa only [Piece.height, witnessLayout, imageOf_view_log machine cap] using index.isLt
  let i : Fin (2 ^ memoryLog) := ⟨index.val, indexBound⟩
  have region : origin + 2 ^ memoryLog ≤ capacity := by
    have bound := (blocks prog (witnessLayout w)).offset_add_pow_le_total
      (pieceIndex prog (witnessLayout w) (.memory limb))
    rw [block_size, ← placement_offset, ← liveWords_size w (view_wellShaped machine cap)] at bound
    have length : Piece.height prog (witnessLayout w) (.memory limb) = memoryLog :=
      imageOf_view_log machine cap
    rw [length] at bound
    exact bound.trans capacityBound
  have unchanged := preparedEmission_unroutedPiece prog machine cap capacityBound fits (.memory limb)
    (fun t c physical => routePiece_ne_memory t c physical limb) index
  change wordAt (fullBuffer memoryLog capacity prog machine fits) (origin + index.val) =
    wordAt (writeColumn initial origin (2 ^ memoryLog) _) (origin + index.val) at unchanged
  rw [unchanged, wordAt_writeColumn initial (ByteArray.size_zeros _) _ _ region _
    ⟨origin + index.val, (placement_word_live w (view_wellShaped machine cap) (.memory limb) index).trans_le capacityBound⟩,
    ite_eq_left (by change origin ≤ origin + index.val ∧ origin + index.val < origin + 2 ^ memoryLog; omega), Nat.add_sub_cancel_left]
  rw [memory_piece_word prog machine memoryLog limb i]
  simp only [indexBound, ↓reduceDIte]
  rfl

/-- Every memory-finalization count in the emitted buffer equals the reference physical count. -/
theorem fullBuffer_memoryFinalize (prog : Program) (machine : Machine (2 ^ memoryLog))
    (cap : memoryLog ≤ maxLogMem) (hf : 24 * 2 ^ memoryLog < USize.size)
    (built : WordBook.build (2 ^ memoryLog) hf = .ok machine.book)
    (capacityBound : (liveWords ((machine.view memoryLog).witness prog)).size ≤ capacity)
    (fits : (ByteArray.zeros (8 * capacity)).size < USize.size)
    (index : Fin (2 ^ Piece.height prog (witnessLayout ((machine.view memoryLog).witness prog)) .memoryFinalize)) :
    let w := (machine.view memoryLog).witness prog
    (wordAt (fullBuffer memoryLog capacity prog machine fits) ((placement w .memoryFinalize).offset + index.val)).toField =
      (pieceWords w .memoryFinalize)[index.val]?.getD 0 := by
  dsimp only
  let w := (machine.view memoryLog).witness prog
  let origin := (placement w .memoryFinalize).offset
  let initial : Bytes := ⟨ByteArray.zeros (8 * capacity), fits⟩
  have indexBound : index.val < 2 ^ memoryLog := by
    simpa only [Piece.height, witnessLayout, imageOf_view_log machine cap] using index.isLt
  let i : Fin (2 ^ memoryLog) := ⟨index.val, indexBound⟩
  have region : origin + 2 ^ memoryLog ≤ capacity := by
    have bound := placement_region w (view_wellShaped machine cap) capacityBound .memoryFinalize
    change origin + 2 ^ (imageOf w.data).1 ≤ capacity at bound
    rw [show (imageOf w.data).1 = memoryLog from imageOf_view_log machine cap] at bound
    exact bound
  have unchanged := preparedEmission_unroutedPiece prog machine cap capacityBound fits .memoryFinalize
    routePiece_ne_memoryFinalize index
  change wordAt (fullBuffer memoryLog capacity prog machine fits) (origin + index.val) =
    wordAt (writeColumn initial origin (2 ^ memoryLog) _) (origin + index.val) at unchanged
  rw [unchanged, wordAt_writeColumn initial (ByteArray.size_zeros _) _ _ region _
    ⟨origin + index.val, (placement_word_live w (view_wellShaped machine cap) .memoryFinalize index).trans_le capacityBound⟩,
    ite_eq_left (by change origin ≤ origin + index.val ∧ origin + index.val < origin + 2 ^ memoryLog; omega), Nat.add_sub_cancel_left,
    memoryFinalize_piece_word prog machine hf cap built i]
  rw [getElem!_pos machine.memory.counts index.val indexBound]

/-- Every bytecode-finalization count in the emitted buffer equals the reference physical count. -/
theorem fullBuffer_bytecodeFinalize (prog : Program) (machine : Machine (2 ^ memoryLog))
    (cap : memoryLog ≤ maxLogMem) (hf : 24 * 2 ^ memoryLog < USize.size)
    (built : WordBook.build (2 ^ memoryLog) hf = .ok machine.book)
    (capacityBound : (liveWords ((machine.view memoryLog).witness prog)).size ≤ capacity)
    (fits : (ByteArray.zeros (8 * capacity)).size < USize.size)
    (index : Fin (2 ^ prog.logSize)) :
    let w := (machine.view memoryLog).witness prog
    (wordAt (fullBuffer memoryLog capacity prog machine fits) ((placement w .bytecodeFinalize).offset + index.val)).toField =
      (pieceWords w .bytecodeFinalize)[index.val]?.getD 0 := by
  dsimp only
  let w := (machine.view memoryLog).witness prog
  let origin := (placement w .bytecodeFinalize).offset
  let initial : Bytes := ⟨ByteArray.zeros (8 * capacity), fits⟩
  have region : origin + 2 ^ prog.logSize ≤ capacity :=
    placement_region w (view_wellShaped machine cap) capacityBound .bytecodeFinalize
  have unchanged := preparedEmission_unroutedPiece prog machine cap capacityBound fits .bytecodeFinalize
    routePiece_ne_bytecodeFinalize index
  change wordAt (fullBuffer memoryLog capacity prog machine fits) (origin + index.val) =
    wordAt (writeColumn initial origin (2 ^ prog.logSize) _) (origin + index.val) at unchanged
  rw [unchanged, wordAt_writeColumn initial (ByteArray.size_zeros _) _ _ region _
    ⟨origin + index.val, (placement_word_live w (view_wellShaped machine cap) .bytecodeFinalize index).trans_le capacityBound⟩,
    ite_eq_left (by change origin ≤ origin + index.val ∧ origin + index.val < origin + 2 ^ prog.logSize; have hi := index.isLt; omega), Nat.add_sub_cancel_left,
    bytecodeFinalize_piece_word prog machine memoryLog hf built index]

end LeanVmSecurity.Prover.Fast.Native
