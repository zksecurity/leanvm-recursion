/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.NativeBoundaryRefinement

/-! Full physical-piece and tail agreement of the direct packed builder. -/

set_option backward.isDefEq.respectTransparency true

@[expose] public section
namespace LeanVmSecurity.Prover.Fast.Native
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol LeanVmSecurity.Instance BF64
attribute [local irreducible] List.foldl

/-- A reference committed column is the corresponding semantic coordinate of its padded table. -/
theorem pieceWords_column {prog : Program} (w : Witness prog) (table : Fin 6)
    (column : Fin (committedWidth table)) (index : Nat) :
    (pieceWords w (.column table column))[index]?.getD 0 =
      ((paddedRows w table)[index]?.getD #[])[if table.val = 5 then column.val + 14 else column.val]?.getD 0 := by
  simp only [pieceWords, Array.getElem?_map]
  cases (paddedRows w table)[index]? <;> rfl

/-- A reference Keccak physical word is the corresponding slot and row of its padded table. -/
theorem pieceWords_keccak {prog : Program} (w : Witness prog)
    (index : Fin (2 ^ ((witnessLayout w).height 5 + 6))) :
    (pieceWords w .keccak)[index.val]?.getD 0 =
      ((paddedRows w 5)[index.val % 2 ^ (witnessLayout w).height 5]?.getD #[])[slotColumn (index.val / 2 ^ (witnessLayout w).height 5)]?.getD 0 := by
  simp only [pieceWords, Array.getElem?_ofFn]
  have inside : index.val < 2 ^ ((witnessLayout w).height 5 + 6) := index.isLt
  rw [dite_eq_left inside]
  rfl

/-- Each independently committed physical column in the emitted buffer equals its full reference piece. -/
theorem fullBuffer_column (prog : Program) (machine : Machine (2 ^ memoryLog))
    (cap : memoryLog ≤ maxLogMem) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1)
    (built : WordBook.build (2 ^ memoryLog) hf = .ok machine.book)
    (addressed : machine.Addressed machine.book)
    (capacityBound : (liveWords ((machine.view memoryLog).witness prog)).size ≤ capacity)
    (fits : (ByteArray.zeros (8 * capacity)).size < USize.size)
    (table : Fin 6) (column : Fin (committedWidth table))
    (index : Fin (2 ^ (witnessLayout ((machine.view memoryLog).witness prog)).height table)) :
    let w := (machine.view memoryLog).witness prog
    (wordAt (fullBuffer memoryLog capacity prog machine fits)
      ((placement w (.column table column)).offset + index.val)).toField =
      (pieceWords w (.column table column))[index.val]?.getD 0 := by
  dsimp only
  have emitted := preparedEmission_table prog machine cap hf bound built addressed capacityBound fits
    table (if table.val = 5 then column.val + 14 else column.val) (committedColumn_physical table column) index
  dsimp only at emitted
  rw [routeAddress_committedColumn] at emitted
  rw [pieceWords_column]
  exact emitted

set_option maxHeartbeats 2000000 in
/-- Every packed Keccak word in the emitted buffer has the reference slot and chronological row. -/
theorem fullBuffer_keccak (prog : Program) (machine : Machine (2 ^ memoryLog))
    (cap : memoryLog ≤ maxLogMem) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1)
    (built : WordBook.build (2 ^ memoryLog) hf = .ok machine.book)
    (addressed : machine.Addressed machine.book)
    (capacityBound : (liveWords ((machine.view memoryLog).witness prog)).size ≤ capacity)
    (fits : (ByteArray.zeros (8 * capacity)).size < USize.size)
    (index : Fin (2 ^ ((witnessLayout ((machine.view memoryLog).witness prog)).height 5 + 6))) :
    let w := (machine.view memoryLog).witness prog
    (wordAt (fullBuffer memoryLog capacity prog machine fits)
      ((placement w .keccak).offset + index.val)).toField = (pieceWords w .keccak)[index.val]?.getD 0 := by
  dsimp only
  let w := (machine.view memoryLog).witness prog
  let height := 2 ^ (witnessLayout w).height 5
  have positive : 0 < height := Nat.two_pow_pos _
  have slotBound : index.val / height < 64 := by
    rw [Nat.div_lt_iff_lt_mul positive]
    have inside := index.isLt
    change index.val < 2 ^ ((witnessLayout w).height 5 + 6) at inside
    simp only [pow_add] at inside
    omega
  let row : Fin height := ⟨index.val % height, Nat.mod_lt _ positive⟩
  have emitted := preparedEmission_table (memoryLog := memoryLog) (capacity := capacity) prog machine cap hf bound built addressed capacityBound fits
    5 (slotColumn (index.val / height)) (slotColumn_physical _ slotBound) row
  dsimp only at emitted
  rw [routeAddress_slotColumn w _ slotBound] at emitted
  have coordinate : index.val / height * height + row.val = index.val := by
    simpa only [row, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div index.val height
  change (wordAt (fullBuffer memoryLog capacity prog machine fits)
    ((placement w .keccak).offset + (index.val / height * height + row.val))).toField = _ at emitted
  rw [coordinate] at emitted
  have reference : (pieceWords w .keccak)[index.val]?.getD 0 =
      ((paddedRows w 5)[row.val]?.getD #[])[slotColumn (index.val / height)]?.getD 0 := by
    exact pieceWords_keccak w index
  exact emitted.trans reference.symm

/-- Every named physical piece in the fully emitted buffer equals its reference piece at every local coordinate. -/
theorem fullBuffer_piece (prog : Program) (machine : Machine (2 ^ memoryLog))
    (cap : memoryLog ≤ maxLogMem) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1)
    (built : WordBook.build (2 ^ memoryLog) hf = .ok machine.book)
    (addressed : machine.Addressed machine.book)
    (capacityBound : (liveWords ((machine.view memoryLog).witness prog)).size ≤ capacity)
    (fits : (ByteArray.zeros (8 * capacity)).size < USize.size) (piece : Piece)
    (index : Fin (2 ^ piece.height prog (witnessLayout ((machine.view memoryLog).witness prog)))) :
    let w := (machine.view memoryLog).witness prog
    (wordAt (fullBuffer memoryLog capacity prog machine fits)
      ((placement w piece).offset + index.val)).toField = (pieceWords w piece)[index.val]?.getD 0 := by
  cases piece with
  | column table column => exact fullBuffer_column prog machine cap hf bound built addressed capacityBound fits table column index
  | memory limb => exact fullBuffer_memory prog machine cap capacityBound fits limb index
  | memoryFinalize => exact fullBuffer_memoryFinalize prog machine cap hf built capacityBound fits index
  | bytecodeFinalize => exact fullBuffer_bytecodeFinalize prog machine cap hf built capacityBound fits index
  | keccak => exact fullBuffer_keccak prog machine cap hf bound built addressed capacityBound fits index

/-- The complete native builder leaves every PCS tail word at its initial canonical zero. -/
theorem fullBuffer_tail (prog : Program) (machine : Machine (2 ^ memoryLog))
    (cap : memoryLog ≤ maxLogMem)
    (capacityBound : (liveWords ((machine.view memoryLog).witness prog)).size ≤ capacity)
    (fits : (ByteArray.zeros (8 * capacity)).size < USize.size)
    (query : Fin capacity) (tail : (liveWords ((machine.view memoryLog).witness prog)).size ≤ query.val) :
    wordAt (fullBuffer memoryLog capacity prog machine fits) query.val = ⟨0⟩ := by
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
  have emitted := emitSteps_unrouted w (view_wellShaped machine cap) machine prepared.2.2 routes
    capacityBound prepared.1 size query
    (by
      intro t c physical i
      have inside : routeAddress w t c physical i.val < (liveWords w).size :=
        routeAddress_live w (view_wellShaped machine cap) t c physical i
      change (liveWords w).size ≤ query.val at tail
      omega)
    machine.steps.toList heights
  change wordAt (fullBuffer memoryLog capacity prog machine fits) query.val = wordAt prepared.1 query.val at emitted
  rw [emitted]
  have memoryBound : 2 ^ memoryLog ≤ 2 ^ layout.memoryLog := by
    change 2 ^ memoryLog ≤ 2 ^ (imageOf w.data).1
    rw [imageOf_view_log machine cap]
  rw [preparePieces_outside prog machine layout counts memoryBound
    (tableCounts_height prog machine memoryLog 5) (pieces prog layout) (initial, 0, initialRoutes)
    (ByteArray.size_zeros _)
    (by rw [Nat.zero_add, ← liveWords_length w (view_wellShaped machine cap)]; exact capacityBound)
    query (Or.inr (by rw [Nat.zero_add, ← liveWords_length w (view_wellShaped machine cap)]; exact tail)), wordAt_zeros]

/-- Rounding live PCS lanes up to a lane boundary always covers the complete live stack. -/
theorem committedLength_ge_live {prog : Program} (w : Witness prog) : (liveWords w).size ≤ committedLength w := by
  let block := 2 ^ (stackVars prog (witnessLayout w) - 6)
  have positive : 0 < block := Nat.two_pow_pos _
  have remainder := Nat.mod_lt ((liveWords w).size + block - 1) positive
  have equation := Nat.mod_add_div ((liveWords w).size + block - 1) block
  rw [Nat.mul_comm block] at equation
  change (liveWords w).size ≤ ((liveWords w).size + block - 1) / block * block
  omega

/-- The reference committed stack has exactly its rounded committed length. -/
theorem packedStack_size {prog : Program} (w : Witness prog) : (packedStack w).size = committedLength w := by
  simp only [packedStack, Array.size_append, Array.size_replicate]
  have covers := committedLength_ge_live w
  omega

/-- Interpreting every word of the direct native buffer yields the complete reference committed stack. -/
theorem fullBuffer_eq_packedStack (prog : Program) (machine : Machine (2 ^ memoryLog))
    (cap : memoryLog ≤ maxLogMem) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1)
    (built : WordBook.build (2 ^ memoryLog) hf = .ok machine.book)
    (addressed : machine.Addressed machine.book)
    (fits : (ByteArray.zeros (8 * committedLength ((machine.view memoryLog).witness prog))).size < USize.size) :
    let w := (machine.view memoryLog).witness prog
    Array.ofFn (fun i : Fin (committedLength w) =>
      (wordAt (fullBuffer memoryLog (committedLength w) prog machine fits) i.val).toField) = packedStack w := by
  dsimp only
  let w := (machine.view memoryLog).witness prog
  have shape : WellShapedData w.data := view_wellShaped machine cap
  apply Array.ext
  · rw [Array.size_ofFn, packedStack_size]
  · intro i hi hi'
    rw [Array.getElem_ofFn, ← Option.some.injEq, ← Array.getElem?_eq_getElem hi']
    by_cases tail : (liveWords w).size ≤ i
    · rw [fullBuffer_tail prog machine cap (committedLength_ge_live w) fits ⟨i, by simpa only [Array.size_ofFn] using hi⟩ tail]
      have reference := packedStack_tail w i tail
      rw [Array.getElem?_eq_getElem hi'] at reference
      simp only [Option.getD_some] at reference
      rw [Array.getElem?_eq_getElem hi', reference]
      rfl
    · have live : i < (blocks prog (witnessLayout w)).total := by
        rw [← liveWords_size w shape]
        omega
      obtain ⟨b, window⟩ := (blocks prog (witnessLayout w)).exists_inWindow live
      let piece := (pieceEquiv prog (witnessLayout w)) b
      have inverse : pieceIndex prog (witnessLayout w) piece = b := Equiv.symm_apply_apply _ _
      change (blocks prog (witnessLayout w)).offset b ≤ i ∧
        i < (blocks prog (witnessLayout w)).offset b + 2 ^ (blocks prog (witnessLayout w)).size b at window
      let index : Fin (2 ^ piece.height prog (witnessLayout w)) :=
        ⟨i - (placement w piece).offset, by
          have height : (blocks prog (witnessLayout w)).size b = piece.height prog (witnessLayout w) := rfl
          rw [height, ← inverse, ← placement_offset] at window
          omega⟩
      have location : (placement w piece).offset + index.val = i := by
        have lower := window.1
        rw [← inverse, ← placement_offset] at lower
        exact Nat.add_sub_of_le lower
      have native := fullBuffer_piece prog machine cap hf bound built addressed (committedLength_ge_live w) fits piece index
      have reference := packedStack_piece w shape piece index
      dsimp only at native
      change (wordAt (fullBuffer memoryLog (committedLength w) prog machine fits)
        ((placement w piece).offset + index.val)).toField = (pieceWords w piece)[index.val]?.getD 0 at native
      rw [location] at native reference
      rw [reference]
      have inside : index.val < (pieceWords w piece).size := by
        rw [pieceWords_size w shape]
        exact index.isLt
      rw [Array.getElem?_eq_getElem inside] at native ⊢
      simp only [Option.getD_some] at native
      exact congrArg some native

end LeanVmSecurity.Prover.Fast.Native
