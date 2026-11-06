/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.NativeTraceEmissionRefinement

/-! Exact prepared padding in the packed Keccak region. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast.Native
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol LeanVmSecurity.Instance BF64

/-- A word belongs to one column's padding interval exactly at that column and after its executed prefix. -/
theorem slot_interval (height count offset slot query row : Nat)
    (countBound : count ≤ height) (rowBound : row < height) :
    (offset + slot * height + count ≤ offset + query * height + row ∧
      offset + query * height + row < offset + slot * height + count + (height - count)) ↔
      slot = query ∧ count ≤ row := by
  constructor
  · intro inside
    have quotient : (query * height + row) / height = query :=
      Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)
    have selected : (query * height + row) / height = slot :=
      Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)
    have equal : slot = query := selected.symm.trans quotient
    exact ⟨equal, by rw [equal] at inside; omega⟩
  · rintro ⟨rfl, after⟩
    omega

/-- Every packed-slot padding fill fits in its whole sixty-four-column physical region. -/
theorem slot_padding_bound (height count offset slot capacity : Nat)
    (countBound : count ≤ height) (slotBound : slot < 64) (region : offset + 64 * height ≤ capacity) :
    offset + slot * height + count + (height - count) ≤ capacity := by
  have upper := Nat.mul_le_mul_right height (show slot + 1 ≤ 64 by omega)
  rw [Nat.add_mul, Nat.one_mul] at upper
  omega

/-- Preparing one Keccak slot changes precisely its selected nonzero padding coordinates. -/
theorem prepareSlot_wordAt (layout : Layout) (counts : Array Nat) (offset slot query row : Nat)
    (countBound : counts[5]! ≤ 2 ^ layout.height 5) (slotBound : slot < 64)
    (queryBound : query < 64) (rowBound : row < 2 ^ layout.height 5)
    (region : offset + 64 * 2 ^ layout.height 5 ≤ capacity)
    (state : Bytes × Array (Array USize)) (size : state.1.data.size = 8 * capacity) :
    wordAt (prepareSlot layout counts offset state slot).1 (offset + query * 2 ^ layout.height 5 + row) =
      if slot = query ∧ counts[5]! ≤ row ∧ 25 ≤ query ∧ query < 50 then
        ⟨(middleState (Array.replicate 25 0))[query - 25]!⟩
      else wordAt state.1 (offset + query * 2 ^ layout.height 5 + row) := by
  have queryInside : offset + query * 2 ^ layout.height 5 + row < capacity := by
    have upper := Nat.mul_le_mul_right (2 ^ layout.height 5) (show query + 1 ≤ 64 by omega)
    rw [Nat.add_mul, Nat.one_mul] at upper
    omega
  unfold prepareSlot
  split
  · next middle =>
    rw [wordAt_writeColumn state.1 size _ _
      (slot_padding_bound _ _ _ _ _ countBound slotBound region) _ ⟨_, queryInside⟩]
    simp only [slot_interval _ _ _ _ _ _ countBound rowBound]
    by_cases same : slot = query
    · subst slot
      simp only [true_and]
      apply if_congr (by omega) rfl rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · next ordinary =>
    rw [ite_eq_right (by rintro ⟨rfl, _, middle⟩; exact ordinary middle)]

/-- Preparing an arbitrary slot prefix installs exactly the selected column's nonzero padding. -/
theorem prepareSlotList_wordAt (layout : Layout) (counts : Array Nat) (offset query row : Nat)
    (countBound : counts[5]! ≤ 2 ^ layout.height 5) (queryBound : query < 64)
    (rowBound : row < 2 ^ layout.height 5) (region : offset + 64 * 2 ^ layout.height 5 ≤ capacity)
    (slots : List Nat) (slotBounds : ∀ slot ∈ slots, slot < 64)
    (state : Bytes × Array (Array USize)) (size : state.1.data.size = 8 * capacity) :
    wordAt (slots.foldl (prepareSlot layout counts offset) state).1
      (offset + query * 2 ^ layout.height 5 + row) =
      if query ∈ slots ∧ counts[5]! ≤ row ∧ 25 ≤ query ∧ query < 50 then
        ⟨(middleState (Array.replicate 25 0))[query - 25]!⟩
      else wordAt state.1 (offset + query * 2 ^ layout.height 5 + row) := by
  induction slots generalizing state with
  | nil => simp only [List.foldl_nil, List.not_mem_nil, false_and, ↓reduceIte]
  | cons slot slots ih =>
    rw [List.foldl_cons, ih (fun s hs => slotBounds s (List.mem_cons_of_mem slot hs)) _
      ((prepareSlot_size ..).trans size), prepareSlot_wordAt layout counts offset slot query row
        countBound (slotBounds slot (List.mem_cons_self ..)) queryBound rowBound region state size]
    by_cases later : query ∈ slots ∧ counts[5]! ≤ row ∧ 25 ≤ query ∧ query < 50
    · rw [ite_eq_left later, ite_eq_left ⟨List.mem_cons_of_mem slot later.1, later.2⟩]
    · rw [ite_eq_right later]
      by_cases here : slot = query ∧ counts[5]! ≤ row ∧ 25 ≤ query ∧ query < 50
      · rw [ite_eq_left here, ite_eq_left ⟨List.mem_cons.mpr (Or.inl here.1.symm), here.2⟩]
      · rw [ite_eq_right here, ite_eq_right (by
          rintro ⟨member, after⟩
          rcases List.mem_cons.mp member with equal | member
          · exact here ⟨equal.symm, after⟩
          · exact later ⟨member, after⟩)]

/-- All sixty-four native slot fills produce exactly the reference middle-state padding positions. -/
theorem prepareSlots_wordAt (layout : Layout) (counts : Array Nat) (offset query row : Nat)
    (countBound : counts[5]! ≤ 2 ^ layout.height 5) (queryBound : query < 64)
    (rowBound : row < 2 ^ layout.height 5) (region : offset + 64 * 2 ^ layout.height 5 ≤ capacity)
    (state : Bytes × Array (Array USize)) (size : state.1.data.size = 8 * capacity) :
    wordAt ((List.range 64).foldl (prepareSlot layout counts offset) state).1
      (offset + query * 2 ^ layout.height 5 + row) =
      if counts[5]! ≤ row ∧ 25 ≤ query ∧ query < 50 then
        ⟨(middleState (Array.replicate 25 0))[query - 25]!⟩
      else wordAt state.1 (offset + query * 2 ^ layout.height 5 + row) := by
  rw [prepareSlotList_wordAt layout counts offset query row countBound queryBound rowBound region
    (List.range 64) (fun _ h => List.mem_range.mp h) state size]
  simp only [List.mem_range, queryBound, true_and]

/-- Preparing a slot leaves every word outside the complete Keccak piece unchanged. -/
theorem prepareSlot_outside (layout : Layout) (counts : Array Nat) (offset slot : Nat)
    (countBound : counts[5]! ≤ 2 ^ layout.height 5) (slotBound : slot < 64)
    (region : offset + 64 * 2 ^ layout.height 5 ≤ capacity)
    (state : Bytes × Array (Array USize)) (size : state.1.data.size = 8 * capacity)
    (j : Fin capacity) (outside : j.val < offset ∨ offset + 64 * 2 ^ layout.height 5 ≤ j.val) :
    wordAt (prepareSlot layout counts offset state slot).1 j.val = wordAt state.1 j.val := by
  unfold prepareSlot
  split
  · rw [wordAt_writeColumn state.1 size _ _
      (slot_padding_bound _ _ _ _ _ countBound slotBound region) _ j]
    have upper := Nat.mul_le_mul_right (2 ^ layout.height 5) (show slot + 1 ≤ 64 by omega)
    rw [Nat.add_mul, Nat.one_mul] at upper
    rw [ite_eq_right (by omega)]
  · rfl

/-- An entire packed-slot schedule leaves every word outside its physical piece unchanged. -/
theorem prepareSlotList_outside (layout : Layout) (counts : Array Nat) (offset : Nat)
    (countBound : counts[5]! ≤ 2 ^ layout.height 5)
    (region : offset + 64 * 2 ^ layout.height 5 ≤ capacity)
    (slots : List Nat) (slotBounds : ∀ slot ∈ slots, slot < 64)
    (state : Bytes × Array (Array USize)) (size : state.1.data.size = 8 * capacity)
    (j : Fin capacity) (outside : j.val < offset ∨ offset + 64 * 2 ^ layout.height 5 ≤ j.val) :
    wordAt (slots.foldl (prepareSlot layout counts offset) state).1 j.val = wordAt state.1 j.val := by
  induction slots generalizing state with
  | nil => rfl
  | cons slot slots ih =>
    rw [List.foldl_cons, ih (fun s hs => slotBounds s (List.mem_cons_of_mem slot hs)) _
      ((prepareSlot_size ..).trans size),
      prepareSlot_outside layout counts offset slot countBound (slotBounds slot (List.mem_cons_self ..))
        region state size j outside]

section
attribute [local irreducible] List.foldl
set_option backward.isDefEq.respectTransparency true in
/-- Piece preparation changes no word in any disjoint physical piece or in PCS tail padding. -/
theorem preparePiece_outside (prog : Program) (machine : Machine n) (layout : Layout) (counts : Array Nat)
    (memoryBound : n ≤ 2 ^ layout.memoryLog) (countBound : counts[5]! ≤ 2 ^ layout.height 5)
    (state : Prepared) (piece : Piece) (size : state.1.data.size = 8 * capacity)
    (region : state.2.1 + 2 ^ piece.height prog layout ≤ capacity) (j : Fin capacity)
    (outside : j.val < state.2.1 ∨ state.2.1 + 2 ^ piece.height prog layout ≤ j.val) :
    wordAt (preparePiece prog machine layout counts state piece).1 j.val = wordAt state.1 j.val := by
  cases piece with
  | column table column => rfl
  | memory limb =>
    change wordAt (writeColumn state.1 state.2.1 n _) j.val = _
    rw [wordAt_writeColumn state.1 size _ _ (by change state.2.1 + 2 ^ layout.memoryLog ≤ capacity at region; omega)]
    rw [ite_eq_right (by change j.val < state.2.1 ∨ state.2.1 + 2 ^ layout.memoryLog ≤ j.val at outside; omega)]
  | memoryFinalize =>
    change wordAt (writeColumn state.1 state.2.1 n _) j.val = _
    rw [wordAt_writeColumn state.1 size _ _ (by change state.2.1 + 2 ^ layout.memoryLog ≤ capacity at region; omega)]
    rw [ite_eq_right (by change j.val < state.2.1 ∨ state.2.1 + 2 ^ layout.memoryLog ≤ j.val at outside; omega)]
  | bytecodeFinalize =>
    change wordAt (writeColumn state.1 state.2.1 (2 ^ prog.logSize) _) j.val = _
    change state.2.1 + 2 ^ prog.logSize ≤ capacity at region
    change j.val < state.2.1 ∨ state.2.1 + 2 ^ prog.logSize ≤ j.val at outside
    rw [wordAt_writeColumn state.1 size _ _ region, ite_eq_right (by omega)]
  | keccak =>
    have length : 2 ^ Piece.height prog layout .keccak = 64 * 2 ^ layout.height 5 := by
      simp only [Piece.height, pow_add]
      omega
    rw [length] at region outside
    unfold preparePiece
    change wordAt ((List.range 64).foldl (prepareSlot layout counts state.2.1) (state.1, state.2.2)).1 j.val = _
    exact prepareSlotList_outside layout counts state.2.1 countBound region (List.range 64)
      (fun _ h => List.mem_range.mp h) (state.1, state.2.2) size j outside
end

/-- Preparing a full consecutive schedule retains every word outside its complete live interval. -/
theorem preparePieces_outside (prog : Program) (machine : Machine n) (layout : Layout) (counts : Array Nat)
    (memoryBound : n ≤ 2 ^ layout.memoryLog) (countBound : counts[5]! ≤ 2 ^ layout.height 5)
    (ordered : List Piece) (state : Prepared) (size : state.1.data.size = 8 * capacity)
    (region : state.2.1 + (ordered.map (fun p => 2 ^ p.height prog layout)).sum ≤ capacity)
    (j : Fin capacity)
    (outside : j.val < state.2.1 ∨ state.2.1 + (ordered.map (fun p => 2 ^ p.height prog layout)).sum ≤ j.val) :
    wordAt (ordered.foldl (preparePiece prog machine layout counts) state).1 j.val = wordAt state.1 j.val := by
  induction ordered generalizing state with
  | nil => rfl
  | cons piece ordered ih =>
    have positive := Nat.two_pow_pos (piece.height prog layout)
    simp only [List.map_cons, List.sum_cons] at region outside
    rw [List.foldl_cons, ih _ ((preparePiece_size ..).trans size)
      (by rw [preparePiece_offset]; omega) (by rw [preparePiece_offset]; omega)]
    exact preparePiece_outside prog machine layout counts memoryBound countBound state piece size
      (by omega) j (by omega)

/-- A slot fill's result at one word depends only on the incoming value at that word. -/
theorem prepareSlot_wordAt_congr (layout : Layout) (counts : Array Nat) (offset slot : Nat)
    (countBound : counts[5]! ≤ 2 ^ layout.height 5) (slotBound : slot < 64)
    (region : offset + 64 * 2 ^ layout.height 5 ≤ capacity)
    (a b : Bytes × Array (Array USize)) (sizeA : a.1.data.size = 8 * capacity)
    (sizeB : b.1.data.size = 8 * capacity) (j : Fin capacity)
    (same : wordAt a.1 j.val = wordAt b.1 j.val) :
    wordAt (prepareSlot layout counts offset a slot).1 j.val =
      wordAt (prepareSlot layout counts offset b slot).1 j.val := by
  unfold prepareSlot
  split
  · rw [wordAt_writeColumn a.1 sizeA _ _ (slot_padding_bound _ _ _ _ _ countBound slotBound region) _ j,
      wordAt_writeColumn b.1 sizeB _ _ (slot_padding_bound _ _ _ _ _ countBound slotBound region) _ j, same]
  · exact same

/-- An entire slot schedule's result at one word depends only on that word's incoming value. -/
theorem prepareSlotList_wordAt_congr (layout : Layout) (counts : Array Nat) (offset : Nat)
    (countBound : counts[5]! ≤ 2 ^ layout.height 5)
    (region : offset + 64 * 2 ^ layout.height 5 ≤ capacity)
    (slots : List Nat) (slotBounds : ∀ slot ∈ slots, slot < 64)
    (a b : Bytes × Array (Array USize)) (sizeA : a.1.data.size = 8 * capacity)
    (sizeB : b.1.data.size = 8 * capacity) (j : Fin capacity)
    (same : wordAt a.1 j.val = wordAt b.1 j.val) :
    wordAt (slots.foldl (prepareSlot layout counts offset) a).1 j.val =
      wordAt (slots.foldl (prepareSlot layout counts offset) b).1 j.val := by
  induction slots generalizing a b with
  | nil => exact same
  | cons slot slots ih =>
    rw [List.foldl_cons, List.foldl_cons]
    exact ih (fun s hs => slotBounds s (List.mem_cons_of_mem slot hs)) _ _
      ((prepareSlot_size ..).trans sizeA) ((prepareSlot_size ..).trans sizeB)
      (prepareSlot_wordAt_congr layout counts offset slot countBound (slotBounds slot (List.mem_cons_self ..))
        region a b sizeA sizeB j same)

section
attribute [local irreducible] List.foldl
set_option backward.isDefEq.respectTransparency true in
/-- Preparing a piece's value at one coordinate depends only on that coordinate's incoming value. -/
theorem preparePiece_wordAt_congr (prog : Program) (machine : Machine n) (layout : Layout) (counts : Array Nat)
    (memoryBound : n ≤ 2 ^ layout.memoryLog) (countBound : counts[5]! ≤ 2 ^ layout.height 5)
    (a b : Prepared) (offset : a.2.1 = b.2.1) (piece : Piece)
    (sizeA : a.1.data.size = 8 * capacity) (sizeB : b.1.data.size = 8 * capacity)
    (region : a.2.1 + 2 ^ piece.height prog layout ≤ capacity) (j : Fin capacity)
    (same : wordAt a.1 j.val = wordAt b.1 j.val) :
    wordAt (preparePiece prog machine layout counts a piece).1 j.val =
      wordAt (preparePiece prog machine layout counts b piece).1 j.val := by
  cases piece with
  | column table column => exact same
  | memory limb | memoryFinalize =>
    have boundA : a.2.1 + n ≤ capacity := by change a.2.1 + 2 ^ layout.memoryLog ≤ capacity at region; omega
    have boundB : b.2.1 + n ≤ capacity := by omega
    unfold preparePiece
    rw [wordAt_writeColumn a.1 sizeA _ _ boundA _ j, wordAt_writeColumn b.1 sizeB _ _ boundB _ j, offset, same]
  | bytecodeFinalize =>
    change a.2.1 + 2 ^ prog.logSize ≤ capacity at region
    change wordAt (writeColumn a.1 a.2.1 (2 ^ prog.logSize) _) j.val =
      wordAt (writeColumn b.1 b.2.1 (2 ^ prog.logSize) _) j.val
    rw [wordAt_writeColumn a.1 sizeA _ _ region _ j,
      wordAt_writeColumn b.1 sizeB _ _ (by omega) _ j, offset, same]
  | keccak =>
    have length : 2 ^ Piece.height prog layout .keccak = 64 * 2 ^ layout.height 5 := by
      simp only [Piece.height, pow_add]
      omega
    rw [length] at region
    unfold preparePiece
    change wordAt ((List.range 64).foldl (prepareSlot layout counts a.2.1) (a.1, a.2.2)).1 j.val =
      wordAt ((List.range 64).foldl (prepareSlot layout counts b.2.1) (b.1, b.2.2)).1 j.val
    rw [← offset]
    exact prepareSlotList_wordAt_congr layout counts a.2.1 countBound region (List.range 64)
      (fun _ h => List.mem_range.mp h) (a.1, a.2.2) (b.1, b.2.2) sizeA sizeB j same
end

/-- A piece's first chronological window fits within the complete consecutive physical schedule. -/
theorem piecePrefix_bound (prog : Program) (layout : Layout) (ordered : List Piece) (piece : Piece)
    (present : piece ∈ ordered) :
    ((ordered.take (ordered.idxOf piece)).map (fun p => 2 ^ p.height prog layout)).sum +
      2 ^ piece.height prog layout ≤ (ordered.map (fun p => 2 ^ p.height prog layout)).sum := by
  induction ordered with
  | nil => cases present
  | cons head ordered ih =>
    by_cases same : head = piece
    · subst head
      simp only [List.idxOf_cons_self, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add,
        List.map_cons, List.sum_cons]
      omega
    · have rest : piece ∈ ordered := by
        rcases List.mem_cons.mp present with equal | member
        · exact (same equal.symm).elim
        · exact member
      rw [List.idxOf_cons_ne ordered same]
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      have bound := ih rest
      omega

/-- Full preparation recovers each piece's standalone preparation at its exact prefix-sum placement. -/
theorem preparePieces_piece (prog : Program) (machine : Machine n) (layout : Layout) (counts : Array Nat)
    (memoryBound : n ≤ 2 ^ layout.memoryLog) (countBound : counts[5]! ≤ 2 ^ layout.height 5)
    (ordered : List Piece) (piece : Piece) (present : piece ∈ ordered)
    (state : Prepared) (size : state.1.data.size = 8 * capacity)
    (region : state.2.1 + (ordered.map (fun p => 2 ^ p.height prog layout)).sum ≤ capacity)
    (j : Fin capacity) (localIndex : Nat) (localBound : localIndex < 2 ^ piece.height prog layout)
    (coordinate : j.val = state.2.1 +
      ((ordered.take (ordered.idxOf piece)).map (fun p => 2 ^ p.height prog layout)).sum + localIndex) :
    wordAt (ordered.foldl (preparePiece prog machine layout counts) state).1 j.val =
      wordAt (preparePiece prog machine layout counts
        (state.1, state.2.1 + ((ordered.take (ordered.idxOf piece)).map
          (fun p => 2 ^ p.height prog layout)).sum, state.2.2) piece).1 j.val := by
  induction ordered generalizing state with
  | nil => cases present
  | cons head ordered ih =>
    simp only [List.map_cons, List.sum_cons] at region
    rw [List.foldl_cons]
    by_cases same : head = piece
    · subst head
      simp only [List.idxOf_cons_self, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero] at coordinate ⊢
      rw [preparePieces_outside prog machine layout counts memoryBound countBound ordered _
        ((preparePiece_size ..).trans size) (by rw [preparePiece_offset]; omega) j
        (Or.inl (by rw [preparePiece_offset]; omega))]
    · have rest : piece ∈ ordered := by
        rcases List.mem_cons.mp present with equal | member
        · exact (same equal.symm).elim
        · exact member
      rw [List.idxOf_cons_ne ordered same] at coordinate ⊢
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons] at coordinate ⊢
      have bound := piecePrefix_bound prog layout ordered piece rest
      have recursive := ih rest (preparePiece prog machine layout counts state head)
        ((preparePiece_size ..).trans size) (by rw [preparePiece_offset]; omega)
        (by rw [preparePiece_offset]; omega)
      rw [recursive]
      apply preparePiece_wordAt_congr prog machine layout counts memoryBound countBound
      · dsimp only
        rw [preparePiece_offset]
        omega
      · exact (preparePiece_size ..).trans size
      · exact size
      · dsimp only
        rw [preparePiece_offset]
        omega
      · exact preparePiece_outside prog machine layout counts memoryBound countBound state head size
          (by omega) j (Or.inr (by omega))

end LeanVmSecurity.Prover.Fast.Native
