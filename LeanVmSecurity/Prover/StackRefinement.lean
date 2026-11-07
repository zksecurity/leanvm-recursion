/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Stack

set_option backward.isDefEq.respectTransparency false

/-! Equality of the executable stack placements and the extractor's aligned physical blocks. -/

@[expose] public section
namespace LeanVmSecurity.Prover
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol LeanVmSecurity.Instance

/-- A block prefix is the sum of the same heights in the executable stable piece order. -/
theorem offsetNat_eq_prefix (prog : Program) (layout : Layout) (k : Nat)
    (hk : k ≤ (pieces prog layout).length) :
    (blocks prog layout).offsetNat k =
      (((pieces prog layout).take k).map fun p => 2 ^ p.height prog layout).sum := by
  induction k with
  | zero => simp only [Algebra.Blocks.offsetNat, Finset.range_zero, Finset.sum_empty,
      List.take_zero, List.map_nil, List.sum_nil]
  | succ k ih =>
    have hlt : k < (pieces prog layout).length := by omega
    rw [Algebra.Blocks.offsetNat_succ _ k hlt, ih (by omega), List.take_succ_eq_append_getElem hlt]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero]
    rfl

/-- Stable executable placement offsets are precisely the extractor's named block offsets. -/
theorem placement_offset {prog : Program} (w : Witness prog) (piece : Piece) :
    (placement w piece).offset =
      (blocks prog (witnessLayout w)).offset (pieceIndex prog (witnessLayout w) piece) := by
  let layout := witnessLayout w
  have hit : (pieces prog layout).get (pieceIndex prog layout piece) = piece :=
    (pieceEquiv prog layout).apply_symm_apply piece
  have index : (pieces prog layout).idxOf piece = (pieceIndex prog layout piece).val := by
    calc
      _ = (pieces prog layout).idxOf ((pieces prog layout).get (pieceIndex prog layout piece)) :=
        congrArg (fun p => (pieces prog layout).idxOf p) hit.symm
      _ = _ := List.get_idxOf (pieces_nodup prog layout) _
  change (((pieces prog layout).take ((pieces prog layout).idxOf piece)).map
    fun p => 2 ^ p.height prog layout).sum = _
  rw [index]
  exact (offsetNat_eq_prefix prog layout _ (Nat.le_of_lt (pieceIndex prog layout piece).isLt)).symm

/-- Flattening physical arrays preserves a block's local words at the sum of preceding lengths. -/
theorem flatten_get {α : Type} (arrays : List (Array α)) (k : Nat) (hk : k < arrays.length)
    (i : Nat) (hi : i < arrays[k].size) :
    (arrays.map Array.toList).flatten[((arrays.take k).map Array.size).sum + i]? = arrays[k][i]? := by
  induction arrays generalizing k with
  | nil => simp only [List.length_nil] at hk; omega
  | cons a arrays ih =>
    cases k with
    | zero =>
      simpa only [List.map_cons, List.flatten_cons, List.take_zero, List.map_nil,
        List.sum_nil, Nat.zero_add, List.getElem_cons_zero, Array.getElem?_toList] using
        (List.getElem?_append_left (l₁ := a.toList) (l₂ := (arrays.map Array.toList).flatten)
          (by simpa only [Array.length_toList, List.getElem_cons_zero] using hi))
    | succ k =>
      have hk' : k < arrays.length := by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hk
      have sub := ih k hk' (by simpa only [List.getElem_cons_succ] using hi)
      simp only [List.map_cons, List.flatten_cons, List.take_succ_cons, List.sum_cons,
        List.getElem_cons_succ]
      rw [List.getElem?_append_right (by simp only [Array.length_toList]; omega)]
      simpa only [Array.length_toList, Nat.add_assoc, Nat.add_sub_cancel_left] using sub

/-- The native flatten contains the same number of words as the extractor's physical layout. -/
theorem liveWords_size {prog : Program} (w : Witness prog) (shape : WellShapedData w.data) :
    (liveWords w).size = (blocks prog (witnessLayout w)).total := by
  calc
    _ = ((pieces prog (witnessLayout w)).map fun p => 2 ^ p.height prog (witnessLayout w)).sum := by
      simp only [liveWords, Array.size_flatten, List.map_toArray, List.sum_toArray,
        List.map_map, Function.comp_def, pieceWords_size w shape]
    _ = _ := by
      rw [blocks_total]
      exact List.Perm.sum_eq (List.Perm.map _ (List.mergeSort_perm _ _))

/-- Local words of every executable piece are placed at the extractor's identical offset. -/
theorem liveWords_piece {prog : Program} (w : Witness prog) (shape : WellShapedData w.data)
    (piece : Piece) (i : Fin (2 ^ piece.height prog (witnessLayout w))) :
    (liveWords w)[(placement w piece).offset + i.val]? = (pieceWords w piece)[i.val]? := by
  let layout := witnessLayout w
  let k := pieceIndex prog layout piece
  have hit : (pieces prog layout).get k = piece := (pieceEquiv prog layout).apply_symm_apply piece
  have hk : k.val < ((pieces prog layout).map (pieceWords w)).length := by
    rw [List.length_map]
    exact k.isLt
  have hx : ((pieces prog layout).map (pieceWords w))[k.val] = pieceWords w piece := by
    simp only [List.getElem_map]
    exact congrArg (pieceWords w) hit
  have sub := flatten_get ((pieces prog layout).map (pieceWords w)) k.val
    hk i.val (by rw [hx, pieceWords_size w shape]; exact i.isLt)
  rw [hx] at sub
  have sizes : ((((pieces prog layout).map (pieceWords w)).take k.val).map Array.size).sum =
      (blocks prog layout).offset k := by
    rw [← List.map_take, List.map_map]
    simp only [Function.comp_def, pieceWords_size w shape]
    exact (offsetNat_eq_prefix prog layout k.val (Nat.le_of_lt k.isLt)).symm
  rw [sizes] at sub
  rw [placement_offset]
  rw [← Array.getElem?_toList]
  simpa only [liveWords, Array.toList_flatten, List.toList_toArray,
    List.map_map, Function.comp_def] using sub

/-- Reading the committed buffer inside a live physical piece recovers that piece's exact word. -/
theorem packedStack_piece {prog : Program} (w : Witness prog) (shape : WellShapedData w.data)
    (piece : Piece) (i : Fin (2 ^ piece.height prog (witnessLayout w))) :
    (packedStack w)[(placement w piece).offset + i.val]? = (pieceWords w piece)[i.val]? := by
  have bound := (blocks prog (witnessLayout w)).offset_add_pow_le_total
    (pieceIndex prog (witnessLayout w) piece)
  rw [block_size, ← placement_offset w piece, ← liveWords_size w shape] at bound
  rw [packedStack, Array.getElem?_append_left (by omega)]
  exact liveWords_piece w shape piece i

/-- Words beyond all physical pieces are zero, including omitted PCS lanes. -/
theorem packedStack_tail {prog : Program} (w : Witness prog) (i : Nat)
    (hi : (liveWords w).size ≤ i) : (packedStack w)[i]?.getD 0 = 0 := by
  rw [packedStack, Array.getElem?_append_right hi]
  simp only [Array.getElem?_replicate]
  split <;> rfl

/-- Zero-extending the native committed buffer yields exactly the extractor's aligned K stack. -/
theorem packedStack_eq_specification {prog : Program} (w : Witness prog)
    (shape : WellShapedData w.data) :
    Vector.ofFn (fun i : Fin (2 ^ stackVars prog (witnessLayout w)) =>
      (packedStack w)[i.val]?.getD 0) = specificationStack w := by
  let layout := witnessLayout w
  let tables : (blocks prog layout).Tables K := fun b => pieceTable w ((pieceEquiv prog layout) b)
  apply Vector.ext
  intro x hx
  simp only [Vector.getElem_ofFn]
  change (packedStack w)[x]?.getD 0 = ((blocks prog layout).stackAt tables _ 0)[x]
  by_cases tail : (blocks prog layout).total ≤ x
  · rw [Algebra.Blocks.stackAt_getElem_of_total_le _ _ _ hx tail]
    exact packedStack_tail w x (by rw [liveWords_size w shape]; exact tail)
  · obtain ⟨b, hb⟩ := (blocks prog layout).exists_inWindow (Nat.lt_of_not_ge tail)
    rw [Algebra.Blocks.stackAt_getElem_of_inWindow _ _ 0 hx hb]
    let piece := (pieceEquiv prog layout) b
    have inverse : pieceIndex prog layout piece = b := (pieceEquiv prog layout).symm_apply_apply b
    have size : (blocks prog layout).size b = piece.height prog layout := rfl
    let i : Fin (2 ^ piece.height prog layout) := ⟨x - (blocks prog layout).offset b, by
      have upper := hb.2
      rw [size] at upper
      omega⟩
    have placed := packedStack_piece w shape piece i
    rw [placement_offset, inverse] at placed
    have index : (blocks prog layout).offset b + i.val = x := Nat.add_sub_of_le hb.1
    rw [index] at placed
    change (packedStack w)[x]?.getD 0 = (pieceTable w piece : Vector K _)[i.val]
    simp only [pieceTable, Vector.getElem_ofFn]
    exact congrArg (fun value : Option K => value.getD 0) placed

/-- The actual K buffer viewed at Boolean PCS indices; absent whole lanes read as zero. -/
noncomputable def physicalTable {prog : Program} (w : Witness prog) :
    Whir.Table K (stackVars prog (witnessLayout w)) := fun u =>
  (packedStack w)[((Pcs.cubeEquiv _).symm u).val]?.getD 0

/-- The Boolean PCS view retains the native buffer's exact little-endian numeric coordinates. -/
theorem numericTable_physicalTable {prog : Program} (w : Witness prog)
    (shape : WellShapedData w.data) :
    numericTable (physicalTable w) = specificationStack w := by
  rw [← packedStack_eq_specification w shape]
  apply Vector.ext
  intro i hi
  simp only [numericTable, physicalTable, Vector.getElem_ofFn]
  change (packedStack w)[((Pcs.cubeEquiv _).symm ((Pcs.cubeEquiv _) ⟨i, hi⟩)).val]?.getD 0 = _
  rw [Equiv.symm_apply_apply]

/-- A specification piece retains the exact native word at every local index. -/
theorem pieceTable_word {prog : Program} (w : Witness prog) (piece : Piece)
    (i : Nat) (hi : i < 2 ^ piece.height prog (witnessLayout w)) :
    (pieceTable w piece)[i] = (pieceWords w piece)[i]?.getD 0 := by
  change (Vector.ofFn fun j : Fin (2 ^ piece.height prog (witnessLayout w)) =>
    (pieceWords w piece)[j.val]?.getD 0)[i] = _
  exact Vector.getElem_ofFn hi

/-- The extractor reads every generated physical piece back without changing a word. -/
theorem readPiece_physicalTable {prog : Program} (w : Witness prog)
    (shape : WellShapedData w.data) (piece : Piece) :
    readPiece prog (witnessLayout w) (physicalTable w) piece = pieceTable w piece := by
  rw [readPiece, numericTable_physicalTable w shape]
  unfold specificationStack LeanVmSecurity.Instance.stack
  rw [Algebra.Blocks.unstack_stackAt]
  have hit : (pieceEquiv prog (witnessLayout w))
      (pieceIndex prog (witnessLayout w) piece) = piece :=
    (pieceEquiv prog (witnessLayout w)).apply_symm_apply piece
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_cast]
  exact (pieceTable_word w _ i (by rw [hit]; exact hi)).trans
    ((congrArg (fun p => (pieceWords w p)[i]?.getD 0) hit).trans
      (pieceTable_word w piece i hi).symm)

end LeanVmSecurity.Prover
