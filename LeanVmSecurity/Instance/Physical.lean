/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Protocol.Model
public import LeanVmSecurity.Pcs.Basis
public import LeanVmSecurity.Protocol.Algebra.AmbientStacking
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.List.Sort

set_option backward.isDefEq.respectTransparency false

/-! The physical pieces of the PCS stack, sorted largest first. Keccak's input
and middle lanes share one 64-slot region; fourteen metadata/count columns occupy its remaining slots; output lanes have no physical piece. -/

@[expose] public section

namespace LeanVmSecurity.Instance

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol
open CompPoly CMlPolynomialEval

noncomputable section

/-- The number of independent physical columns of a table. -/
def committedWidth (table : Fin 6) : ℕ :=
  if table.val = 5 then 26 else opcodeWidth (tableOpcode table)

/-- Independent Keccak count columns start at semantic column fourteen. -/
def committedColumn (table : Fin 6) (column : ℕ) : ℕ :=
  if table.val = 5 then column - 14 else column

/-- Physical packed slot of a semantic Keccak column: input, middle, then fourteen metadata aliases. -/
def keccakSlot (column : ℕ) : ℕ :=
  if column < 14 then 50 + column else column - 40

/-- Semantic columns carried by the packed Keccak region. -/
def packedColumn (table : Fin 6) (column : ℕ) : Prop :=
  table.val = 5 ∧ (column < 14 ∨ 40 ≤ column ∧ column < 90)

/-- Packed-column membership is decidable from the semantic index. -/
instance (table : Fin 6) (column : ℕ) : Decidable (packedColumn table column) :=
  inferInstanceAs (Decidable (table.val = 5 ∧ (column < 14 ∨ 40 ≤ column ∧ column < 90)))

/-- Every packed semantic column selects one of the sixty-four committed slots. -/
theorem keccakSlot_lt {table : Fin 6} {column : ℕ} (h : packedColumn table column) :
    keccakSlot column < 64 := by
  unfold keccakSlot
  dsimp [packedColumn] at h
  split_ifs <;> omega

/-- Each independently stacked piece, including the whole packed Keccak region. -/
inductive Piece where
  /-- An ordinary table metadata, witness or count column. -/
  | column (table : Fin 6) (column : Fin (committedWidth table))
  /-- One of the three memory limbs. -/
  | memory (limb : Fin 3)
  /-- Memory finalization counts. -/
  | memoryFinalize
  /-- Public-bytecode finalization counts. -/
  | bytecodeFinalize
  /-- All input and middle states, with fourteen metadata/count slots per permutation. -/
  | keccak
  deriving DecidableEq, Fintype

/-- The log-size of a physical piece. -/
def Piece.height (prog : Program) (layout : Layout) : Piece → ℕ
  | .column table _ => layout.height table
  | .memory _ | .memoryFinalize => layout.memoryLog
  | .bytecodeFinalize => prog.logSize
  | .keccak => layout.height 5 + 6

/-- Production's global-column order: boundary globals, packed Keccak, then independent table columns. -/
def pieceOrder : List Piece :=
  [.memory 0, .memory 1, .memory 2, .memoryFinalize, .bytecodeFinalize, .keccak] ++
    (List.finRange 6).flatMap fun table =>
      (List.finRange (committedWidth table)).map (Piece.column table)

/-- The production enumeration includes every physical piece. -/
theorem mem_pieceOrder (piece : Piece) : piece ∈ pieceOrder := by
  cases piece with
  | column table column =>
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨table, List.mem_finRange table,
      List.mem_map.mpr ⟨column, List.mem_finRange column, rfl⟩⟩)
  | memory limb => fin_cases limb <;> decide +kernel
  | memoryFinalize | bytecodeFinalize | keccak => decide +kernel

/-- Independent pieces occur exactly once in the production enumeration. -/
theorem pieceOrder_nodup : pieceOrder.Nodup := by decide +kernel

/-- The physical piece order is the stable largest-first sort of the finite piece enumeration. -/
def pieces (prog : Program) (layout : Layout) : List Piece :=
  pieceOrder.mergeSort
    (fun a b => decide (b.height prog layout ≤ a.height prog layout))

/-- Every physical piece occurs in the order. -/
theorem mem_pieces (prog : Program) (layout : Layout) (piece : Piece) :
    piece ∈ pieces prog layout := by
  rw [pieces, List.mem_mergeSort]
  exact mem_pieceOrder piece

/-- Physical pieces are not duplicated. -/
theorem pieces_nodup (prog : Program) (layout : Layout) : (pieces prog layout).Nodup := by
  rw [pieces, List.nodup_mergeSort]
  exact pieceOrder_nodup

/-- The sorted index and the logical piece identity are equivalent. -/
def pieceEquiv (prog : Program) (layout : Layout) : Fin (pieces prog layout).length ≃ Piece :=
  List.Nodup.getEquivOfForallMemList _ (pieces_nodup prog layout) (mem_pieces prog layout)

/-- Heights decrease along the physical stack. -/
theorem pieces_descending (prog : Program) (layout : Layout) :
    Antitone (fun i => ((pieceEquiv prog layout) i).height prog layout) := by
  have sorted : (pieces prog layout).Pairwise
      (fun a b => b.height prog layout ≤ a.height prog layout) := by
    simpa only [pieces, decide_eq_true_eq] using
      (List.pairwise_mergeSort
        (le := fun a b : Piece => decide (b.height prog layout ≤ a.height prog layout))
        (by intros; simp_all only [decide_eq_true_eq]; omega)
        (by intros; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
        pieceOrder)
  intro i j hij
  rcases lt_or_eq_of_le hij with hij | rfl
  · exact sorted.rel_get_of_lt hij
  · exact le_rfl

/-- The aligned, largest-first physical block layout of specification §4. -/
def blocks (prog : Program) (layout : Layout) : Algebra.Blocks where
  n := (pieces prog layout).length
  size i := ((pieceEquiv prog layout) i).height prog layout
  descending := pieces_descending prog layout

/-- Index of a named piece in the aligned layout. -/
def pieceIndex (prog : Program) (layout : Layout) (piece : Piece) :
    Fin (blocks prog layout).n := (pieceEquiv prog layout).symm piece

/-- A named piece has its announced height. -/
@[simp] theorem block_size (prog : Program) (layout : Layout) (piece : Piece) :
    (blocks prog layout).size (pieceIndex prog layout piece) = piece.height prog layout := by
  exact congrArg (Piece.height prog layout) ((pieceEquiv prog layout).apply_symm_apply piece)

/-- The smallest power-of-two physical stack containing every piece. -/
def stackVars (prog : Program) (layout : Layout) : ℕ := Nat.clog 2 (blocks prog layout).total

/-- The smallest stack contains every aligned block. -/
theorem blocks_fit (prog : Program) (layout : Layout) :
    (blocks prog layout).total ≤ 2 ^ stackVars prog layout := Nat.le_pow_clog (by decide) _

/-- Convert a Boolean-function table to its numeric little-endian vector. -/
def numericTable {F : Type} {n : ℕ} (q : Whir.Table F n) : CMlPolynomialEval F n :=
  Vector.ofFn fun i => q (Pcs.mask n i)

/-- WHIR and the physical stacking algebra use the same little-endian MLE. -/
theorem numericTable_mle {F : Type} [CommRing F] {n : ℕ}
    (q : Whir.Table F n) (point : Fin n → F) :
    evalMle (numericTable q) (Vector.ofFn point) = Whir.mle q point := by
  rw [Algebra.evalMle_eq_sum, Whir.mle, ← (Pcs.cubeEquiv n).sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.getElem_fin]
  rw [Algebra.lagrangeBasis_getElem_nat]
  simp only [numericTable, Fin.getElem_fin, Vector.getElem_ofFn, Pcs.cubeEquiv,
    Equiv.ofBijective_apply, Whir.eqWeight, Pcs.mask]
  exact mul_comm _ _

/-- WHIR scalar extension is the physical algebra's mixed-ring evaluator. -/
theorem numericTable_eval₂ {n : ℕ} (q : Whir.Table K n) (point : Fin n → E) :
    eval₂Mle (numericTable q) (algebraMap K E) (Vector.ofFn point) =
      Whir.mle (fun u => ofK (q u)) point := by
  rw [eval₂Mle]
  have mapped : CMlPolynomialEval.map (algebraMap K E) (numericTable q) =
      numericTable (fun u => ofK (q u)) := by
    apply Vector.ext
    intro i hi
    simp only [CMlPolynomialEval.map, numericTable, Vector.getElem_map, Vector.getElem_ofFn]
    rfl
  rw [mapped, numericTable_mle]

/-- Read a physical piece at a numeric local index. -/
def readPiece (prog : Program) (layout : Layout) (q : Whir.Table K (stackVars prog layout))
    (piece : Piece) : CMlPolynomialEval K (piece.height prog layout) :=
  Vector.cast (congrArg (2 ^ ·) (block_size prog layout piece))
    ((blocks prog layout).unstack (blocks_fit prog layout) (numericTable q)
      (pieceIndex prog layout piece))

/-- The numeric physical coordinate occupied by one local cell of a named piece. -/
def wordIndex (prog : Program) (layout : Layout) (piece : Piece)
    (i : Fin (2 ^ piece.height prog layout)) : Fin (2 ^ stackVars prog layout) :=
  ⟨i.val + (blocks prog layout).offset (pieceIndex prog layout piece), by
    have h := (blocks prog layout).offset_add_pow_le_total (pieceIndex prog layout piece)
    rw [block_size] at h
    have fit := blocks_fit prog layout
    omega⟩

/-- Reading a piece reads its local index plus the aligned physical offset. -/
theorem readPiece_wordIndex (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) (piece : Piece)
    (i : Fin (2 ^ piece.height prog layout)) :
    (readPiece prog layout q piece)[i.val] = q (Pcs.mask _ (wordIndex prog layout piece i)) := by
  have h := (blocks prog layout).unstack_getElem (blocks_fit prog layout) (numericTable q)
    (pieceIndex prog layout piece) (by simpa only [block_size] using i.isLt)
  simpa only [readPiece, Vector.getElem_cast, numericTable, Vector.getElem_ofFn, wordIndex] using h

/-- Physical piece evaluation is evaluation of the stack at the aligned selector point. -/
theorem readPiece_eval (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) (piece : Piece)
    (point : Vector E (piece.height prog layout)) :
    eval₂Mle (readPiece prog layout q piece) (algebraMap K E) point =
      eval₂Mle (numericTable q) (algebraMap K E)
        ((blocks prog layout).extendPoint (blocks_fit prog layout) (pieceIndex prog layout piece)
          (Vector.cast (block_size prog layout piece).symm point)) := by
  rw [(blocks prog layout).unstack_eval₂]
  simpa only [readPiece, Vector.cast_cast, Vector.cast_rfl] using
    Algebra.eval₂Mle_cast (algebraMap K E) (block_size prog layout piece)
      ((blocks prog layout).unstack (blocks_fit prog layout) (numericTable q)
        (pieceIndex prog layout piece)) (Vector.cast (block_size prog layout piece).symm point)

/-- Lift a point of a named piece to its aligned subcube of the physical stack. -/
def pieceLift (prog : Program) (layout : Layout) (piece : Piece)
    (point : Vector E (piece.height prog layout)) : Vector E (stackVars prog layout) :=
  (blocks prog layout).extendPoint (blocks_fit prog layout) (pieceIndex prog layout piece)
    (Vector.cast (block_size prog layout piece).symm point)

/-- The weighted stack opening selected by a named physical piece. -/
def pieceClaim (prog : Program) (layout : Layout) (piece : Piece)
    (point : Vector E (piece.height prog layout)) (value : E) :
    Whir.Claim E (stackVars prog layout) where
  weight := Whir.eqWeight (fun i => (pieceLift prog layout piece point)[i.val])
  value := value

/-- The selector-weighted physical claim is the piece's own mixed-ring evaluation. -/
theorem pieceClaim_holds (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) (piece : Piece)
    (point : Vector E (piece.height prog layout)) (value : E) :
    (pieceClaim prog layout piece point value).Holds (fun u => ofK (q u)) ↔
      value = eval₂Mle (readPiece prog layout q piece) (algebraMap K E) point := by
  rw [readPiece_eval]
  have point_eq : Vector.ofFn (fun i : Fin (stackVars prog layout) =>
      (pieceLift prog layout piece point)[i.val]) = pieceLift prog layout piece point := by
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_ofFn]
  change Whir.mle (fun u => ofK (q u))
    (fun i => (pieceLift prog layout piece point)[i.val]) = value ↔ _
  rw [← numericTable_eval₂, point_eq]
  exact eq_comm

/-- Assemble honest physical pieces with zero padding up to the power-of-two stack size. -/
def stack (prog : Program) (layout : Layout) (tables : (blocks prog layout).Tables K) :
    CMlPolynomialEval K (stackVars prog layout) :=
  (blocks prog layout).stackAt tables (stackVars prog layout) 0

/-- An ambient stack opening splits as the sum of its selector-weighted piece openings. -/
theorem stack_split (prog : Program) (layout : Layout)
    (tables : (blocks prog layout).Tables K) (point : Vector E (stackVars prog layout)) :
    eval₂Mle (stack prog layout tables) (algebraMap K E) point =
      ∑ i, (blocks prog layout).selectorWeight (blocks_fit prog layout) i point *
        eval₂Mle (tables i) (algebraMap K E)
          ((blocks prog layout).lowPoint (blocks_fit prog layout) i point) := by
  simpa only [stack, map_zero, zero_mul, add_zero] using
    (blocks prog layout).stack_eval₂_ambient (algebraMap K E) tables
      (blocks_fit prog layout) 0 point

end
end LeanVmSecurity.Instance
