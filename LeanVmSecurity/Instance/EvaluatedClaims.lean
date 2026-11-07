/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Instance.Claims
public import LeanVmSecurity.Pcs.Evaluated
public import LeanVmSecurity.Compose.Coordinates

/-! Factored evaluation of aligned physical-column opening weights. -/

set_option smartUnfolding false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

@[expose] public section
namespace LeanVmSecurity.Instance
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Protocol

/-- Every present logical column's physical interval fits inside the committed cube. -/
theorem columnOrigin_fits (prog : Program) (layout : Layout) (column : ColumnId)
    (base : Nat) (present : columnOrigin prog layout column = some base) :
    base + 2 ^ columnHeight prog layout column ≤ 2 ^ stackVars prog layout := by
  let height := columnHeight prog layout column
  let lastRow : Fin (2 ^ height) := ⟨2 ^ height - 1, by have := Nat.two_pow_pos height; omega⟩
  have index := columnSource_index prog layout column lastRow
  rw [present, Option.map_some] at index
  cases source : columnSource prog layout column lastRow with
  | none => simp only [source, sourceIndex, Option.map_none, reduceCtorEq] at index
  | some src =>
    simp only [source, sourceIndex, Option.map_some, Option.some.injEq] at index
    have bound := (wordIndex prog layout src.1 src.2).isLt
    dsimp only [lastRow, height] at index
    omega

/-- Every logical column starts at a multiple of its power-of-two row count. -/
theorem columnOrigin_aligned (prog : Program) (layout : Layout) (column : ColumnId)
    (base : Nat) (present : columnOrigin prog layout column = some base) :
    2 ^ columnHeight prog layout column ∣ base := by
  have aligned (piece : Piece) :
      2 ^ piece.height prog layout ∣ (blocks prog layout).offset (pieceIndex prog layout piece) := by
    simpa only [block_size] using (blocks prog layout).pow_size_dvd_offset (pieceIndex prog layout piece)
  cases column with
  | table table c =>
    simp only [columnOrigin, columnSource, sourceIndex] at present
    split_ifs at present with packed committed
    · simp only [Option.map_some, Option.some.injEq, wordIndex, Nat.zero_add] at present
      have ht : table = 5 := Fin.ext packed.1
      subst table
      rw [← present]
      apply Nat.dvd_add
      · exact dvd_mul_right _ _
      · exact dvd_trans (pow_dvd_pow 2 (by omega : layout.height 5 ≤ layout.height 5 + 6)) (aligned .keccak)
    · simp only [Option.map_some, Option.some.injEq, wordIndex, Nat.zero_add] at present
      rw [← present]
      exact aligned (.column table ⟨committedColumn table c, committed⟩)
    · simp only [Option.map_none, reduceCtorEq] at present
  | boundary boundary =>
    cases boundary <;>
      simp only [columnOrigin, columnSource, sourceIndex, Option.map_some,
        Option.some.injEq, wordIndex, Nat.zero_add] at present
    all_goals rw [← present]
    · exact aligned (.memory _)
    · exact aligned .memoryFinalize
    · exact aligned .bytecodeFinalize

/-- A present column's height is bounded by the physical stack dimension. -/
theorem columnHeight_le (prog : Program) (layout : Layout) (column : ColumnId)
    (base : Nat) (present : columnOrigin prog layout column = some base) :
    columnHeight prog layout column ≤ stackVars prog layout := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  have fit := columnOrigin_fits prog layout column base present
  omega

open CompPoly CMlPolynomialEval

/-- Transporting a point transports its complete Lagrange tensor. -/
theorem lagrangeBasis_cast {R : Type} [CommRing R] {n m : Nat} (h : n = m)
    (point : Vector R n) :
    lagrangeBasis (Vector.cast h point) = Vector.cast (congrArg (2 ^ ·) h) (lagrangeBasis point) := by
  cases h
  rfl

/-- An equality kernel is the numeric Lagrange tensor at the same point. -/
theorem eqWeight_vector {R : Type} [CommRing R] {n : Nat} (point : Vector R n)
    (u : Whir.Cube n) :
    Whir.eqWeight (fun i => point[i.val]) u =
      (lagrangeBasis point)[((Pcs.cubeEquiv n).symm u).val] := by
  rw [Algebra.lagrangeBasis_getElem_nat _ ((Pcs.cubeEquiv n).symm u).isLt]
  apply Finset.prod_congr rfl
  intro i _
  have bit := congrFun ((Pcs.cubeEquiv n).apply_symm_apply u) i
  change (((Pcs.cubeEquiv n).symm u).val.testBit i.val) = u i at bit
  simp only [bit, Fin.getElem_fin]

/-- A lifted tensor reads its local tensor precisely on the selected aligned interval. -/
theorem lagrangeBasis_window {R : Type} [CommRing R] {height total : Nat}
    (height_le : height ≤ total) (base : Nat) (aligned : 2 ^ height ∣ base)
    (fits : base + 2 ^ height ≤ 2 ^ total) (point : Vector R height)
    (index : Fin (2 ^ total)) :
    (lagrangeBasis (Vector.cast (Nat.add_sub_cancel' height_le)
      (point ++ (Algebra.boolVec (⟨base / 2 ^ height, by
        apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos height)).mpr
        rw [← pow_add, Nat.sub_add_cancel height_le]
        omega⟩ : Fin (2 ^ (total - height))) : Vector R (total - height)))))[index.val] =
      if h : base ≤ index.val ∧ index.val - base < 2 ^ height then
        (lagrangeBasis point)[index.val - base] else 0 := by
  have positive := Nat.two_pow_pos height
  have multiple : base / 2 ^ height * 2 ^ height = base := Nat.div_mul_cancel aligned
  have window : (base ≤ index.val ∧ index.val - base < 2 ^ height) ↔
      index.val / 2 ^ height = base / 2 ^ height := by
    rw [Nat.div_eq_iff positive, multiple]
    omega
  let low : Fin (2 ^ height) := ⟨index.val % 2 ^ height, Nat.mod_lt _ positive⟩
  let high : Fin (2 ^ (total - height)) := ⟨index.val / 2 ^ height, by
    apply (Nat.div_lt_iff_lt_mul positive).mpr
    rw [← pow_add, Nat.sub_add_cancel height_le]
    exact index.isLt⟩
  have combined : (Algebra.cubeIndex low high).val = index.val := Nat.mod_add_div _ _
  rw [lagrangeBasis_cast, Vector.getElem_cast]
  change (lagrangeBasis _)[index.val]'_ = _
  have tensor := Algebra.lagrangeBasis_cubeIndex
    (point ++ (Algebra.boolVec (⟨base / 2 ^ height, by
      apply (Nat.div_lt_iff_lt_mul positive).mpr
      rw [← pow_add, Nat.sub_add_cancel height_le]
      omega⟩ : Fin (2 ^ (total - height))) : Vector R (total - height))) low high
  simp only [Algebra.lowVec_append, Algebra.highVec_append, Fin.getElem_fin,
    Algebra.lagrangeBasis_boolVec, combined] at tensor
  rw [tensor]
  by_cases inside : base ≤ index.val ∧ index.val - base < 2 ^ height
  · have quot := window.mp inside
    have high_eq : high = ⟨base / 2 ^ height, by
        apply (Nat.div_lt_iff_lt_mul positive).mpr
        rw [← pow_add, Nat.sub_add_cancel height_le]
        omega⟩ := Fin.ext quot
    have remainder : index.val % 2 ^ height = index.val - base := by
      have := Nat.mod_add_div index.val (2 ^ height)
      rw [quot, Nat.mul_comm (2 ^ height), multiple] at this
      omega
    simp only [dite_eq_left inside, high_eq, ite_true, mul_one, low, remainder]
  · have high_ne : high ≠ ⟨base / 2 ^ height, by
        apply (Nat.div_lt_iff_lt_mul positive).mpr
        rw [← pow_add, Nat.sub_add_cancel height_le]
        omega⟩ := fun equal => inside (window.mpr (congrArg Fin.val equal))
    simp only [dite_eq_right inside, high_ne, ite_false, mul_zero]

/-- Lift a column point to its aligned physical interval in the committed stack. -/
def columnTensorPoint (prog : Program) (layout : Layout) (claim : ColumnClaim)
    (base : Nat) (present : columnOrigin prog layout claim.column = some base) :
    Vector E (stackVars prog layout) :=
  let height := columnHeight prog layout claim.column
  let height_le := columnHeight_le prog layout claim.column base present
  Vector.cast (Nat.add_sub_cancel' height_le)
    (Vector.ofFn (fun i : Fin height => claim.point.getD i.val 0) ++
      (Algebra.boolVec (⟨base / 2 ^ height, by
        apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos height)).mpr
        rw [← pow_add, Nat.sub_add_cancel height_le]
        have := columnOrigin_fits prog layout claim.column base present
        have := Nat.two_pow_pos height
        dsimp only [height] at *
        omega⟩ : Fin (2 ^ (stackVars prog layout - height))) :
        Vector E (stackVars prog layout - height)))

/-- Physical column weights are one lifted equality tensor, with zero for absent columns. -/
def columnEvaluated (prog : Program) (layout : Layout) (claim : ColumnClaim) :
    Pcs.EvaluatedClaim (stackVars prog layout) :=
  ⟨match present : columnOrigin prog layout claim.column with
    | none => .combine []
    | some base =>
      let point := columnTensorPoint prog layout claim base present
      .eq (fun i => point[i.val]),
    claim.value⟩

/-- The factored physical-column evaluator retains the original protocol claim. -/
theorem columnEvaluated_claim (prog : Program) (layout : Layout) (claim : ColumnClaim) :
    (columnEvaluated prog layout claim).claim = columnClaimFast prog layout claim := by
  suffices weights : (columnEvaluated prog layout claim).weight.table =
      (columnClaimFast prog layout claim).weight by
    exact congrArg (fun weight => (⟨weight, claim.value⟩ : Whir.Claim E _)) weights
  funext u
  unfold columnEvaluated columnClaimFast
  dsimp only
  split
  · rename_i present
    simp only [present, Pcs.EvaluatedWeight.combine, List.map_nil, List.sum_nil]
  · rename_i base present
    simp only [present]
    simp only [Pcs.EvaluatedWeight.eq_table, eqWeight_vector, columnTensorPoint]
    rw [lagrangeBasis_window (columnHeight_le prog layout claim.column base present)
      base (columnOrigin_aligned prog layout claim.column base present)
      (columnOrigin_fits prog layout claim.column base present)]
    split_ifs with inside
    · rw [Pcs.sparseCubeWeights_eq, Keccak.Gkr.cubeWeights_get,
        Algebra.lagrangeBasis_getElem_nat _ inside.2]
      simp only [Keccak.Gkr.eqWeight, Fin.getElem_fin, Vector.getElem_ofFn]
    · rfl

/-- Column indices beyond the maximum schema width have no physical source. -/
theorem columnOrigin_outside (prog : Semantics.Program) (layout : Layout) (t : Fin 6) (c : Nat)
    (outside : 115 ≤ c) : columnOrigin prog layout (.table t c) = none := by
  have width : committedWidth t ≤ 115 := by
    have all : ∀ t : Fin 6, committedWidth t ≤ 115 := by decide
    exact all t
  have packed : ¬ packedColumn t c := by unfold packedColumn; omega
  have committed : ¬ committedColumn t c < committedWidth t := by
    unfold committedColumn
    split_ifs with keccak
    · have ht : t = 5 := Fin.ext keccak
      subst t
      change ¬ c - 14 < 26
      omega
    · omega
  simp only [columnOrigin, columnSource, packed, committed, ↓reduceDIte, sourceIndex, Option.map_none]

/-- Prepare physical origins once for every schema column and boundary column. -/
@[macro_inline] def cachedOrigins (prog : Semantics.Program) (layout : Layout) : ColumnId → Option Nat :=
  let tables := Vector.ofFn fun t : Fin 6 => Vector.ofFn fun c : Fin 115 =>
    columnOrigin prog layout (.table t c.val)
  let memory := Vector.ofFn fun i : Fin 3 => columnOrigin prog layout (.boundary (.memory i))
  let memoryFinal := columnOrigin prog layout (.boundary .memoryFinalize)
  let bytecodeFinal := columnOrigin prog layout (.boundary .bytecodeFinalize)
  fun column => match column with
    | .table t c => if h : c < 115 then tables[t][c] else none
    | .boundary (.memory i) => memory[i]
    | .boundary .memoryFinalize => memoryFinal
    | .boundary .bytecodeFinalize => bytecodeFinal

/-- Prepared origins agree with the physical source map at every column index. -/
theorem cachedOrigins_eq (prog : Semantics.Program) (layout : Layout) :
    cachedOrigins prog layout = columnOrigin prog layout := by
  funext column
  cases column with
  | table t c =>
    simp only [cachedOrigins]
    split_ifs with inside
    · simp only [Vector.getElem_ofFn, Fin.getElem_fin]
    · exact (columnOrigin_outside prog layout t c (by omega)).symm
  | boundary b => cases b <;> simp only [cachedOrigins, Vector.getElem_ofFn, Fin.getElem_fin]
/-- Construct a column selector directly from its cached dimension and physical origin. -/
def columnPointFromOrigin (total height base : Nat) (point : List E) : Vector E total :=
  Vector.ofFn fun i => if i.val < height then point.getD i.val 0
    else bit (base / 2 ^ height) (i.val - height)

/-- The direct selector is exactly the aligned column tensor point. -/
theorem columnPointFromOrigin_eq (prog : Semantics.Program) (layout : Layout) (claim : ColumnClaim)
    (base : Nat) (present : columnOrigin prog layout claim.column = some base) :
    columnPointFromOrigin (stackVars prog layout) (columnHeight prog layout claim.column) base claim.point =
      columnTensorPoint prog layout claim base present := by
  apply Vector.ext
  intro i hi
  simp only [columnPointFromOrigin, columnTensorPoint, Vector.getElem_ofFn, Vector.getElem_cast,
    Vector.getElem_append, Algebra.boolVec, bit]
  split_ifs <;> rfl

/-- Share the physical origins and stack dimension across an entire opening pool. -/
@[macro_inline] def columnEvaluatedShared (prog : Semantics.Program) (layout : Layout) :
    ColumnClaim → Pcs.EvaluatedClaim (stackVars prog layout) :=
  let total := stackVars prog layout
  let origins := cachedOrigins prog layout
  fun claim =>
    ⟨match origins claim.column with
      | none => .combine []
      | some base =>
        let point := columnPointFromOrigin total (columnHeight prog layout claim.column) base claim.point
        .eq (fun i => point[i.val]), claim.value⟩

/-- Preparing the layout preserves every certified column evaluator. -/
theorem columnEvaluatedShared_eq (prog : Semantics.Program) (layout : Layout) :
    columnEvaluatedShared prog layout = columnEvaluated prog layout := by
  funext claim
  unfold columnEvaluated
  split <;> rename_i hp
  · simp only [columnEvaluatedShared, cachedOrigins_eq, hp]
  · simp only [columnEvaluatedShared, cachedOrigins_eq, hp]
    rw [columnPointFromOrigin_eq prog layout claim _ hp]

/-- Prepare the fixed high-coordinate selector before lifting packed opening points. -/
@[macro_inline] def pieceLiftEvaluator (prog : Semantics.Program) (layout : Layout) (piece : Piece) :
    Vector E (piece.height prog layout) → Vector E (stackVars prog layout) :=
  let block := blocks prog layout
  let index := pieceIndex prog layout piece
  let suffix := (Algebra.boolVec (block.selector (blocks_fit prog layout) index) :
    Vector E (stackVars prog layout - block.size index))
  fun point => Vector.cast (Nat.add_sub_cancel' (block.size_le (blocks_fit prog layout) index))
    (Vector.cast (block_size prog layout piece).symm point ++ suffix)
/-- The prepared lift is exactly the physical piece lift for every input point. -/
theorem pieceLiftEvaluator_eq (prog : Semantics.Program) (layout : Layout) (piece : Piece) :
    pieceLiftEvaluator prog layout piece = pieceLift prog layout piece := by
  rfl

/-- Pull a certified weight back along the initial lane permutation. -/
def permuteEvaluated {n : Nat} (perm : Fin n ≃ Fin n) (claim : Pcs.EvaluatedClaim n) :
    Pcs.EvaluatedClaim n :=
  ⟨{ table := fun u => claim.weight.table (u ∘ perm.symm)
     wordEvaluate := fun point => claim.weight.wordEvaluate (point ∘ perm.symm)
     wordEvaluate_eq := fun point => by
       rw [claim.weight.wordEvaluate_eq, Compose.mle_permute]
       rfl }, claim.value⟩

/-- Erasing a permuted evaluator yields the exact protocol coordinate pullback. -/
theorem permuteEvaluated_claim {n : Nat} (perm : Fin n ≃ Fin n) (claim : Pcs.EvaluatedClaim n) :
    (permuteEvaluated perm claim).claim = Compose.permuteClaim perm claim.claim := rfl

end LeanVmSecurity.Instance
