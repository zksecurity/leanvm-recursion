/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Instance.Rows
public import LeanVmSecurity.Compose.Layout
public import LeanVmSecurity.Keccak.Gkr.Executable

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option Elab.async false

/-! Weighted physical claims for ordinary columns, packed input/middle lanes,
memory limbs and both finalization counts. -/

@[expose] public section

namespace LeanVmSecurity.Instance

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol


/-- Height of a logical column, including the five boundary columns. -/
def columnHeight (prog : Program) (layout : Layout) : ColumnId → ℕ
  | .table table _ => layout.height table
  | .boundary (.memory _) | .boundary .memoryFinalize => layout.memoryLog
  | .boundary .bytecodeFinalize => prog.logSize

/-- One local cell of a physical piece. -/
abbrev Source (prog : Program) (layout : Layout) :=
  (piece : Piece) × Fin (2 ^ piece.height prog layout)

/-- Source of a logical column cell; virtual outputs and invalid columns have no physical cell. -/
def columnSource (prog : Program) (layout : Layout) (column : ColumnId)
    (row : Fin (2 ^ columnHeight prog layout column)) : Option (Source prog layout) :=
  match column with
  | .table table c =>
      if h : packedColumn table c then
        some ⟨.keccak, ⟨row.val + 2 ^ layout.height 5 * (keccakSlot c), by
          have ht : table = 5 := Fin.ext h.1
          have hr : row.val < 2 ^ layout.height 5 := by simpa only [columnHeight, ht] using row.isLt
          change row.val + 2 ^ layout.height 5 * (keccakSlot c) < 2 ^ (layout.height 5 + 6)
          rw [pow_add]
          calc
            _ < 2 ^ layout.height 5 + 2 ^ layout.height 5 * (keccakSlot c) := Nat.add_lt_add_right hr _
            _ = 2 ^ layout.height 5 * (keccakSlot c + 1) := by ring
            _ ≤ _ := Nat.mul_le_mul_left _ (by have := keccakSlot_lt h; omega)⟩⟩
      else if h : committedColumn table c < committedWidth table then
        some ⟨.column table ⟨committedColumn table c, h⟩, row⟩
      else none
  | .boundary (.memory limb) => some ⟨.memory limb, row⟩
  | .boundary .memoryFinalize => some ⟨.memoryFinalize, row⟩
  | .boundary .bytecodeFinalize => some ⟨.bytecodeFinalize, row⟩

/-- Value of a physical source cell, with absent sources contributing zero. -/
def sourceValue (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) : Option (Source prog layout) → K
  | none => 0
  | some ⟨piece, row⟩ => (readPiece prog layout q piece)[row.val]

/-- Lagrange weight of one logical row at a list-valued extension point. -/
def columnWeight (prog : Program) (layout : Layout) (claim : ColumnClaim)
    (row : Fin (2 ^ columnHeight prog layout claim.column)) : E :=
  ∏ bit : Fin (columnHeight prog layout claim.column),
    eqFactor (claim.point.getD bit.val 0) (Protocol.bit row.val bit.val)

/-- A source contributes its logical Lagrange weight exactly at its physical stack coordinate. -/
def sourceWeight (prog : Program) (layout : Layout) (weight : E)
    (source : Option (Source prog layout)) (u : Whir.Cube (stackVars prog layout)) : E :=
  match source with
  | none => 0
  | some ⟨piece, row⟩ => if Pcs.mask _ (wordIndex prog layout piece row) = u then weight else 0

/-- Physical weighted-sum claim obtained by transferring every logical row through its source. -/
def columnClaim (prog : Program) (layout : Layout) (claim : ColumnClaim) :
    Whir.Claim E (stackVars prog layout) where
  weight u := ∑ row : Fin (2 ^ columnHeight prog layout claim.column),
    sourceWeight prog layout (columnWeight prog layout claim row)
      (columnSource prog layout claim.column row) u
  value := claim.value

/-- Summing a single physical source's indicator reads exactly its source value. -/
theorem sourceWeight_sum (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) (weight : E) (source : Option (Source prog layout)) :
    (∑ u, sourceWeight prog layout weight source u * ofK (q u)) =
      weight * ofK (sourceValue prog layout q source) := by
  cases source with
  | none =>
    simp only [sourceWeight, sourceValue, zero_mul, Finset.sum_const_zero]
    rw [show ofK 0 = 0 from map_zero (algebraMap K E), mul_zero]
  | some source =>
    obtain ⟨piece, row⟩ := source
    simp only [sourceWeight, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      sourceValue, readPiece_wordIndex]

/-- The transferred inner product is the logical multilinear extension of physical source values. -/
theorem columnClaim_holds (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) (claim : ColumnClaim) :
    (columnClaim prog layout claim).Holds (fun u => ofK (q u)) ↔
      claim.value =
        ∑ row : Fin (2 ^ columnHeight prog layout claim.column),
          ofK (sourceValue prog layout q (columnSource prog layout claim.column row)) *
            columnWeight prog layout claim row := by
  change (∑ u, (∑ row, sourceWeight prog layout (columnWeight prog layout claim row)
    (columnSource prog layout claim.column row) u) * ofK (q u)) = claim.value ↔ _
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [sourceWeight_sum]
  simp only [mul_comm]
  exact eq_comm

/-- Every independent physical table column is a logical column of that table. -/
theorem committedWidth_le (table : Fin 6) : committedWidth table ≤ opcodeWidth (tableOpcode table) := by
  fin_cases table <;> decide

/-- Reading an ordinary table cell from the physical source agrees with row interpretation. -/
theorem logicalCell_source (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) (table : Fin 6)
    (row : Fin (2 ^ layout.height table)) (c : ℕ)
    (ordinary : ¬ (table.val = 5 ∧ 90 ≤ c ∧ c < 115)) :
    logicalCell prog layout q table row c =
      sourceValue prog layout q (columnSource prog layout (.table table c) row) := by
  by_cases hs : packedColumn table c
  · rw [logicalCell, dite_eq_left hs, columnSource, dite_eq_left hs]
    simp only [sourceValue, slotWord, packedWords, Vector.getElem_cast, keccakIndex]
    simp only [keccak_height]
  · simp only [logicalCell, columnSource, hs, ordinary, ↓reduceDIte]
    split_ifs <;> rfl

/-- Reading a complete logical padded row at a valid column recovers its decoded cell. -/
theorem logicalRows_cell (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) (table : Fin 6)
    (row : Fin (2 ^ layout.height table)) (c : ℕ) (hc : c < opcodeWidth (tableOpcode table)) :
    (((interpret prog layout q).rows table)[row.val]?.getD #[])[c]?.getD 0 =
      logicalCell prog layout q table row c := by
  simp only [interpret_rows, logicalRows, List.getElem?_ofFn, row.isLt, ↓reduceDIte, Option.getD_some,
    Array.getElem?_ofFn, hc]

/-- Invalid logical column indices read zero from the well-shaped interpreted rows. -/
theorem logicalRows_cell_outside (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) (table : Fin 6)
    (row : Fin (2 ^ layout.height table)) (c : ℕ) (hc : ¬ c < opcodeWidth (tableOpcode table)) :
    (((interpret prog layout q).rows table)[row.val]?.getD #[])[c]?.getD 0 = 0 := by
  simp only [interpret_rows, logicalRows, List.getElem?_ofFn, row.isLt, ↓reduceDIte,
    Option.getD_some, Array.getElem?_ofFn, hc, Option.getD_none]

/-- Every memory image limb is read from the matching physical limb column. -/
theorem memory_limb (prog : Program) (layout : Layout) (valid : layout.Valid)
    (q : Whir.Table K (stackVars prog layout)) (row : Fin (2 ^ layout.memoryLog)) (limb : Fin 3) :
    ((imageOf (proverData prog layout q)).2
      ⟨row.val % 2 ^ (imageOf (proverData prog layout q)).1, Nat.mod_lt _ (Nat.two_pow_pos _)⟩).limb limb =
      (readPiece prog layout q (.memory limb))[row.val] := by
  have hlog := imageOf_log prog layout q valid.2.2
  have hmod : row.val % 2 ^ (imageOf (proverData prog layout q)).1 = row.val := by
    rw [hlog, Nat.mod_eq_of_lt row.isLt]
  have index := imageOf_apply (interpret_fits prog layout valid q).2.1
    ⟨row.val % 2 ^ (imageOf (proverData prog layout q)).1, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    (v := Vector.ofFn fun j : Fin 3 => (readPiece prog layout q (.memory j))[row.val])
    (by simp only [interpret, memRows_proverData, memoryRows, hmod, Array.getElem_ofFn, Vector.getElem_ofFn, Fin.eta]; rfl)
  change (imageOf (proverData prog layout q)).2 _ = _ at index
  rw [index, limb_ofLimbs]
  fin_cases limb <;> simp only [Vector.getElem_ofFn] <;> rfl

/-- Every nonvirtual logical column's MLE is the physical source MLE, including boundary columns. -/
theorem column_correct (prog : Program) (layout : Layout) (valid : layout.Valid)
    (q : Whir.Table K (stackVars prog layout)) (claim : ColumnClaim)
    (ordinary : ¬ Compose.virtualOutput claim) :
    (columnClaim prog layout claim).Holds (fun u => ofK (q u)) ↔
      claim.Holds (interpret prog layout q) layout := by
  rcases claim with ⟨column, point, value⟩
  rw [columnClaim_holds]
  unfold ColumnClaim.Holds
  apply iff_of_eq
  apply congrArg (fun result : E => value = result)
  cases column with
  | table table c =>
    change (∑ row : Fin (2 ^ layout.height table),
      ofK (sourceValue prog layout q (columnSource prog layout (.table table c) row)) *
        columnWeight prog layout ⟨.table table c, point, value⟩ row) = Protocol.column (interpret prog layout q) layout table c point
    unfold Protocol.column Protocol.mle
    apply Finset.sum_congr rfl
    intro row _
    congr 1
    have ho : ¬ (table.val = 5 ∧ 90 ≤ c ∧ c < 115) := by
      simpa only [Compose.virtualOutput] using ordinary
    by_cases hw : c < opcodeWidth (tableOpcode table)
    · exact congrArg ofK ((logicalCell_source prog layout q table row c ho).symm.trans
        (logicalRows_cell prog layout q table row c hw).symm)
    · have hz := logicalRows_cell_outside prog layout q table row c hw
      dsimp only at *
      erw [hz]
      have hs : ¬ packedColumn table c := by
        rintro ⟨ht, hcol⟩
        have heq : table = 5 := Fin.ext ht
        subst table
        have width : opcodeWidth (tableOpcode 5) = 115 := rfl
        omega
      have hn : ¬ committedColumn table c < committedWidth table := by
        by_cases ht : table.val = 5
        · have heq : table = 5 := Fin.ext ht
          subst table
          change ¬ c < 115 at hw
          change ¬ c - 14 < 26
          omega
        · simpa only [committedColumn, committedWidth, ht, ↓reduceIte] using hw
      simp only [columnSource, hs, hn, ↓reduceDIte, sourceValue]
  | boundary boundary =>
    cases boundary with
    | memory limb =>
      change (∑ row : Fin (2 ^ layout.memoryLog),
        ofK ((readPiece prog layout q (.memory limb))[row.val]) * columnWeight prog layout ⟨.boundary (.memory limb), point, value⟩ row) = _
      change _ = Protocol.mle layout.memoryLog (fun i => ofK (((imageOf (proverData prog layout q)).2
        ⟨i % 2 ^ (imageOf (proverData prog layout q)).1, Nat.mod_lt _ (Nat.two_pow_pos _)⟩).limb limb)) point
      unfold Protocol.mle
      apply Finset.sum_congr rfl
      intro row _
      exact congrArg₂ (· * ·) (congrArg ofK (memory_limb prog layout valid q row limb).symm) rfl
    | memoryFinalize =>
      have hlog := imageOf_log prog layout q valid.2.2
      change (∑ row : Fin (2 ^ layout.memoryLog),
        ofK ((readPiece prog layout q .memoryFinalize)[row.val]) * columnWeight prog layout ⟨.boundary .memoryFinalize, point, value⟩ row) = _
      change _ = Protocol.mle layout.memoryLog (fun i => ofK ((readPiece prog layout q .memoryFinalize)[(i % 2 ^ (imageOf (proverData prog layout q)).1) % 2 ^ layout.memoryLog]'(Nat.mod_lt _ (Nat.two_pow_pos _)))) point
      unfold Protocol.mle
      apply Finset.sum_congr rfl
      intro row _
      simp only [hlog, Nat.mod_eq_of_lt row.isLt]
      rfl
    | bytecodeFinalize =>
      change (∑ row : Fin (2 ^ prog.logSize),
        ofK ((readPiece prog layout q .bytecodeFinalize)[row.val]) * columnWeight prog layout ⟨.boundary .bytecodeFinalize, point, value⟩ row) = _
      change _ = Protocol.mle prog.logSize (fun i =>
        ofK ((readPiece prog layout q .bytecodeFinalize)[i % 2 ^ prog.logSize]'(Nat.mod_lt _ (Nat.two_pow_pos _)))) point
      unfold Protocol.mle
      apply Finset.sum_congr rfl
      intro row _
      simp only [Nat.mod_eq_of_lt row.isLt]
      rfl
/-- Polynomial-basis lane packing commutes with the base-field embedding. -/
theorem laneValue_ofK (coefficients : Fin 64 → ZMod 2) :
    ofK (Keccak.Gkr.laneValue g coefficients) = Keccak.Gkr.laneValue (ofK g) coefficients := by
  change (algebraMap K E) (Keccak.Gkr.laneValue g coefficients) = _
  simp only [Keccak.Gkr.laneValue, map_sum, map_mul, map_pow]
  apply Finset.sum_congr rfl
  intro bit _
  congr 1

/-- The virtual output columns are the second segment's computed output lanes. -/
theorem virtual_correct (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) (b : Fin (2 ^ (packs layout + 4))) (lane : Fin 25) :
    ofK ((((interpret prog layout q).rows 5)[b.val]?.getD #[])[90 + lane.val]?.getD 0) =
      Keccak.Gkr.segmentLane (ofK g) (bits prog layout q) b 1 lane := by
  let row : Fin (2 ^ layout.height 5) := ⟨b.val, by simpa only [keccak_height] using b.isLt⟩
  erw [logicalRows_cell prog layout q 5 row (90 + lane.val) (by change 90 + lane.val < 115; omega)]
  have hs : ¬ packedColumn 5 (90 + lane.val) := by
    dsimp [packedColumn]; omega
  have hv : (5 : Fin 6).val = 5 ∧ 90 ≤ 90 + lane.val ∧ 90 + lane.val < 115 := by
    change 5 = 5 ∧ _ ∧ _
    omega
  rw [logicalCell, dite_eq_right hs, dite_eq_left hv]
  simp only [Nat.add_sub_cancel_left, laneValue_ofK]
  rfl

/-- Numeric coordinate of a physical source. -/
def sourceIndex (prog : Program) (layout : Layout) (source : Option (Source prog layout)) : Option Nat :=
  source.map fun source => (wordIndex prog layout source.1 source.2).val
/-- First physical coordinate of a logical column. -/
def columnOrigin (prog : Program) (layout : Layout) (column : ColumnId) : Option Nat :=
  sourceIndex prog layout (columnSource prog layout column ⟨0, Nat.two_pow_pos _⟩)
/-- Logical row numbers advance their physical coordinate by the same amount. -/
theorem columnSource_index (prog : Program) (layout : Layout) (column : ColumnId)
    (row : Fin (2 ^ columnHeight prog layout column)) :
    sourceIndex prog layout (columnSource prog layout column row) =
      (columnOrigin prog layout column).map (· + row.val) := by
  cases column with
  | table table c =>
    simp only [columnOrigin, columnSource, sourceIndex]
    split_ifs <;> simp only [Option.map_some, Option.map_none, wordIndex]
    all_goals (congr 1; omega)
  | boundary boundary =>
    cases boundary <;> simp only [columnOrigin, columnSource, sourceIndex,
      Option.map_some, wordIndex] <;> congr 1 <;> omega
/-- Source indicators can be checked through the exact numeric cube index. -/
theorem sourceWeight_index (prog : Program) (layout : Layout) (weight : E)
    (source : Option (Source prog layout)) (u : Whir.Cube (stackVars prog layout)) :
    sourceWeight prog layout weight source u =
      if sourceIndex prog layout source = some ((Pcs.cubeEquiv _).symm u).val then weight else 0 := by
  cases source with
  | none => rfl
  | some source =>
    have hit : Pcs.mask _ (wordIndex prog layout source.1 source.2) = u ↔
        (wordIndex prog layout source.1 source.2).val = ((Pcs.cubeEquiv _).symm u).val := by
      constructor
      · intro equal
        have same := congrArg (fun v => ((Pcs.cubeEquiv _).symm v).val) equal
        simpa only [← Pcs.cubeEquiv_apply, Equiv.symm_apply_apply] using same
      · intro equal
        have same := Fin.ext equal
        change (Pcs.cubeEquiv _) (wordIndex prog layout source.1 source.2) = u
        rw [same, Equiv.apply_symm_apply]
    simp only [sourceWeight, sourceIndex, Option.map_some, Option.some.injEq, hit]
/-- A column’s logical row weights are the corresponding tensor equality weights. -/
theorem columnWeight_cube (prog : Program) (layout : Layout) (claim : ColumnClaim)
    (row : Fin (2 ^ columnHeight prog layout claim.column)) :
    (Keccak.Gkr.cubeWeights (fun i : Fin (columnHeight prog layout claim.column) =>
      claim.point.getD i.val 0))[row] = columnWeight prog layout claim row := by
  rw [Keccak.Gkr.cubeWeights_get]
  apply Finset.prod_congr rfl
  intro i _
  unfold eqFactor Protocol.bit
  split_ifs <;> simp only [sub_zero, sub_self, mul_zero, mul_one, zero_add, add_zero]

/-- Read the sole matching logical row instead of scanning a column. -/
@[macro_inline] def columnClaimFast (prog : Program) (layout : Layout) (claim : ColumnClaim) :
    Whir.Claim E (stackVars prog layout) :=
  let origin := columnOrigin prog layout claim.column
  let weights := Pcs.sparseCubeWeights (fun i : Fin (columnHeight prog layout claim.column) =>
    claim.point.getD i.val 0)
  { weight := fun u => match origin with
      | none => 0
      | some base =>
        let index := ((Pcs.cubeEquiv _).symm u).val
        if h : base ≤ index ∧ index - base < 2 ^ columnHeight prog layout claim.column then
          weights[(⟨index - base, h.2⟩ : Fin (2 ^ columnHeight prog layout claim.column))] else 0
    value := claim.value }
/-- Direct coordinate lookup is exactly the original sparse column weight. -/
theorem columnClaimFast_weight (prog : Program) (layout : Layout) (claim : ColumnClaim)
    (u : Whir.Cube (stackVars prog layout)) :
    (columnClaimFast prog layout claim).weight u = (columnClaim prog layout claim).weight u := by
  simp only [columnClaim, sourceWeight_index, columnSource_index]
  unfold columnClaimFast
  dsimp only
  simp only [columnWeight_cube, Pcs.sparseCubeWeights_eq]
  cases origin : columnOrigin prog layout claim.column with
  | none => simp only [Option.map_none, reduceCtorEq, ite_false, Finset.sum_const_zero]
  | some base =>
    simp only [Option.map_some, Option.some.injEq]
    split_ifs with inside
    · let row : Fin (2 ^ columnHeight prog layout claim.column) := ⟨_, inside.2⟩
      have unique (j : Fin (2 ^ columnHeight prog layout claim.column)) :
          base + j.val = ((Pcs.cubeEquiv _).symm u).val ↔ j = row := by
        constructor
        · intro equal; apply Fin.ext; dsimp only [row]; omega
        · intro equal; rw [equal]; dsimp only [row]; omega
      simp only [unique, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rfl
    · have outside (j : Fin (2 ^ columnHeight prog layout claim.column)) :
          ¬ base + j.val = ((Pcs.cubeEquiv _).symm u).val := by
        intro equal
        apply inside
        constructor
        · omega
        · have := j.isLt; omega
      simp only [outside, ite_false, Finset.sum_const_zero]
/-- Compiled physical claims use the identical direct row lookup. -/
@[csimp] theorem columnClaim_code : columnClaim = columnClaimFast := by
  funext prog layout claim
  have weights := funext (columnClaimFast_weight prog layout claim)
  cases h : columnOrigin prog layout claim.column <;>
    simpa only [columnClaim, columnClaimFast, h] using
      congrArg (fun weight => (⟨weight, claim.value⟩ : Whir.Claim E (stackVars prog layout))) weights.symm

/-- Prepare a physical column's numeric bounds, tensor and zero before coordinate lookups. -/
@[noinline, nospecialize] def columnClaimNumeric (prog : Program) (layout : Layout) (claim : ColumnClaim) :
    Whir.Claim E (stackVars prog layout) :=
  let origin := columnOrigin prog layout claim.column
  let width := 2 ^ columnHeight prog layout claim.column
  let weights := Pcs.sparseCubeWeights (fun i : Fin (columnHeight prog layout claim.column) =>
    claim.point.getD i.val 0)
  let zero : E := 0
  { weight := fun u => match origin with
      | none => zero
      | some base =>
        let index := (Pcs.cubeIndex (stackVars prog layout) u).val
        if h : base ≤ index ∧ index - base < width then
          weights[(⟨index - base, h.2⟩ : Fin (2 ^ columnHeight prog layout claim.column))] else zero
    value := claim.value }

/-- Numeric lookup preserves the complete physical column claim. -/
@[csimp] theorem columnClaimFast_numeric : @columnClaimFast = @columnClaimNumeric := by
  funext prog layout claim
  rfl

end LeanVmSecurity.Instance
