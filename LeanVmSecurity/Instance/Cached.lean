/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Instance.Semantics
public import LeanVmSecurity.Instance.Ring

/-! Shared physical reads and materialized Keccak rounds for execution recovery. -/

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

@[expose] public section
namespace LeanVmSecurity.Instance
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization LeanVmSecurity.Protocol

/-- Read one aligned physical cell without constructing its complete piece. -/
def readCell (prog : Program) (layout : Layout) (q : Whir.Table K (stackVars prog layout))
    (piece : Piece) (i : Fin (2 ^ piece.height prog layout)) : K :=
  q (Pcs.mask _ (wordIndex prog layout piece i))

/-- A direct physical cell read is the corresponding specification-vector entry. -/
theorem readCell_eq (prog : Program) (layout : Layout) (q : Whir.Table K (stackVars prog layout))
    (piece : Piece) (i : Fin (2 ^ piece.height prog layout)) :
    readCell prog layout q piece i = (readPiece prog layout q piece)[i.val] :=
  (readPiece_wordIndex prog layout q piece i).symm

/-- A materialized physical origin and its aligned coordinate reader. -/
structure CellReader (size : Nat) where
  /-- The physical origin shared by every local coordinate. -/
  origin : Nat
  /-- The physical value at each local coordinate. -/
  read : Fin size → K

/-- Prepare a piece's physical origin once for all of its subsequent cell reads. -/
@[noinline, nospecialize] def cellReader (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) (piece : Piece) :
    CellReader (2 ^ piece.height prog layout) :=
  let first := wordIndex prog layout piece ⟨0, Nat.two_pow_pos _⟩
  let dimension := stackVars prog layout
  ⟨first.val, fun i => q (Pcs.mask dimension ⟨i.val + first.val, by
    simpa only [first, wordIndex, Nat.zero_add] using (wordIndex prog layout piece i).isLt⟩)⟩

/-- Preparing an origin preserves every aligned physical cell. -/
theorem cellReader_eq (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) (piece : Piece) :
    (cellReader prog layout q piece).read = readCell prog layout q piece := by
  funext i
  simp only [cellReader, readCell, wordIndex, Nat.zero_add]

/-- Materialize only a piece's coordinates through its prepared physical origin. -/
def pieceShared (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) (piece : Piece) :
    Vector K (2 ^ piece.height prog layout) :=
  let reader := cellReader prog layout q piece
  Vector.ofFn reader.read

/-- Bounded piece materialization is exactly the physical specification's slice. -/
theorem pieceShared_eq (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) (piece : Piece) :
    pieceShared prog layout q piece = readPiece prog layout q piece := by
  apply Vector.ext
  intro i hi
  simp only [pieceShared, Vector.getElem_ofFn, cellReader_eq, readCell_eq]

/-- Materialize the three memory columns without constructing unrelated physical pieces. -/
def memoryRowsShared (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) : Array (Vector K 3) :=
  let columns : Vector (Vector K (2 ^ layout.memoryLog)) 3 :=
    Vector.ofFn fun limb => pieceShared prog layout q (.memory limb)
  Array.ofFn fun row : Fin (2 ^ layout.memoryLog) =>
    Vector.ofFn fun limb => (columns[limb.val])[row.val]

/-- Bounded memory materialization preserves every limb of every memory row. -/
theorem memoryRowsShared_eq (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) :
    memoryRowsShared prog layout q = memoryRows prog layout q := by
  simp only [memoryRowsShared, memoryRows, pieceShared_eq]

/-- Execution data with only its committed memory columns materialized. -/
def proverDataShared (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) : ProverData K :=
  let memory := memoryRowsShared prog layout q
  { tables name width := if h : name = memDataName ∧ width = 3 then
      h.2.symm ▸ memory else #[]
    publicInput := #[] }

/-- Bounded memory reads preserve the execution data used by semantic recovery. -/
theorem proverDataShared_eq (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) :
    proverDataShared prog layout q = proverData prog layout q := by
  simp only [proverDataShared, proverData, memoryRowsShared_eq]

/-- Native interpretation materializes the exact memory slices instead of the whole stack. -/
@[csimp] theorem proverData_code : proverData = proverDataShared := by
  funext prog layout q
  exact (proverDataShared_eq prog layout q).symm

/-- Read a packed slot through an already prepared physical origin. -/
def slotWordPrepared (prog : Program) (layout : Layout)
    (reader : CellReader (2 ^ Piece.height prog layout .keccak))
    (row : Fin (2 ^ (packs layout + 4))) (slot : Fin 64) : K :=
  reader.read ⟨row.val + 2 ^ (packs layout + 4) * slot.val, by
    have total : 2 ^ (layout.height 5 + 6) = 2 ^ (packs layout + 4) * 64 := by
      rw [keccak_height, pow_add]
      rfl
    change _ < 2 ^ (layout.height 5 + 6)
    rw [total]
    calc
      _ < 2 ^ (packs layout + 4) + 2 ^ (packs layout + 4) * slot.val :=
        Nat.add_lt_add_right row.isLt _
      _ = 2 ^ (packs layout + 4) * (slot.val + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)⟩

/-- Read a packed slot directly from its aligned physical coordinate. -/
def slotWordShared (prog : Program) (layout : Layout) (q : Whir.Table K (stackVars prog layout))
    (row : Fin (2 ^ (packs layout + 4))) (slot : Fin 64) : K :=
  slotWordPrepared prog layout (cellReader prog layout q .keccak) row slot

/-- Direct packed reads agree with the packed-vector interface. -/
theorem slotWordShared_eq (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) (row : Fin (2 ^ (packs layout + 4))) (slot : Fin 64) :
    slotWordShared prog layout q row slot = slotWord prog layout q row slot := by
  simp only [slotWordShared, slotWordPrepared, cellReader_eq, readCell_eq, slotWord, packedWords, Vector.getElem_cast]

/-- Materialize each complete Keccak word state once per round. -/
@[macro_inline] def wordRoundsShared (start count : ℕ) (_cap : start + count ≤ 24) (state : KeccakState) : KeccakState :=
  let output := (List.range count).foldl (fun words round =>
    VCVio.Algorithms.Keccak.round words VCVio.Algorithms.Keccak.roundConstants[start + round]!)
    (Array.ofFn state)
  fun lane => output[lane.val]?.getD 0

/-- Materialized word rounds are exactly the lane-based specification. -/
theorem wordRoundsShared_eq (start count : ℕ) (cap : start + count ≤ 24) (state : KeccakState) :
    wordRoundsShared start count cap state = wordRounds start count cap state := by
  funext lane
  unfold wordRoundsShared
  rw [← wordRounds_array start count cap state]
  simp only [Array.getElem?_ofFn, lane.isLt, ↓reduceDIte, Option.getD_some]

/-- The complete middle wire state read through direct physical coordinates. -/
def slotStateShared (prog : Program) (layout : Layout) (q : Whir.Table K (stackVars prog layout))
    (row : Fin (2 ^ (packs layout + 4))) : KeccakState :=
  let read := slotWordShared prog layout q
  fun lane => laneWord (read row ⟨25 + lane.val, by omega⟩)

/-- Shared middle-state reads agree with the physical GKR witness. -/
theorem slotStateShared_eq (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) (row : Fin (2 ^ (packs layout + 4))) :
    slotStateShared prog layout q row = slotState prog layout q row 1 := by
  funext lane
  simp only [slotStateShared, slotState, slotWordShared_eq, Fin.val_one, Nat.mul_one]

/-- Compute a row's twenty-five virtual output words from its shared middle state. -/
@[macro_inline] def virtualWords (prog : Program) (layout : Layout) (q : Whir.Table K (stackVars prog layout))
    (table : Fin 6) (row : Fin (2 ^ layout.height table)) : Fin 25 → K :=
  let values : Vector K 25 := if h : table.val = 5 then
    let state := wordRoundsShared 12 12 (by decide)
      (slotStateShared prog layout q (keccakIndex layout table row h))
    Vector.ofFn fun lane => wordLane (state lane)
  else Vector.replicate 25 0
  fun lane => values[lane.val]

/-- Virtual output words are exactly the twelve-round GKR segment output. -/
theorem virtualWords_eq (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) (table : Fin 6)
    (row : Fin (2 ^ layout.height table)) (h : table.val = 5) (lane : Fin 25) :
    virtualWords prog layout q table row lane =
      Keccak.Gkr.segmentLane g (bits prog layout q) (keccakIndex layout table row h) 1 lane := by
  simp only [virtualWords, h, ↓reduceDIte, Vector.getElem_ofFn,
    wordRoundsShared_eq, slotStateShared_eq]
  exact (segmentLane_word prog layout q _ 1 lane).symm

/-- Read a logical row with shared virtual output words and direct committed coordinates. -/
def logicalRowsShared (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) (table : Fin 6) : List (Array K) :=
  let readers := Vector.ofFn fun column : Fin (opcodeWidth (tableOpcode table)) =>
    if h : committedColumn table column.val < committedWidth table then
      cellReader prog layout q (.column table ⟨committedColumn table column.val, h⟩)
    else (⟨0, fun _ => 0⟩ : CellReader (2 ^ layout.height table))
  let packed := cellReader prog layout q .keccak
  List.ofFn fun row : Fin (2 ^ layout.height table) =>
    let outputs := virtualWords prog layout q table row
    Array.ofFn fun column : Fin (opcodeWidth (tableOpcode table)) =>
      if h : packedColumn table column.val then
        slotWordPrepared prog layout packed (keccakIndex layout table row h.1)
          ⟨keccakSlot column.val, keccakSlot_lt h⟩
      else if h : table.val = 5 ∧ 90 ≤ column.val ∧ column.val < 115 then
        outputs ⟨column.val - 90, by omega⟩
      else readers[column.val].read row

/-- Shared logical rows agree with every committed and virtual specification cell. -/
theorem logicalRowsShared_eq (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) (table : Fin 6) :
    logicalRowsShared prog layout q table = logicalRows prog layout q table := by
  unfold logicalRowsShared logicalRows
  dsimp only
  congr 1
  funext row
  apply Array.ext
  · simp only [Array.size_ofFn]
  · intro i hi hj
    simp only [Array.getElem_ofFn, Vector.getElem_ofFn]
    unfold logicalCell
    split_ifs with packed output committed
    · exact slotWordShared_eq prog layout q _ _
    · rw [virtualWords_eq prog layout q table row output.1]
      unfold Keccak.Gkr.segmentLane
      congr 2
    · simpa only [cellReader_eq] using readCell_eq prog layout q
        (.column table ⟨committedColumn table i, committed⟩) row
    · rfl

/-- Interpret the stack with each logical table and memory image materialized once. -/
def interpretShared (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) : Stack prog :=
  let tables := Vector.ofFn (logicalRowsShared prog layout q)
  let memoryFinal := cellReader prog layout q .memoryFinalize
  let bytecodeFinal := cellReader prog layout q .bytecodeFinalize
  { execution := {
      data := proverData prog layout q
      rows op := (tables[(opcodeTable op).val]).take (layout.executed (opcodeTable op))
      memoryFinalize i := memoryFinal.read
        ⟨i.val % 2 ^ layout.memoryLog, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
      bytecodeFinalize i := bytecodeFinal.read i }
    padding table := (tables[table.val]).drop (layout.executed table) }

/-- The shared interpreter returns exactly the stack named by the semantic certificate. -/
theorem interpretShared_eq (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) :
    interpretShared prog layout q = interpret prog layout q := by
  have reads (piece : Piece) : readCell prog layout q piece =
      (fun i => (readPiece prog layout q piece)[i.val]) :=
    funext fun i => readCell_eq prog layout q piece i
  simp only [interpretShared, cellReader_eq, reads, Vector.getElem_ofFn, logicalRowsShared_eq, Fin.eta,
    interpret]

/-- Read one packed Keccak word directly from its aligned physical coordinate. -/
def packedCell (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) (u : Whir.Cube (packs layout + 10)) : K :=
  let index := (Pcs.cubeEquiv (packs layout + 10)).symm u
  readCell prog layout q .keccak ⟨index.val, by simpa only [packed_height] using index.isLt⟩

/-- A direct packed read equals the corresponding complete specification-vector entry. -/
theorem packedCell_eq (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) (u : Whir.Cube (packs layout + 10)) :
    packedCell prog layout q u = vectorTable (packedWords prog layout q) u := by
  simp only [packedCell, readCell_eq, vectorTable, packedWords, Vector.getElem_cast]

/-- Ring switching reads each bit from one physical cell without rebuilding its packed vector. -/
def ringDirect (prog : Program) (layout : Layout) :
    RingSwitch.Layout (packs layout + 10) (stackVars prog layout) where
  packed q := packedCell prog layout q
  slices q bit u := ZMod.castHom (dvd_refl 2) E (wordBits (packedCell prog layout q u) bit)
  lift := packedLift prog layout
  boolean q bit u := by
    simp only [packedCell_eq]
    exact (ring prog layout).boolean q bit u
  packing q u := by
    simp only [packedCell_eq]
    exact (ring prog layout).packing q u
  read q point := by
    simp only [packedCell_eq]
    exact (ring prog layout).read q point

/-- Direct physical reads preserve the entire certified ring-switching layout. -/
theorem ringDirect_eq (prog : Program) (layout : Layout) : ringDirect prog layout = ring prog layout := by
  have cells : packedCell prog layout = fun q => vectorTable (packedWords prog layout q) := by
    funext q u
    exact packedCell_eq prog layout q u
  simp only [ringDirect, cells, ring]

/-- The native ring layout uses the kernel-equal direct physical cell reader. -/
@[csimp] theorem ring_code : @ring = @ringDirect := by
  funext prog layout
  exact (ringDirect_eq prog layout).symm

end LeanVmSecurity.Instance
