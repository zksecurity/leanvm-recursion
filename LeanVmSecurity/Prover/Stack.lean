/-
Copyright (c) 2026 zkSecurity.
Adapted from leanEthereum/leanMultisig (Apache-2.0), revision 9d8bce818aa7c7e18e67026e522a9b1539d0a57d.
-/
module

public import LeanVmSecurity.Prover.Certify
public import LeanVmSecurity.Instance.Rows
public import LeanVmSecurity.Instance.Bounds

/-! Physical columns, Keccak state packing and deterministic largest-first stacking. -/

@[expose] public section
namespace LeanVmSecurity.Prover
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol LeanVmSecurity.Instance

/-- Public layout reconstructed from executed table prefixes and the final memory image. -/
def witnessLayout {prog : Program} (w : Witness prog) : Layout :=
  ⟨fun t => (w.rows (tableOpcode t)).length, (imageOf w.data).1⟩

/-- Honest padding includes the twelve-round and twenty-four-round states of the zero input. -/
def paddingRow (op : Opcode) : Array K :=
  if op = .keccak then
    Array.replicate 65 0 ++ (Array.ofFn fun i => wordLane (keccakMiddle (fun _ => 0) i)) ++
      (Array.ofFn fun i => wordLane (keccakState (fun _ => 0) i))
  else Array.replicate (opcodeWidth op) 0

/-- Executed rows followed by the exact production padding row up to the announced height. -/
def paddedRows {prog : Program} (w : Witness prog) (table : Fin 6) : Array (Array K) :=
  let executed := (w.rows (tableOpcode table)).toArray
  executed ++ Array.replicate (2 ^ (witnessLayout w).height table - executed.size)
    (paddingRow (tableOpcode table))

/-- One physical column or packed Keccak region, in its exact local numeric order. -/
def pieceWords {prog : Program} (w : Witness prog) : Piece → Array K
  | .column table column => (paddedRows w table).map fun row =>
      row[if table.val = 5 then column.val + 14 else column.val]?.getD 0
  | .memory limb => (memRows w.data).map fun row => row[limb.val]
  | .memoryFinalize => Array.ofFn w.memoryFinalize
  | .bytecodeFinalize => Array.ofFn w.bytecodeFinalize
  | .keccak =>
      let rows := paddedRows w 5
      let height := (witnessLayout w).height 5
      Array.ofFn fun i : Fin (2 ^ (height + 6)) =>
        let slot := i.val / 2 ^ height
        let column := if slot < 50 then slot + 40 else slot - 50
        (rows[i.val % 2 ^ height]?.getD #[])[column]?.getD 0

/-- Named placement in global physical-column order, with its local log-size and numeric offset. -/
structure Placement where
  /-- Physical piece identity. -/
  piece : Piece
  /-- Logarithmic number of words. -/
  height : Nat
  /-- Offset in the shared stack. -/
  offset : Nat

/-- Stable height ties use the physical schema index, exactly as Rust's largest-first sort. -/
def placement {prog : Program} (w : Witness prog) (piece : Piece) : Placement :=
  let layout := witnessLayout w
  let preceding := (pieces prog layout).take ((pieces prog layout).idxOf piece)
  ⟨piece, piece.height prog layout, (preceding.map fun p => 2 ^ p.height prog layout).sum⟩

/-- Physical placements in schema order; virtual columns have no independent placement. -/
def placements {prog : Program} (w : Witness prog) : Array Placement :=
  (pieceOrder.map (placement w)).toArray

/-- The live physical pieces concatenated in stable descending-height order. -/
def liveWords {prog : Program} (w : Witness prog) : Array K :=
  ((pieces prog (witnessLayout w)).map (pieceWords w)).toArray.flatten

/-- Live PCS lanes round the occupied stack to a multiple of one sixty-fourth of its full size. -/
def committedLength {prog : Program} (w : Witness prog) : Nat :=
  let block := 2 ^ (stackVars prog (witnessLayout w) - 6)
  ((liveWords w).size + block - 1) / block * block

/-- The actual committed K buffer, including its zero tail to the final live lane boundary. -/
def packedStack {prog : Program} (w : Witness prog) : Array K :=
  let live := liveWords w
  live ++ Array.replicate (committedLength w - live.size) 0

/-- The logical padded witness retained beside the physical stack. -/
def logicalStack {prog : Program} (w : Witness prog) : Stack prog where
  execution := w
  padding table := List.replicate (2 ^ (witnessLayout w).height table - (w.rows (tableOpcode table)).length)
    (paddingRow (tableOpcode table))

/-- Executed table prefixes of the retained logical stack are exactly the generated witness. -/
theorem logicalStack_execution {prog : Program} (w : Witness prog) :
    (logicalStack w).execution = w := rfl

/-- Certified generation supplies all constraints-to-execution hypotheses on its executed prefixes. -/
theorem logicalStack_satisfied {prog : Program} {input : PublicInput} (result : Certified prog input) :
    SatisfiedBy prog input (logicalStack result.witness).execution := result.satisfied

/-- Every padded table has exactly its announced power-of-two height. -/
theorem paddedRows_size {prog : Program} (w : Witness prog) (table : Fin 6) :
    (paddedRows w table).size = 2 ^ (witnessLayout w).height table := by
  have h := executed_le_height (witnessLayout w) table
  change (w.rows (tableOpcode table)).length ≤ _ at h
  simp only [paddedRows, Array.size_append, List.size_toArray, Array.size_replicate]
  omega

/-- Physical pieces have their public announced lengths. -/
theorem pieceWords_size {prog : Program} (w : Witness prog) (shape : WellShapedData w.data)
    (piece : Piece) : (pieceWords w piece).size = 2 ^ piece.height prog (witnessLayout w) := by
  cases piece with
  | column table column => simp only [pieceWords, Array.size_map, paddedRows_size, Piece.height]
  | memory limb => simpa only [pieceWords, Array.size_map, Piece.height, witnessLayout] using shape.memRows_size
  | memoryFinalize => simp only [pieceWords, Array.size_ofFn, Piece.height, witnessLayout]
  | bytecodeFinalize => simp only [pieceWords, Array.size_ofFn, Piece.height]
  | keccak => simp only [pieceWords, Array.size_ofFn, Piece.height]

/-- An honest physical block as a dimension-indexed specification table. -/
noncomputable def pieceTable {prog : Program} (w : Witness prog) (piece : Piece) :
    CompPoly.CMlPolynomialEval K (piece.height prog (witnessLayout w)) :=
  Vector.ofFn fun i => (pieceWords w piece)[i.val]?.getD 0

/-- The specification's aligned stack assembled from the generated physical pieces. -/
noncomputable def specificationStack {prog : Program} (w : Witness prog) :
    CompPoly.CMlPolynomialEval K (stackVars prog (witnessLayout w)) :=
  Instance.stack prog (witnessLayout w) (fun i =>
    pieceTable w ((pieceEquiv prog (witnessLayout w)) i))

end LeanVmSecurity.Prover
