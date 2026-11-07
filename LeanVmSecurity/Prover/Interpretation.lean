/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.StackRefinement
public import LeanVmSecurity.Instance.Semantics

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

/-! Reading generated physical columns through the extractor's logical cell interface. -/

@[expose] public section
namespace LeanVmSecurity.Prover
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol LeanVmSecurity.Instance

/-- A packed slot reads exactly its source row and production Keccak column. -/
theorem slotWord_physicalTable {prog : Program} (w : Witness prog)
    (shape : WellShapedData w.data)
    (row : Fin (2 ^ (packs (witnessLayout w) + 4))) (slot : Fin 64) :
    slotWord prog (witnessLayout w) (physicalTable w) row slot =
      ((paddedRows w 5)[row.val]?.getD #[])[if slot.val < 50 then slot.val + 40 else slot.val - 50]?.getD 0 := by
  let layout := witnessLayout w
  have height := keccak_height layout
  have rowBound : row.val < 2 ^ layout.height 5 := by rw [height]; exact row.isLt
  have positive : 0 < 2 ^ layout.height 5 := Nat.two_pow_pos _
  have indexBound : row.val + 2 ^ layout.height 5 * slot.val < 2 ^ (layout.height 5 + 6) := by
    have total : 2 ^ (layout.height 5 + 6) = 2 ^ layout.height 5 * 64 := by
      rw [pow_add]
      rfl
    rw [total]
    nlinarith [slot.isLt]
  let i : Fin (2 ^ (layout.height 5 + 6)) :=
    ⟨row.val + 2 ^ layout.height 5 * slot.val, indexBound⟩
  have recovered := congrArg (fun table : CompPoly.CMlPolynomialEval K
      (Piece.keccak.height prog layout) => (table : Vector K _)[i.val])
    (readPiece_physicalTable w shape .keccak)
  have localValue := pieceTable_word w .keccak i.val i.isLt
  have localWord : (pieceWords w .keccak)[i.val]?.getD 0 =
      ((paddedRows w 5)[row.val]?.getD #[])[if slot.val < 50 then slot.val + 40 else slot.val - 50]?.getD 0 := by
    change (Array.ofFn fun j : Fin (2 ^ (layout.height 5 + 6)) =>
      ((paddedRows w 5)[j.val % 2 ^ layout.height 5]?.getD #[])[if j.val / 2 ^ layout.height 5 < 50 then j.val / 2 ^ layout.height 5 + 40
         else j.val / 2 ^ layout.height 5 - 50]?.getD 0)[i.val]?.getD 0 = _
    rw [Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact i.isLt),
      Option.getD_some, Array.getElem_ofFn]
    have quotient : i.val / 2 ^ layout.height 5 = slot.val := by
      exact (Nat.add_mul_div_left _ _ positive).trans (by rw [Nat.div_eq_of_lt rowBound, Nat.zero_add])
    have remainder : i.val % 2 ^ layout.height 5 = row.val := by
      exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt rowBound)
    rw [quotient, remainder]
  simpa only [slotWord, packedWords, Vector.getElem_cast, i, height] using
    recovered.trans (localValue.trans localWord)

/-- Every stored logical cell reads back its generated row coordinate, including packed aliases. -/
theorem storedCell_physicalTable {prog : Program} (w : Witness prog)
    (shape : WellShapedData w.data) (table : Fin 6)
    (row : Fin (2 ^ (witnessLayout w).height table)) (column : Nat)
    (width : column < opcodeWidth (tableOpcode table))
    (stored : ¬ (table.val = 5 ∧ 90 ≤ column ∧ column < 115)) :
    logicalCell prog (witnessLayout w) (physicalTable w) table row column =
      ((paddedRows w table)[row.val]?.getD #[])[column]?.getD 0 := by
  by_cases packed : packedColumn table column
  · rw [logicalCell, dite_eq_left packed, slotWord_physicalTable w shape]
    have ht : table = 5 := Fin.ext packed.1
    subst table
    have slot : (if keccakSlot column < 50 then keccakSlot column + 40 else keccakSlot column - 50) = column := by
      rcases packed.2 with low | ⟨lower, upper⟩
      · simp only [keccakSlot, low, ↓reduceIte]
        split <;> omega
      · simp only [keccakSlot, show ¬ column < 14 by omega, ↓reduceIte]
        split <;> omega
    simp only [slot, keccakIndex]
  · have bound : committedColumn table column < committedWidth table := by
      by_cases ht : table.val = 5
      · have htable : table = 5 := Fin.ext ht
        have wc : column < 115 := by simpa only [htable, show opcodeWidth (tableOpcode (5 : Fin 6)) = 115 from rfl] using width
        have range : 14 ≤ column ∧ column < 40 := by
          dsimp [packedColumn] at packed
          omega
        simp only [committedColumn, committedWidth, ht, ↓reduceIte]
        omega
      · simpa only [committedColumn, committedWidth, ht, ↓reduceIte] using width
    rw [logicalCell, dite_eq_right packed, dite_eq_right stored, dite_eq_left bound,
      readPiece_physicalTable w shape, pieceTable_word]
    have sourceBound : row.val < (paddedRows w table).size := by
      rw [paddedRows_size]
      exact row.isLt
    change ((paddedRows w table).map fun r =>
      r[if table.val = 5 then committedColumn table column + 14 else committedColumn table column]?.getD 0)[row.val]?.getD 0 = _
    rw [Array.getElem?_map, Array.getElem?_eq_getElem sourceBound]
    simp only [Option.map_some, Option.getD_some]
    by_cases ht : table.val = 5
    · have range : 14 ≤ column := by
        dsimp [packedColumn] at packed
        omega
      simp only [ht, committedColumn, ↓reduceIte, Nat.sub_add_cancel range]
    · simp only [ht, committedColumn, ↓reduceIte]

/-- Physical middle-state slots decode to the generator's exact retained middle lanes. -/
theorem slotState_middle_physicalTable {prog : Program} (w : Witness prog)
    (shape : WellShapedData w.data) (row : Fin (2 ^ (packs (witnessLayout w) + 4))) :
    slotState prog (witnessLayout w) (physicalTable w) row 1 =
      fun lane => laneWord (((paddedRows w 5)[row.val]?.getD #[])[65 + lane.val]?.getD 0) := by
  funext lane
  unfold slotState
  rw [slotWord_physicalTable w shape]
  simp only [Fin.val_one, Nat.mul_one, show 25 + lane.val < 50 by omega, ↓reduceIte]
  congr 3
  omega

/-- Virtual output lanes in the extractor are the final twelve rounds from the generated middle state. -/
theorem virtualOutput_physicalTable {prog : Program} (w : Witness prog)
    (shape : WellShapedData w.data) (row : Fin (2 ^ (witnessLayout w).height 5)) (lane : Fin 25) :
    logicalCell prog (witnessLayout w) (physicalTable w) 5 row (90 + lane.val) =
      wordLane (wordRounds 12 12 (by decide)
        (fun l => laneWord (((paddedRows w 5)[row.val]?.getD #[])[65 + l.val]?.getD 0)) lane) := by
  have hs : ¬ packedColumn 5 (90 + lane.val) := by dsimp [packedColumn]; omega
  have hv : (5 : Fin 6).val = 5 ∧ 90 ≤ 90 + lane.val ∧ 90 + lane.val < 115 := by
    change 5 = 5 ∧ _ ∧ _
    omega
  rw [logicalCell, dite_eq_right hs, dite_eq_left hv]
  simp only [Nat.add_sub_cancel_left]
  change Keccak.Gkr.segmentLane g (bits prog (witnessLayout w) (physicalTable w))
    (keccakIndex (witnessLayout w) 5 row rfl) 1 lane = _
  rw [segmentLane_word, slotState_middle_physicalTable w shape]
  rfl


/-- A semantic Keccak row's virtual output is determined by its committed middle lanes. -/
theorem row_virtualCorrect {prog : Program} (w : Witness prog) (row : Array K)
    (valid : KeccakRelation (valueFromOffset KeccakRow 0 (w.environment .keccak row)))
    (lane : Fin 25) :
    row[90 + lane.val]?.getD 0 = wordLane (wordRounds 12 12 (by decide)
      (fun l => laneWord (row[65 + l.val]?.getD 0)) lane) := by
  let r := valueFromOffset KeccakRow 0 (w.environment .keccak row)
  have middle : keccakLaneState r.middle = wordRounds 0 12 (by decide) (keccakLaneState r.input) :=
    valid.1.trans (wordRounds_middle _).symm
  have last : wordRounds 12 12 (by decide) (keccakLaneState r.middle) = keccakLaneState r.output := by
    rw [middle, wordRounds_full, valid.2]
  have output : r.output[lane.val] = wordLane (wordRounds 12 12 (by decide) (keccakLaneState r.middle) lane) := by
    rw [last, keccakLaneState, wordLane_laneWord]
  have middleRead : keccakLaneState r.middle = fun l => laneWord (row[65 + l.val]?.getD 0) := by
    funext l
    unfold keccakLaneState r
    rw [decoded_middle]
  rw [middleRead] at output
  exact (decoded_output prog w row lane).symm.trans output

/-- The canonical padding row's middle coordinate is its twelve-round zero-state lane. -/
theorem paddingRow_middle (lane : Fin 25) :
    (paddingRow .keccak)[65 + lane.val]?.getD 0 = wordLane (keccakMiddle (fun _ => 0) lane) := by
  simp only [paddingRow, ↓reduceIte, Array.getElem?_append,
    Array.size_append, Array.size_replicate, Array.size_ofFn]
  rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  simp only [Nat.add_sub_cancel_left, Array.getElem?_ofFn, lane.isLt, ↓reduceDIte, Option.getD_some]

/-- The canonical padding row's output coordinate is its complete zero-state permutation lane. -/
theorem paddingRow_output (lane : Fin 25) :
    (paddingRow .keccak)[90 + lane.val]?.getD 0 = wordLane (keccakState (fun _ => 0) lane) := by
  simp only [paddingRow, ↓reduceIte, Array.getElem?_append,
    Array.size_append, Array.size_replicate, Array.size_ofFn]
  rw [ite_eq_right (by omega)]
  simp only [show 65 + 25 = (90 : Nat) from rfl, Nat.add_sub_cancel_left,
    Array.getElem?_ofFn, lane.isLt, ↓reduceDIte, Option.getD_some]

/-- Canonical padding has the same virtual-output rule as an executed honest row. -/
theorem paddingRow_virtualCorrect (lane : Fin 25) :
    (paddingRow .keccak)[90 + lane.val]?.getD 0 = wordLane (wordRounds 12 12 (by decide)
      (fun l => laneWord ((paddingRow .keccak)[65 + l.val]?.getD 0)) lane) := by
  simp only [paddingRow_middle, laneWord_wordLane, paddingRow_output]
  rw [← wordRounds_middle, wordRounds_full]

/-- Every executed or padded Keccak row obeys the exact virtual-output recovery rule. -/
theorem paddedRow_virtualCorrect {prog : Program} (w : Witness prog)
    (valid : w.KeccakRowsValid) (row : Fin (2 ^ (witnessLayout w).height 5)) (lane : Fin 25) :
    (((paddedRows w 5)[row.val]?.getD #[])[90 + lane.val]?.getD 0) = wordLane (wordRounds 12 12 (by decide)
      (fun l => laneWord (((paddedRows w 5)[row.val]?.getD #[])[65 + l.val]?.getD 0)) lane) := by
  have bound : row.val < (paddedRows w 5).size := by rw [paddedRows_size]; exact row.isLt
  have member : (paddedRows w 5)[row.val]?.getD #[] ∈ paddedRows w 5 := by
    rw [Array.getElem?_eq_getElem bound, Option.getD_some]
    exact Array.getElem_mem bound
  rw [paddedRows, Array.mem_append] at member
  rcases member with executed | padding
  · change (paddedRows w 5)[row.val]?.getD #[] ∈ (w.rows .keccak).toArray at executed
    exact row_virtualCorrect w _ (valid _ (by simpa only [List.mem_toArray] using executed)) lane
  · have equal := (Array.mem_replicate.mp padding).2
    change (paddedRows w 5)[row.val]?.getD #[] = paddingRow .keccak at equal
    rw [equal]
    exact paddingRow_virtualCorrect lane

/-- Every logical cell, including virtual Keccak outputs, is recovered from the generated physical stack. -/
theorem logicalCell_physicalTable {prog : Program} (w : Witness prog)
    (shape : WellShapedData w.data) (valid : w.KeccakRowsValid)
    (table : Fin 6) (row : Fin (2 ^ (witnessLayout w).height table))
    (column : Fin (opcodeWidth (tableOpcode table))) :
    logicalCell prog (witnessLayout w) (physicalTable w) table row column.val =
      ((paddedRows w table)[row.val]?.getD #[])[column.val]?.getD 0 := by
  by_cases virtual : table.val = 5 ∧ 90 ≤ column.val ∧ column.val < 115
  · have ht : table = 5 := Fin.ext virtual.1
    subst table
    let lane : Fin 25 := ⟨column.val - 90, by omega⟩
    have index : column.val = 90 + lane.val := by dsimp [lane]; omega
    rw [index, virtualOutput_physicalTable w shape]
    exact (paddedRow_virtualCorrect w valid row lane).symm
  · exact storedCell_physicalTable w shape table row column.val column.isLt virtual

/-- Canonical padding has the complete logical width of its opcode. -/
theorem paddingRow_size (op : Opcode) : (paddingRow op).size = opcodeWidth op := by
  by_cases h : op = .keccak
  · subst op
    change (Array.replicate 65 (0 : K) ++ Array.ofFn _ ++ Array.ofFn _).size = 115
    simp only [Array.size_append, Array.size_replicate, Array.size_ofFn]
  · simp only [paddingRow, h, ↓reduceIte, Array.size_replicate]

/-- Every generated padded row retains its complete logical width. -/
theorem paddedRow_size {prog : Program} (w : Witness prog) (constraints : w.TableConstraints)
    (table : Fin 6) (row : Fin (2 ^ (witnessLayout w).height table)) :
    ((paddedRows w table)[row.val]?.getD #[]).size = opcodeWidth (tableOpcode table) := by
  have bound : row.val < (paddedRows w table).size := by rw [paddedRows_size]; exact row.isLt
  have member : (paddedRows w table)[row.val]?.getD #[] ∈ paddedRows w table := by
    rw [Array.getElem?_eq_getElem bound, Option.getD_some]
    exact Array.getElem_mem bound
  rw [paddedRows, Array.mem_append] at member
  rcases member with executed | padding
  · change (paddedRows w table)[row.val]?.getD #[] ∈ (w.rows (tableOpcode table)).toArray at executed
    exact (constraints _ _ (by simpa only [List.mem_toArray] using executed)).1
  · have equal := (Array.mem_replicate.mp padding).2
    change (paddedRows w table)[row.val]?.getD #[] = paddingRow (tableOpcode table) at equal
    rw [equal, paddingRow_size]

/-- The extractor's complete logical tables equal the generated executed prefixes and padding. -/
theorem logicalRows_physicalTable {prog : Program} (w : Witness prog)
    (shape : WellShapedData w.data) (constraints : w.TableConstraints) (valid : w.KeccakRowsValid)
    (table : Fin 6) :
    logicalRows prog (witnessLayout w) (physicalTable w) table = (paddedRows w table).toList := by
  apply List.ext_getElem (by simp only [logicalRows, List.length_ofFn, Array.length_toList, paddedRows_size])
  intro i hi hj
  have bound : i < 2 ^ (witnessLayout w).height table := by
    simpa only [logicalRows, List.length_ofFn] using hi
  simp only [logicalRows, List.getElem_ofFn, Array.getElem_toList]
  apply Array.ext
  · rw [Array.size_ofFn, ← paddedRow_size w constraints table ⟨i, bound⟩,
      Array.getElem?_eq_getElem (by rw [paddedRows_size]; exact bound), Option.getD_some]
  · intro c hc hd
    rw [Array.getElem_ofFn]
    have column : c < opcodeWidth (tableOpcode table) := by simpa only [Array.size_ofFn] using hc
    have recovered := logicalCell_physicalTable w shape valid table ⟨i, bound⟩ ⟨c, column⟩
    simpa only [Array.getElem?_eq_getElem (by rw [paddedRows_size]; exact bound),
      Option.getD_some, Array.getElem?_eq_getElem hd] using recovered

/-- The opcode enumeration and the logical decoder use inverse table indices. -/
theorem tableOpcode_opcodeTable (op : Opcode) : tableOpcode (opcodeTable op) = op := by
  cases op <;> rfl

/-- The extractor's executed prefixes recover every generated instruction row. -/
theorem interpret_execution_rows {prog : Program} (w : Witness prog)
    (shape : WellShapedData w.data) (constraints : w.TableConstraints) (valid : w.KeccakRowsValid)
    (op : Opcode) :
    (interpret prog (witnessLayout w) (physicalTable w)).execution.rows op = w.rows op := by
  change (logicalRows prog (witnessLayout w) (physicalTable w) (opcodeTable op)).take _ = _
  rw [logicalRows_physicalTable w shape constraints valid]
  simp only [paddedRows, witnessLayout, tableOpcode_opcodeTable, Array.toList_append,
    Array.toList_replicate, List.take_left]

/-- The extractor's complete padded tables are the certified generator's retained logical stack. -/
theorem Certified.interpret_rows {prog : Program} {input : PublicInput}
    (result : Certified prog input) (table : Fin 6) :
    (interpret prog (witnessLayout result.witness) (physicalTable result.witness)).rows table =
      (logicalStack result.witness).rows table := by
  rw [LeanVmSecurity.Instance.interpret_rows, logicalRows_physicalTable result.witness result.satisfied.caps.memory_shape
    result.satisfied.constraints result.satisfied.keccak]
  simp only [paddedRows, logicalStack, Stack.rows, Array.toList_append,
    Array.toList_replicate, List.size_toArray]

/-- The extractor reads the generated memory array without changing any limb. -/
theorem memoryRows_physicalTable {prog : Program} (w : Witness prog)
    (shape : WellShapedData w.data) :
    memoryRows prog (witnessLayout w) (physicalTable w) = memRows w.data := by
  unfold LeanVmSecurity.Instance.memoryRows
  apply Array.ext
  · rw [Array.size_ofFn, shape.memRows_size]
    rfl
  · intro i hi hj
    rw [Array.getElem_ofFn]
    apply Vector.ext
    intro limb hlimb
    have bound : i < 2 ^ (witnessLayout w).memoryLog := by
      simpa only [Array.size_ofFn] using hi
    simp only [Vector.getElem_ofFn]
    change (readPiece prog (witnessLayout w) (physicalTable w)
      (.memory ⟨limb, hlimb⟩))[i]'bound = (memRows w.data)[i][limb]
    rw [readPiece_physicalTable w shape, pieceTable_word]
    change ((memRows w.data).map fun row => row[limb])[i]?.getD 0 = _
    rw [Array.getElem?_map, Array.getElem?_eq_getElem hj]
    rfl

/-- Reading the finalization block recovers the generator's exact memory counts. -/
theorem memoryFinalize_physicalTable {prog : Program} (w : Witness prog)
    (shape : WellShapedData w.data) (i : Fin (2 ^ (imageOf w.data).1)) :
    (readPiece prog (witnessLayout w) (physicalTable w) .memoryFinalize)[i.val] = w.memoryFinalize i := by
  rw [readPiece_physicalTable w shape, pieceTable_word]
  change (Array.ofFn w.memoryFinalize)[i.val]?.getD 0 = _
  simp only [Array.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some]

/-- Reading the finalization block recovers the generator's exact public-bytecode counts. -/
theorem bytecodeFinalize_physicalTable {prog : Program} (w : Witness prog)
    (shape : WellShapedData w.data) (i : Fin (2 ^ prog.logSize)) :
    (readPiece prog (witnessLayout w) (physicalTable w) .bytecodeFinalize)[i.val] = w.bytecodeFinalize i := by
  rw [readPiece_physicalTable w shape, pieceTable_word]
  change (Array.ofFn w.bytecodeFinalize)[i.val]?.getD 0 = _
  simp only [Array.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some]

end LeanVmSecurity.Prover
