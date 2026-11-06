/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Instance.Physical
public import LeanVmSecurity.Instance.Bits
public import LeanVmSecurity.Keccak.Gkr.InitialBoundary

set_option backward.isDefEq.respectTransparency false

/-! Decode physical PCS candidates into executed rows, arbitrary padding, memory,
and finalization columns, with computed virtual Keccak outputs. -/

@[expose] public section

namespace LeanVmSecurity.Instance

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol


/-- Pack dimension of the announced Keccak table. -/
def packs (layout : Layout) : ℕ := layout.height 5 - 4

/-- Keccak's at-least-512-row padding supplies its four low instance coordinates. -/
theorem keccak_height (layout : Layout) : layout.height 5 = packs layout + 4 := by
  have : 9 ≤ layout.height 5 := by
    change 9 ≤ max 9 _
    exact le_max_left _ _
  dsimp [packs]
  omega

/-- The packed region has six high slot bits, including its fourteen metadata aliases. -/
def packedWords (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) : Vector K (2 ^ (packs layout + 10)) :=
  Vector.cast (congrArg (2 ^ ·) (by
    change layout.height 5 + 6 = packs layout + 10
    rw [keccak_height])) (readPiece prog layout q .keccak)

/-- The packed word at a permutation and a six-bit slot, low instance bits first. -/
def slotWord (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout))
    (row : Fin (2 ^ (packs layout + 4))) (slot : Fin 64) : K :=
  (packedWords prog layout q)[row.val + 2 ^ (packs layout + 4) * slot.val]'(by
    have total : 2 ^ (packs layout + 10) = 2 ^ (packs layout + 4) * 64 := by
      rw [show packs layout + 10 = packs layout + 4 + 6 by omega, pow_add]
      rfl
    rw [total]
    calc
      _ < 2 ^ (packs layout + 4) + 2 ^ (packs layout + 4) * slot.val :=
        Nat.add_lt_add_right row.isLt _
      _ = 2 ^ (packs layout + 4) * (slot.val + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega))

/-- Annex C's witness reads the actual bits of every packed word. -/
def bits (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) : Keccak.Gkr.Witness (packs layout) :=
  fun row slot => wordBits (slotWord prog layout q row slot)

/-- An instance index of the Keccak table, transported through its dimension identity. -/
def keccakIndex (layout : Layout) (table : Fin 6) (row : Fin (2 ^ layout.height table))
    (h : table.val = 5) : Fin (2 ^ (packs layout + 4)) :=
  ⟨row.val, by
    have ht : table = 5 := Fin.ext h
    simpa only [ht, keccak_height] using row.isLt⟩

/-- All logical column values, with input/middle slots and computed virtual outputs. -/
def logicalCell (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout))
    (table : Fin 6) (row : Fin (2 ^ layout.height table)) (column : ℕ) : K :=
  if h : packedColumn table column then
    slotWord prog layout q (keccakIndex layout table row h.1) ⟨keccakSlot column, keccakSlot_lt h⟩
  else if h : table.val = 5 ∧ 90 ≤ column ∧ column < 115 then
    Keccak.Gkr.laneValue g (fun bit =>
      Keccak.Gkr.segmentState (bits prog layout q) (keccakIndex layout table row h.1) 1 12
        (by decide) ⟨64 * (column - 90) + bit.val, by omega⟩)
  else if h : committedColumn table column < committedWidth table then
    (readPiece prog layout q (.column table ⟨committedColumn table column, h⟩))[row.val]
  else 0

/-- The thirteen metadata fields and first read count share the packed region's final fourteen slots. -/
theorem logicalCell_metadata (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) (row : Fin (2 ^ layout.height 5)) (column : Fin 14) :
    logicalCell prog layout q 5 row column.val =
      slotWord prog layout q (keccakIndex layout 5 row rfl) ⟨50 + column.val, by omega⟩ := by
  have packed : packedColumn 5 column.val := ⟨rfl, Or.inl column.isLt⟩
  rw [logicalCell, dite_eq_left packed]
  simp only [keccakSlot, column.isLt, ↓reduceIte]

/-- The complete logical padded table, including the 25 virtual Keccak columns. -/
def logicalRows (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) (table : Fin 6) : List (Array K) :=
  List.ofFn fun row : Fin (2 ^ layout.height table) =>
    Array.ofFn fun column : Fin (opcodeWidth (tableOpcode table)) =>
      logicalCell prog layout q table row column.val

/-- Inverse of the specification's six-table opcode enumeration. -/
def opcodeTable : Opcode → Fin 6
  | .xor => 0 | .mulNative => 1 | .setConstant => 2 | .deref => 3 | .jump => 4 | .keccak => 5

/-- Opcode-to-table routing recovers the same logical table. -/
@[simp] theorem opcodeTable_tableOpcode (table : Fin 6) : opcodeTable (tableOpcode table) = table := by
  fin_cases table <;> rfl

/-- Memory's three limbs are the three independently stacked physical columns. -/
def memoryRows (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) : Array (Vector K 3) :=
  let columns : Vector (Vector K (2 ^ layout.memoryLog)) 3 :=
    Vector.ofFn fun limb => readPiece prog layout q (.memory limb)
  Array.ofFn fun row : Fin (2 ^ layout.memoryLog) =>
    Vector.ofFn fun limb => (columns[limb.val])[row.val]

/-- The execution data names exactly the physical three-limb memory array. -/
def proverData (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) : ProverData K :=
  let memory := memoryRows prog layout q
  { tables name width := if h : name = memDataName ∧ width = 3 then
      h.2.symm ▸ memory else #[]
    publicInput := #[] }

/-- The memory accessor reads exactly the physical memory array. -/
@[simp] theorem memRows_proverData (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) :
    memRows (proverData prog layout q) = memoryRows prog layout q := by
  simp only [memRows, proverData, and_self, ↓reduceDIte]

/-- Decoding a power-of-two physical memory preserves its announced log-size. -/
theorem imageOf_log (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) (h : layout.memoryLog ≤ maxLogMem) :
    (imageOf (proverData prog layout q)).1 = layout.memoryLog := by
  simp only [imageOf, memRows_proverData, memoryRows, Array.size_ofFn,
    Nat.log_pow (by decide : 1 < 2), Nat.min_eq_left h]

/-- Interpretation of a physical candidate as executed prefixes and arbitrary padding. -/
def interpret (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) : Stack prog where
  execution :=
    { data := proverData prog layout q
      rows op := (logicalRows prog layout q (opcodeTable op)).take (layout.executed (opcodeTable op))
      memoryFinalize i := (readPiece prog layout q .memoryFinalize)[i.val % 2 ^ layout.memoryLog]'(Nat.mod_lt _ (Nat.two_pow_pos _))
      bytecodeFinalize i := (readPiece prog layout q .bytecodeFinalize)[i.val] }
  padding table := (logicalRows prog layout q table).drop (layout.executed table)

/-- Splitting at the executed count preserves every committed padding row. -/
@[simp] theorem interpret_rows (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) (table : Fin 6) :
    (interpret prog layout q).rows table = logicalRows prog layout q table := by
  simp only [Stack.rows, interpret, opcodeTable_tableOpcode, List.take_append_drop]

/-- Every announced execution count fits its power-of-two table. -/
theorem executed_le_height (layout : Layout) (table : Fin 6) :
    layout.executed table ≤ 2 ^ layout.height table := by
  exact (le_max_right 1 _).trans ((Nat.le_pow_clog (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))

/-- Every physical candidate has the announced row and memory shapes. -/
theorem interpret_fits (prog : Program) (layout : Layout) (h : layout.Valid)
    (q : Whir.Table K (stackVars prog layout)) : (interpret prog layout q).Fits layout := by
  have hlog := imageOf_log prog layout q h.2.2
  refine ⟨h, ⟨?_⟩, hlog, ?_⟩
  · simp only [interpret, memRows_proverData, memoryRows, Array.size_ofFn, hlog]
  · intro table
    refine ⟨?_, ?_, ?_⟩
    · simp only [interpret, opcodeTable_tableOpcode, List.length_take, logicalRows, List.length_ofFn,
        Nat.min_eq_left (executed_le_height layout table)]
    · rw [interpret_rows, logicalRows, List.length_ofFn]
    · rw [interpret_rows]
      intro row member
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
      exact Array.size_ofFn

end LeanVmSecurity.Instance
