/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.NativeRowRefinement

/-! Exact table multiplicities accumulated by the direct native builder. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast.Native
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol LeanVmSecurity.Instance BF64

/-- Every decoded instruction selects one of the six physical tables. -/
theorem table_bound (instruction : WordInstr) : table instruction < 6 := by
  cases instruction <;> dsimp only [table] <;> decide

/-- The native table index and reference opcode select exactly the same rows. -/
theorem table_opcode (instruction : WordInstr) (t : Fin 6) :
    instruction.view.opcode = tableOpcode t ↔ table instruction = t.val := by
  cases instruction <;> fin_cases t <;> dsimp only [table, WordInstr.view, Instr.opcode, tableOpcode] <;> decide

/-- Accumulate table-prefix lengths in the same order as the builder's first pass. -/
def tableCountsFrom (steps : List WordStep) (counts : Array Nat) : Array Nat :=
  steps.foldl (fun counts step => counts.modify (table step.instruction) (· + 1)) counts

/-- Accumulating table lengths preserves the six-entry counter buffer. -/
theorem tableCountsFrom_size (steps : List WordStep) (counts : Array Nat) :
    (tableCountsFrom steps counts).size = counts.size := by
  induction steps generalizing counts with
  | nil => rfl
  | cons step steps ih =>
    simp only [tableCountsFrom, List.foldl_cons] at *
    rw [ih, Array.size_modify]

/-- Every counter is its incoming value plus the exact chronological prefix length. -/
theorem tableCountsFrom_get (steps : List WordStep) (counts : Array Nat) (size : counts.size = 6)
    (t : Fin 6) :
    (tableCountsFrom steps counts)[t.val]?.getD 0 = counts[t.val]?.getD 0 +
      (steps.filter (fun step => table step.instruction = t.val)).length := by
  induction steps generalizing counts with
  | nil => simp only [tableCountsFrom, List.foldl_nil, List.filter_nil, List.length_nil, Nat.add_zero]
  | cons step steps ih =>
    change (tableCountsFrom steps (counts.modify (table step.instruction) (· + 1)))[t.val]?.getD 0 = _
    rw [ih _ (by rw [Array.size_modify, size]), Array.getElem?_modify]
    have inside : t.val < counts.size := by rw [size]; exact t.isLt
    rw [Array.getElem?_eq_getElem inside]
    by_cases selected : table step.instruction = t.val
    · rw [List.filter_cons_of_pos (by simpa only [decide_eq_true_eq] using selected)]
      simp only [selected, ↓reduceIte, Option.map_some, Option.getD_some, List.length_cons]
      omega
    · rw [List.filter_cons_of_neg (by simpa only [decide_eq_true_eq] using selected)]
      simp only [selected, ↓reduceIte, Option.getD_some]

/-- The builder's stateful count pass is precisely its fold over chronological records. -/
theorem countForIn_eq (steps : List WordStep) (counts : Array Nat) :
    (forIn steps counts (fun step counts => pure
      (ForInStep.yield (counts.modify (table step.instruction) (· + 1)))) : Id (Array Nat)) =
      pure (tableCountsFrom steps counts) := by
  induction steps generalizing counts with
  | nil => rfl
  | cons step steps ih =>
    rw [List.forIn_cons]
    exact ih _

/-- The six physical prefix lengths computed in one pass equal the filtered executed-prefix lengths. -/
theorem tableCounts_get (steps : List WordStep) (t : Fin 6) :
    (tableCountsFrom steps (Array.replicate 6 0))[t.val]?.getD 0 =
      (steps.filter (fun step => table step.instruction = t.val)).length := by
  rw [tableCountsFrom_get steps _ (Array.size_replicate ..), Array.getElem?_replicate]
  simp only [t.isLt, ↓reduceIte, Option.getD_some, Nat.zero_add]

/-- The reference witness selects the chronological records of the requested opcode. -/
theorem reference_witness_rows (prog : Program) (machine : Prover.Machine) (op : Opcode) :
    (machine.witness prog).rows op =
      (machine.steps.toList.filter (fun step => step.instruction.opcode = op)).map
        (Prover.Step.row machine.memory) := by
  cases op <;>
    simp only [Prover.Machine.witness, opcodes, List.map_toArray, List.map_cons, List.map_nil,
      List.getElem!_toArray, List.getElem!_cons_zero, List.getElem!_cons_succ]

/-- Interpreting a native trace preserves the exact table-filtered chronological row order. -/
theorem witness_rows (prog : Program) (machine : Machine n) (memoryLog : Nat) (op : Opcode) :
    ((machine.view memoryLog).witness prog).rows op =
      (machine.steps.toList.filter (fun step => step.instruction.view.opcode = op)).map
        (fun step => Prover.Step.row (memoryView memoryLog machine.memory) step.view) := by
  rw [reference_witness_rows]
  simp only [Machine.view, Array.toList_map, List.filter_map, List.map_map, Function.comp_def,
    WordStep.view, memoryView]
  rfl

/-- Native table counters equal the executed table lengths in the specification witness. -/
theorem tableCounts_witness (prog : Program) (machine : Machine n) (memoryLog : Nat) (t : Fin 6) :
    (tableCountsFrom machine.steps.toList (Array.replicate 6 0))[t.val]?.getD 0 =
      (((machine.view memoryLog).witness prog).rows (tableOpcode t)).length := by
  rw [tableCounts_get, witness_rows, List.length_map]
  simp only [table_opcode]

/-- The memory table of a packed machine contains precisely its allocated cells. -/
theorem memRows_view_size (machine : Machine n) (memoryLog : Nat) :
    (memRows ((machine.view memoryLog).witness prog).data).size = n := by
  simp only [Prover.Machine.witness, Machine.view, Prover.Memory.data, memRows,
    eq_self, and_self, ↓reduceDIte, Prover.Memory.words, Array.size_map, WordMemory.view, Array.size_ofFn]

/-- The specification reconstructs the announced memory logarithm from its complete packed image. -/
theorem imageOf_view_log (machine : Machine (2 ^ memoryLog)) (cap : memoryLog ≤ maxLogMem) :
    (imageOf ((machine.view memoryLog).witness prog).data).1 = memoryLog := by
  simp only [imageOf, memRows_view_size, Nat.log_pow (by decide : 1 < 2), Nat.min_eq_left cap]

/-- The packed image has exactly the power-of-two shape required by physical piece placement. -/
theorem view_wellShaped (machine : Machine (2 ^ memoryLog)) (cap : memoryLog ≤ maxLogMem) :
    WellShapedData ((machine.view memoryLog).witness prog).data := by
  constructor
  rw [memRows_view_size, imageOf_view_log machine cap]

/-- Both builder implementations use identical table heights, memory dimensions and stable piece order. -/
theorem builder_layout_eq (prog : Program) (machine : Machine (2 ^ memoryLog))
    (cap : memoryLog ≤ maxLogMem) :
    (Layout.mk (fun t => (tableCountsFrom machine.steps.toList (Array.replicate 6 0))[t.val]?.getD 0)
      memoryLog) = witnessLayout ((machine.view memoryLog).witness prog) := by
  unfold witnessLayout
  rw [imageOf_view_log machine cap]
  congr 1
  funext t
  exact tableCounts_witness prog machine memoryLog t

end LeanVmSecurity.Prover.Fast.Native
