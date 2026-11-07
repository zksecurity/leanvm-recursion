/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.CounterHistory
public import LeanVmSecurity.Prover.RowMessages

/-! Opcode grouping preserves every chronological row and message with natural multiplicity. -/

@[expose] public section
namespace LeanVmSecurity.Prover
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization

/-- Witness tables select exactly their opcode's chronological executed records. -/
theorem Machine.witness_rows (prog : Program) (machine : Machine) (op : Opcode) :
    (machine.witness prog).rows op =
      (machine.steps.toList.filter (fun step => step.instruction.opcode = op)).map
        (Step.row machine.memory) := by
  cases op <;>
    simp only [Machine.witness, opcodes, List.map_toArray, List.map_cons, List.map_nil,
      List.getElem!_toArray, List.getElem!_cons_zero, List.getElem!_cons_succ]

/-- Grouping a chronological list into its six opcode tables preserves exact multiplicities. -/
theorem opcodeGroups_perm {α : Type} (opcode : α → Opcode) (items : List α) :
    (opcodes.flatMap (fun op => items.filter (fun item => opcode item = op))).Perm items := by
  induction items with
  | nil => simp only [opcodes, List.flatMap_cons, List.filter_nil, List.flatMap_nil, List.nil_append]; rfl
  | cons item items ih =>
    let x := items.filter (fun item => opcode item = .xor)
    let m := items.filter (fun item => opcode item = .mulNative)
    let s := items.filter (fun item => opcode item = .setConstant)
    let d := items.filter (fun item => opcode item = .deref)
    let j := items.filter (fun item => opcode item = .jump)
    let k := items.filter (fun item => opcode item = .keccak)
    have tail : (x ++ m ++ s ++ d ++ j ++ k).Perm items := by
      simpa only [x, m, s, d, j, k, opcodes, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] using ih
    apply List.Perm.trans (l₂ := item :: (x ++ m ++ s ++ d ++ j ++ k)) _ (tail.cons item)
    cases known : opcode item with
    | xor => simp [opcodes, known, x, m, s, d, j, k, List.append_assoc]
    | mulNative => simp [opcodes, known, x, m, s, d, j, k, List.append_assoc]
    | setConstant => simpa [opcodes, known, x, m, s, d, j, k, List.append_assoc] using
        (List.perm_middle (a := item) (l₁ := x ++ m) (l₂ := s ++ d ++ j ++ k))
    | deref => simpa [opcodes, known, x, m, s, d, j, k, List.append_assoc] using
        (List.perm_middle (a := item) (l₁ := x ++ m ++ s) (l₂ := d ++ j ++ k))
    | jump => simpa [opcodes, known, x, m, s, d, j, k, List.append_assoc] using
        (List.perm_middle (a := item) (l₁ := x ++ m ++ s ++ d) (l₂ := j ++ k))
    | keccak => simpa [opcodes, known, x, m, s, d, j, k, List.append_assoc] using
        (List.perm_middle (a := item) (l₁ := x ++ m ++ s ++ d ++ j) (l₂ := k))

/-- Grouped witness channels are permutations of the chronological row messages. -/
theorem Machine.witness_messages (prog : Program) (machine : Machine)
    {Message : TypeMap} [ProvableType Message] (channel : Channel K Message)
    (direction : Channel.Direction) :
    ((machine.witness prog).messages channel direction).Perm
      (machine.steps.toList.flatMap (fun step =>
        step.messages machine.memory machine.memory.data channel direction)) := by
  rw [Witness.messages_eq_flatMap]
  have table (op : Opcode) :
      ((machine.witness prog).rows op).flatMap (fun row =>
        (machine.witness prog).rowMessages op row channel direction) =
      (machine.steps.toList.filter (fun step => step.instruction.opcode = op)).flatMap
        (fun step => step.messages machine.memory machine.memory.data channel direction) := by
    rw [machine.witness_rows, List.flatMap_map]
    apply List.flatMap_congr
    intro step present
    have opcode : step.instruction.opcode = op := by
      simpa only [decide_eq_true_eq] using (List.mem_filter.mp present).2
    simp only [Witness.rowMessages, Witness.environment, Step.messages, opcode, Machine.witness]
  simp only [table]
  rw [← List.flatMap_assoc]
  exact (opcodeGroups_perm (fun step : Step => step.instruction.opcode) machine.steps.toList).flatMap_right _

end LeanVmSecurity.Prover
