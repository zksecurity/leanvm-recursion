/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.GroupedRows

/-! Complete generated state and bytecode channels from chronological execution histories. -/

@[expose] public section
namespace LeanVmSecurity.Prover
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization

/-- Generated state pulls are exactly the chronological source states, with natural multiplicity. -/
theorem ExecutionFacts.state_pulls {code : Executable} {input : PublicInput} {memoryLog : Nat}
    {machine : Machine} {records} (facts : ExecutionFacts code input memoryLog machine records) :
    ((machine.witness code.program).messages StatePull .pull).Perm
      (records.map fun record => record.step.source) := by
  apply (machine.witness_messages code.program StatePull .pull).trans
  apply List.Perm.of_eq
  rw [facts.steps, List.flatMap_map]
  calc
    _ = records.flatMap (fun record => [record.step.source]) := by
      apply List.flatMap_congr
      intro record present
      exact record.step.state_pull _ _
        (CountedStep.Valid.counts_size record _ (facts.valid record present) _ facts.finalWord_models)
    _ = _ := by simp only [← List.map_eq_flatMap]

/-- Generated state pushes are exactly the chronological successor states, with natural multiplicity. -/
theorem ExecutionFacts.state_pushes {code : Executable} {input : PublicInput} {memoryLog : Nat}
    {machine : Machine} {records} (facts : ExecutionFacts code input memoryLog machine records) :
    ((machine.witness code.program).messages StatePush .push).Perm
      (records.map CountedStep.next) := by
  apply (machine.witness_messages code.program StatePush .push).trans
  apply List.Perm.of_eq
  rw [facts.steps, List.flatMap_map]
  calc
    _ = records.flatMap (fun record => [record.next]) := by
      apply List.flatMap_congr
      intro record present
      have valid := facts.valid record present
      rw [record.step.state_push _ _
        (CountedStep.Valid.counts_size record _ valid _ facts.finalWord_models),
        record.step.successor_eq _ _ (valid.2.2.2.2 _ facts.finalWord_models).1]
    _ = _ := by simp only [← List.map_eq_flatMap]

/-- Public instruction pulls are exactly the counted chronological bytecode events. -/
theorem ExecutionFacts.bytecode_pulls {code : Executable} {input : PublicInput} {memoryLog : Nat}
    {machine : Machine} {records} (facts : ExecutionFacts code input memoryLog machine records) :
    ((machine.witness code.program).messages BytecodePull .pull).Perm
      (records.map fun record =>
        (⟨gpow record.bytecodeEvent.1.val, gpow record.bytecodeEvent.2,
          (entry (code.program.code record.bytecodeEvent.1))[0],
          Vector.ofFn (fun j : Fin 10 => (entry (code.program.code record.bytecodeEvent.1))[j.val + 1])⟩ : BytecodeMsg K)) := by
  apply (machine.witness_messages code.program BytecodePull .pull).trans
  apply List.Perm.of_eq
  rw [facts.steps, List.flatMap_map]
  calc
    _ = records.flatMap (fun record =>
        [(⟨gpow record.bytecodeEvent.1.val, gpow record.bytecodeEvent.2,
          (entry (code.program.code record.bytecodeEvent.1))[0],
          Vector.ofFn (fun j : Fin 10 => (entry (code.program.code record.bytecodeEvent.1))[j.val + 1])⟩ : BytecodeMsg K)]) := by
      apply List.flatMap_congr
      intro record present
      have valid := facts.valid record present
      rw [record.step.bytecode_pull _ _
        (CountedStep.Valid.counts_size record _ valid _ facts.finalWord_models),
        valid.2.1, valid.2.2.1, valid.2.2.2.1]
    _ = _ := by simp only [← List.map_eq_flatMap]

/-- The generated state channel telescopes from the public initial registers to the halt registers. -/
theorem ExecutionFacts.state_balanced {code : Executable} {input : PublicInput} {memoryLog : Nat}
    {machine : Machine} {records} (facts : ExecutionFacts code input memoryLog machine records) :
    BalancedPair (machine.witness code.program).bus.state := by
  have history := facts.stateHistory.balanced
  simp only [List.map_map, Function.comp_def, facts.halted] at history
  exact (facts.state_pushes.cons _).trans (history.trans (facts.state_pulls.cons _).symm)

/-- The generated public-bytecode channel balances its exact seed and finalize blocks. -/
theorem ExecutionFacts.bytecode_balanced {code : Executable} {input : PublicInput} {memoryLog : Nat}
    {machine : Machine} {records} (facts : ExecutionFacts code input memoryLog machine records) :
    BalancedPair (machine.witness code.program).bus.bytecode := by
  let message := fun (i : Fin (2 ^ code.program.logSize)) (count : Nat) =>
    (⟨gpow i.val, gpow count, (entry (code.program.code i))[0],
      Vector.ofFn (fun j : Fin 10 => (entry (code.program.code i))[j.val + 1])⟩ : BytecodeMsg K)
  have history := facts.bytecodeHistory.balanced message
  have pulls := facts.bytecode_pulls
  have pushes := pulls.map (fun m => { m with count := g * m.count })
  rw [← Witness.bytecode_advances] at pushes
  simp only [List.map_map, Function.comp_def] at pushes
  simp only [List.map_map, Function.comp_def, message, gpow_succ, pow_zero] at history
  exact (List.Perm.refl _ |>.append pushes).trans
    (history.trans (pulls.symm.append (List.Perm.refl _)))

end LeanVmSecurity.Prover
