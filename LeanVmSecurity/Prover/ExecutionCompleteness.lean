/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.ExecutionHistory

/-! Universal chronological execution and natural-count completeness from public initialization. -/

@[expose] public section
namespace LeanVmSecurity.Prover
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization

/-- Complete execution histories initialized from the two public words and zero counters. -/
structure ExecutionFacts (code : Executable) (input : PublicInput) (memoryLog : Nat) (machine : Machine)
    (records : List (CountedStep (2 ^ memoryLog) (2 ^ code.program.logSize))) : Prop where
  /-- The memory logarithm is within the public caps. -/
  memoryLogBounds : minLogMem ≤ memoryLog ∧ memoryLog ≤ maxLogMem
  /-- The allocated memory dimension is exact. -/
  size : machine.memory.cells.size = 2 ^ memoryLog
  /-- The completed memory retains the complete canonical address index. -/
  addresses : machine.memory.addresses = Addresses.build memoryLog
  /-- The final zero-filled words model every pending equality. -/
  linked : machine.memory.Linked []
  /-- The bytecode counter array contains every public instruction. -/
  bytecodeSize : machine.bytecodeCounts.size = 2 ^ code.program.logSize
  /-- All and only chronological executed records are retained. -/
  steps : machine.steps.toList = records.map CountedStep.step
  /-- Execution halts at the complete final register pair. -/
  halted : machine.regs = Regs.final code.program
  /-- Registers form one exact path from the public initial state. -/
  stateHistory : StateHistory Regs.initial (records.map fun record => (record.step.source, record.next)) machine.regs
  /-- Memory accesses telescope from zero natural multiplicities. -/
  memoryHistory : CounterHistory (fun _ => 0) (records.flatMap CountedStep.memoryEvents) machine.memory.counter
  /-- Bytecode fetches telescope from zero natural multiplicities. -/
  bytecodeHistory : CounterHistory (fun _ => 0) (records.map CountedStep.bytecodeEvent) (bytecodeCounter machine.bytecodeCounts)
  /-- Every executed row is valid in every total assignment extending the final memory. -/
  valid : ∀ record ∈ records, record.Valid code.program machine.memory
  /-- Every extending final assignment contains the exact two public inputs. -/
  boundary : ∀ assignment, machine.memory.Models assignment →
    assignment 0 = input.word0 ∧ assignment 1 = input.word1

/-- Fresh allocated cells have zero natural access multiplicities. -/
theorem Memory.empty_counter (memoryLog : Nat) :
    ((Memory.empty memoryLog).counter : Fin (2 ^ memoryLog) → Nat) = fun _ => 0 := by
  funext i
  simp only [counter, empty, Array.getElem?_replicate, i.isLt, ↓reduceIte, Option.getD_some]

/-- A fresh bytecode counter array has zero natural multiplicities. -/
theorem bytecodeCounter_replicate (n : Nat) :
    (bytecodeCounter (Array.replicate n 0) : Fin n → Nat) = fun _ => 0 := by
  funext i
  simp only [bytecodeCounter, Array.getElem?_replicate, i.isLt, ↓reduceIte, Option.getD_some]

/-- Every successful public-input execution has universal instruction and natural-count histories. -/
theorem execute_facts (code : Executable) (input : PublicInput) (memoryLog fuel : Nat) (machine : Machine)
    (success : execute code input memoryLog fuel = .ok machine) :
    ∃ records, ExecutionFacts code input memoryLog machine records := by
  unfold execute at success
  split at success
  · cases success
  · next accepted =>
    have shape : minLogMem ≤ memoryLog ∧ memoryLog ≤ maxLogMem ∧ code.program.logSize ≤ memoryLog ∧
        2 ≤ code.mainFrame ∧ code.mainFrame < 2 ^ memoryLog := by
      simpa only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq,
        and_assoc] using accepted
    obtain ⟨first, write0, rest⟩ := (except_bind_ok _ _ _).mp success
    obtain ⟨initial, write1, halted⟩ := (except_bind_ok _ _ _).mp rest
    have effect0 := (Memory.empty memoryLog).write_effect first 0 input.word0 write0
    have effect1 := first.write_effect initial 1 input.word1 write1
    have initialSize : initial.cells.size = 2 ^ memoryLog :=
      effect1.size.trans (effect0.size.trans (Array.size_replicate ..))
    obtain ⟨records, facts⟩ := run_facts code fuel
      ⟨initial, Regs.initial, Array.replicate (2 ^ code.program.logSize) 0, #[], code.mainFrame⟩
      machine initialSize (Array.size_replicate ..) halted
    have initialCounts : (initial.counter : Fin (2 ^ memoryLog) → Nat) = fun _ => 0 :=
      effect1.counter.trans (effect0.counter.trans (Memory.empty_counter memoryLog))
    refine ⟨records, {
      memoryLogBounds := ⟨shape.1, shape.2.1⟩
      size := facts.size
      addresses := facts.addresses.trans (effect1.addresses.trans effect0.addresses)
      linked := facts.linked (effect1.linked (effect0.linked (Memory.empty_linked memoryLog)))
      bytecodeSize := facts.bytecodeSize
      steps := by simpa only [Array.toList_empty, List.nil_append] using facts.steps
      halted := facts.halted
      stateHistory := facts.stateHistory
      memoryHistory := by simpa only [initialCounts] using facts.memoryHistory
      bytecodeHistory := by simpa only [bytecodeCounter_replicate] using facts.bytecodeHistory
      valid := facts.valid
      boundary := ?_ }⟩
    intro assignment model
    have initialized := facts.models assignment model
    obtain ⟨firstModel, one⟩ := first.write_models initial 1 input.word1 write1 assignment initialized
    exact ⟨((Memory.empty memoryLog).write_models first 0 input.word0 write0 assignment firstModel).2, one⟩

end LeanVmSecurity.Prover
