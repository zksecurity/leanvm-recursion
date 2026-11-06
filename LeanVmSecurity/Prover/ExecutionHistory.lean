/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.InstructionSemantics

/-! Chronological state and natural-counter records of honest execution. -/

@[expose] public section
namespace LeanVmSecurity.Prover
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization

/-- A chronological register history records every source and its exact successor. -/
inductive StateHistory {α : Type} : α → List (α × α) → α → Prop
  /-- An empty history stays at its source. -/
  | nil (state) : StateHistory state [] state
  /-- One exact transition precedes the remaining history. -/
  | cons (before next) {events after} (rest : StateHistory next events after) :
      StateHistory before ((before, next) :: events) after

/-- Chronological register transitions balance initial/final state messages with natural multiplicity. -/
theorem StateHistory.balanced {α : Type} {before after : α} {events : List (α × α)}
    (history : StateHistory before events after) :
    (before :: events.map Prod.snd).Perm (after :: events.map Prod.fst) := by
  induction history with
  | nil => rfl
  | cons before next rest ih =>
    exact (ih.cons before).trans (List.Perm.swap _ _ _)

/-- Register histories concatenate at their common boundary. -/
theorem StateHistory.append {α : Type} {before middle after : α} {first second : List (α × α)}
    (left : StateHistory before first middle) (right : StateHistory middle second after) :
    StateHistory before (first ++ second) after := by
  induction left with
  | nil => exact right
  | cons before next rest ih => exact .cons before next (ih right)

/-- Natural bytecode access counters read as a fixed-dimensional coordinate function. -/
def bytecodeCounter (counts : Array Nat) (i : Fin n) : Nat := counts[i.val]?.getD 0

/-- Updating an allocated bytecode counter is exactly one natural-history increment. -/
theorem bytecodeCounter_update (counts : Array Nat) (size : counts.size = n)
    (i : Fin n) (count : Nat) (found : counts[i.val]? = some count) :
    bytecodeCounter (counts.set! i.val (count + 1)) =
      Function.update (bytecodeCounter counts) i (bytecodeCounter counts i + 1) := by
  funext j
  have inside : j.val < counts.size := by rw [size]; exact j.isLt
  simp only [bytecodeCounter, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
    Function.update_apply, Fin.ext_iff]
  by_cases equal : j = i
  · subst j
    simp only [found, Option.getD_some, ↓reduceIte,
      show i.val < counts.size by rw [size]; exact i.isLt]
  · have different : i.val ≠ j.val := fun h => equal (Fin.ext h.symm)
    simp only [different, ↓reduceIte, Ne.symm different]

/-- The ordered memory addresses named by an instruction in a total completed assignment. -/
def instructionAddresses (read : K → E) (r : Regs K) : Instr → Array K
  | .xor a b c | .mulNative a b c => #[r.fp * a, r.fp * b, r.fp * c]
  | .setConstant o _ => #[r.fp * o]
  | .deref o1 o2 o3 _ => #[r.fp * o1, (read (r.fp * o1)).limb 0 * o2, r.fp * o3]
  | .jump oc od of => #[r.fp * oc, r.fp * od, r.fp * of]
  | .keccak om tail b8 cap out _ _ => keccakAddresses r.fp om tail b8 cap ++
      Array.ofFn (fun c : Fin 13 => gpow c.val * r.fp * out)

/-- Every instruction's generated relation and addresses are true in every extending final assignment. -/
theorem perform_semantics (memory result : Memory) (r next : Regs K) (instruction : Instr)
    (cells : Array Nat) (success : perform memory r instruction = .ok (result, cells, next))
    (read : K → E) (model : result.Models (fun i => read (gpow i))) :
    executeWith (fun address => some (read address)) r instruction = some next ∧
      cells.map gpow = instructionAddresses read r instruction := by
  cases instruction with
  | xor a b c => exact performArithmetic_semantics memory result r next true a b c cells success read model
  | mulNative a b c => exact performArithmetic_semantics memory result r next false a b c cells success read model
  | setConstant o value => exact performSet_semantics memory result r next o value cells success read model
  | deref a b c mode => exact performDeref_semantics memory result r next a b c mode cells success read model
  | jump a b c => exact performJump_semantics memory result r next a b c cells success read model
  | keccak om tail b8 cap out oi oo =>
    exact performKeccak_semantics memory result r next om tail b8 cap out oi oo cells success read model

/-- One executed row together with the natural events that emitted its stored counts. -/
structure CountedStep (n m : Nat) where
  /-- The actual executed instruction record. -/
  step : Step
  /-- Exact successor registers. -/
  next : Regs K
  /-- Chronological alias-sensitive memory accesses. -/
  memoryEvents : List (Fin n × Nat)
  /-- Public bytecode index and its pre-access natural count. -/
  bytecodeEvent : Fin m × Nat

/-- A counted row agrees with public bytecode and every total model of the current memory. -/
def CountedStep.Valid (prog : Program) (memory : Memory) (record : CountedStep n (2 ^ prog.logSize)) : Prop :=
  record.step.counts.toList = record.memoryEvents.map (fun event => gpow event.2) ∧
  record.step.bytecodeCount = gpow record.bytecodeEvent.2 ∧
  record.step.source.pc = gpow record.bytecodeEvent.1.val ∧
  record.step.instruction = prog.code record.bytecodeEvent.1 ∧
  ∀ read : K → E, memory.Models (fun i => read (gpow i)) →
    executeWith (fun address => some (read address)) record.step.source record.step.instruction = some record.next ∧
    record.memoryEvents.map (fun event => gpow event.1.val) =
      (instructionAddresses read record.step.source record.step.instruction).toList

/-- Extending memory assignments preserves the validity of every retained counted row. -/
theorem CountedStep.Valid.mono (record : CountedStep n (2 ^ prog.logSize)) (before after : Memory)
    (valid : record.Valid prog before)
    (models : ∀ assignment, after.Models assignment → before.Models assignment) : record.Valid prog after :=
  ⟨valid.1, valid.2.1, valid.2.2.1, valid.2.2.2.1,
    fun read model => valid.2.2.2.2 read (models _ model)⟩

/-- One successful instruction carries its chronological state and both natural lookup histories. -/
structure AdvanceFacts (code : Executable) (before after : Machine)
    (record : CountedStep n (2 ^ code.program.logSize)) : Prop where
  /-- Allocated memory has the same dimension. -/
  size : after.memory.cells.size = n
  /-- The shared address index is unchanged. -/
  addresses : after.memory.addresses = before.memory.addresses
  /-- The public bytecode counter array has its canonical dimension. -/
  bytecodeSize : after.bytecodeCounts.size = 2 ^ code.program.logSize
  /-- Every old constraint still holds in any model of the successor memory. -/
  models : ∀ assignment, after.memory.Models assignment → before.memory.Models assignment
  /-- Deferred equalities retain symmetric unwritten endpoints. -/
  linked : before.memory.Linked [] → after.memory.Linked []
  /-- The source of the emitted record is the old register pair. -/
  source : record.step.source = before.regs
  /-- The retained successor is the new register pair. -/
  target : record.next = after.regs
  /-- Exactly the generated record is appended. -/
  steps : after.steps = before.steps.push record.step
  /-- Every resolved memory access increments its own natural counter. -/
  memoryHistory : CounterHistory before.memory.counter record.memoryEvents after.memory.counter
  /-- Fetch increments precisely the selected public instruction's natural counter. -/
  bytecodeHistory : CounterHistory (bytecodeCounter before.bytecodeCounts)
    [record.bytecodeEvent] (bytecodeCounter after.bytecodeCounts)
  /-- The emitted record is valid in every final memory assignment. -/
  valid : record.Valid code.program after.memory

/-- Successful checked fetch and execution produce all state, memory and bytecode counting invariants. -/
theorem advance_facts (code : Executable) (before after : Machine)
    (size : before.memory.cells.size = n)
    (bytecodeSize : before.bytecodeCounts.size = 2 ^ code.program.logSize)
    (success : advance code before = .ok after) :
    ∃ record : CountedStep n (2 ^ code.program.logSize), AdvanceFacts code before after record := by
  unfold advance at success
  dsimp only at success
  cases fetched : before.memory.addresses.lookup before.regs.pc with
  | none => simp only [fetched] at success; cases success
  | some pc =>
    simp only [fetched] at success
    split at success
    · next bounded =>
      obtain ⟨hinted, hints, rest⟩ := (except_bind_ok _ _ _).mp success
      obtain ⟨performed, performedEq, rest⟩ := (except_bind_ok _ _ _).mp rest
      obtain ⟨prepared, cells, next⟩ := performed
      obtain ⟨bumped, bumpedEq, rest⟩ := (except_bind_ok _ _ _).mp rest
      obtain ⟨counts, memory⟩ := bumped
      cases found : hinted.bytecodeCounts[pc.val]? with
      | none => simp only [found] at rest; cases rest
      | some count =>
        simp only [found] at rest
        change Except.ok _ = Except.ok after at rest
        cases rest
        obtain ⟨hintEffect, registers, bytecodes, steps⟩ := applyHints_effect _ before hinted hints
        have effect := perform_effect hinted.memory prepared hinted.regs next _ cells performedEq
        have preparedSize : prepared.cells.size = n := effect.size.trans (hintEffect.size.trans size)
        obtain ⟨events, history, indices, countValues, resultSize, addresses, models, linked⟩ :=
          bumpAll_history prepared memory preparedSize cells counts bumpedEq
        let index : Fin (2 ^ code.program.logSize) := ⟨pc.val, bounded⟩
        let record : CountedStep n (2 ^ code.program.logSize) :=
          ⟨⟨hinted.regs, code.program.code index, counts, gpow count⟩, next, events, (index, count)⟩
        have initialCounter : (prepared.counter : Fin n → Nat) = before.memory.counter :=
          effect.counter.trans hintEffect.counter
        have bytecodesSize : hinted.bytecodeCounts.size = 2 ^ code.program.logSize := by rw [bytecodes]; exact bytecodeSize
        have oldCount : bytecodeCounter hinted.bytecodeCounts index = count := by
          simp only [bytecodeCounter, index, found, Option.getD_some]
        refine ⟨record, {
          size := resultSize
          addresses := addresses.trans (effect.addresses.trans hintEffect.addresses)
          bytecodeSize := by simpa only [Array.size_set!] using bytecodesSize
          models := fun assignment model => hintEffect.models assignment
            (effect.models assignment ((models assignment).mp model))
          linked := fun before => linked (effect.linked (hintEffect.linked before))
          source := registers
          target := rfl
          steps := by simp only [record, index, steps]
          memoryHistory := by simpa only [initialCounter] using history
          bytecodeHistory := ?_
          valid := ?_ }⟩
        · change CounterHistory (bytecodeCounter before.bytecodeCounts)
            [(index, count)] (bytecodeCounter (hinted.bytecodeCounts.set! index.val (count + 1)))
          rw [bytecodeCounter_update _ bytecodesSize index count found, ← bytecodes, ← oldCount]
          exact CounterHistory.cons _ index (CounterHistory.nil _)
        · refine ⟨countValues, rfl, ?_, rfl, ?_⟩
          · change hinted.regs.pc = gpow pc.val
            rw [registers]
            exact before.memory.addresses.lookup_sound _ pc fetched
          · intro read model
            obtain ⟨execution, accessed⟩ := perform_semantics hinted.memory prepared hinted.regs next _ cells
              performedEq read ((models _).mp model)
            refine ⟨execution, ?_⟩
            have mapped := congrArg (List.map gpow) indices
            simp only [List.map_map, Function.comp_def] at mapped
            exact mapped.trans (by simpa only [Array.toList_map] using congrArg Array.toList accessed)
    · cases success

/-- Complete chronological state and lookup histories retained by a halted bounded run. -/
structure RunFacts (code : Executable) (before after : Machine)
    (records : List (CountedStep n (2 ^ code.program.logSize))) : Prop where
  /-- Memory remains allocated at the announced dimension. -/
  size : after.memory.cells.size = n
  /-- The checked address index is shared across the run. -/
  addresses : after.memory.addresses = before.memory.addresses
  /-- Bytecode counters retain their canonical dimension. -/
  bytecodeSize : after.bytecodeCounts.size = 2 ^ code.program.logSize
  /-- Every final assignment extends all earlier constraints. -/
  models : ∀ assignment, after.memory.Models assignment → before.memory.Models assignment
  /-- The completed memory has a symmetric unwritten-edge graph. -/
  linked : before.memory.Linked [] → after.memory.Linked []
  /-- Executed records are precisely the chronological suffix appended by this run. -/
  steps : after.steps.toList = before.steps.toList ++ records.map CountedStep.step
  /-- The run halts at the complete final register pair. -/
  halted : after.regs = Regs.final code.program
  /-- All source/successor register pairs form one chronological path. -/
  stateHistory : StateHistory before.regs (records.map fun record => (record.step.source, record.next)) after.regs
  /-- Memory counters telescope over all actual accesses. -/
  memoryHistory : CounterHistory before.memory.counter (records.flatMap CountedStep.memoryEvents) after.memory.counter
  /-- Public bytecode counters telescope over all fetched instruction occurrences. -/
  bytecodeHistory : CounterHistory (bytecodeCounter before.bytecodeCounts)
    (records.map CountedStep.bytecodeEvent) (bytecodeCounter after.bytecodeCounts)
  /-- Every row is valid in all assignments extending the completed memory. -/
  valid : ∀ record ∈ records, record.Valid code.program after.memory

/-- A machine already at the exact halt state has empty chronological histories. -/
theorem runFacts_empty (code : Executable) (machine : Machine)
    (size : machine.memory.cells.size = n)
    (bytecodeSize : machine.bytecodeCounts.size = 2 ^ code.program.logSize)
    (halted : machine.regs = Regs.final code.program) : RunFacts code machine machine ([] : List (CountedStep n _)) :=
  ⟨size, rfl, bytecodeSize, fun _ => id, id, by rw [List.map_nil, List.append_nil], halted,
    StateHistory.nil _, CounterHistory.nil _, CounterHistory.nil _,
    by simp only [List.not_mem_nil, false_implies, implies_true]⟩

/-- Every successful bounded run has universal instruction, state and natural-count histories. -/
theorem run_facts (code : Executable) (fuel : Nat) (before after : Machine)
    (size : before.memory.cells.size = n)
    (bytecodeSize : before.bytecodeCounts.size = 2 ^ code.program.logSize)
    (success : run code fuel before = .ok after) :
    ∃ records : List (CountedStep n (2 ^ code.program.logSize)), RunFacts code before after records := by
  induction fuel generalizing before with
  | zero =>
    rw [run] at success
    split at success
    · next halted => cases success; exact ⟨[], runFacts_empty code after size bytecodeSize halted⟩
    · cases success
  | succ fuel ih =>
    rw [run] at success
    split at success
    · next halted => cases success; exact ⟨[], runFacts_empty code after size bytecodeSize halted⟩
    · obtain ⟨next, advanced, rest⟩ := (except_bind_ok _ _ _).mp success
      obtain ⟨record, first⟩ := advance_facts code before next size bytecodeSize advanced
      obtain ⟨records, last⟩ := ih next first.size first.bytecodeSize rest
      refine ⟨record :: records, {
        size := last.size
        addresses := last.addresses.trans first.addresses
        bytecodeSize := last.bytecodeSize
        models := fun assignment model => first.models assignment (last.models assignment model)
        linked := fun linked => last.linked (first.linked linked)
        steps := ?_
        halted := last.halted
        stateHistory := ?_
        memoryHistory := ?_
        bytecodeHistory := ?_
        valid := ?_ }⟩
      · rw [last.steps, first.steps, Array.toList_push, List.append_assoc, List.singleton_append]
        rfl
      · have states := last.stateHistory
        rw [← first.target] at states
        simpa only [List.map_cons, first.source] using StateHistory.cons before.regs record.next states
      · exact first.memoryHistory.append last.memoryHistory
      · exact first.bytecodeHistory.append last.bytecodeHistory
      · intro event member
        rcases List.mem_cons.mp member with rfl | member
        · exact CountedStep.Valid.mono event next.memory after.memory first.valid last.models
        · exact last.valid event member

end LeanVmSecurity.Prover
