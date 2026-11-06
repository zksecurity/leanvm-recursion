/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.NativeCacheRefinement

/-! Allocation advice simulation over packed memory. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast.Native
open LeanVmSecurity.Field LeanVmSecurity.Semantics BF64

/-- The machine interpretation uses the canonical reference memory index. -/
@[simp] theorem Machine.view_memory (memoryLog : Nat) (machine : Machine n) :
    (machine.view memoryLog).memory = memoryView memoryLog machine.memory := rfl

/-- The machine interpretation shares the canonical reference address book. -/
@[simp] theorem Machine.view_addresses (memoryLog : Nat) (machine : Machine n) :
    (machine.view memoryLog).memory.addresses = Addresses.build memoryLog := rfl

/-- The machine interpretation retains the two scalar registers. -/
@[simp] theorem Machine.view_regs (memoryLog : Nat) (machine : Machine n) :
    (machine.view memoryLog).regs = (Registers.mk machine.pc machine.fp).view := rfl

/-- A missing packed value is exactly a missing reference cell value at an allocated index. -/
theorem peek_none (memoryLog : Nat) (memory : WordMemory n) (i : Nat) (hi : i < n) :
    (memory.peek i).isNone = ((memoryView memoryLog memory).cells[i]'(by
      simpa only [memoryView, WordMemory.view_size] using hi)).value.isNone := by
  simp only [WordMemory.peek, hi, ↓reduceDIte, memoryView, WordMemory.view,
    Array.getElem_ofFn, WordMemory.cell]
  split <;> rfl

/-- Native allocation decisions agree with every reference hint, including dynamic sizes and failures. -/
theorem hintAllocation_eq (memoryLog : Nat) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1) (book : WordBook (2 ^ memoryLog))
    (built : WordBook.build (2 ^ memoryLog) hf = .ok book)
    (frame : Nat) (hint : WordHint) (machine : Machine (2 ^ memoryLog)) :
    hintAllocation book frame hint machine =
      Prover.hintAllocation frame hint.view (machine.view memoryLog) := by
  cases hint with
  | frameAddress offset =>
    simp only [hintAllocation, Prover.hintAllocation, WordHint.view, Machine.view_memory,
      memoryView, WordMemory.view_size]
  | alloc pointer size => rfl
  | allocDyn pointer sizeCell =>
    simp only [hintAllocation, Prover.hintAllocation, WordHint.view, Machine.view_memory,
      ← read_memoryView, bind_map, ← requireWord_eq]
    apply congrArg (fun f => machine.memory.read (frame + sizeCell) >>= f)
    funext value
    apply congrArg (fun f => requireWord value >>= f)
    funext word
    rw [lookup_reference_eq memoryLog hf bound book built]
    dsimp only [Machine.view, memoryView]
    cases (Addresses.build memoryLog).lookup word.toField <;> rfl
  | allocFrames pointer size endCell startInverse tail =>
    simp only [hintAllocation, Prover.hintAllocation, WordHint.view, Machine.view_memory,
      ← read_memoryView, bind_map, ← requireWord_eq]
    apply congrArg (fun f => machine.memory.read (frame + endCell) >>= f)
    funext value
    apply congrArg (fun f => requireWord value >>= f)
    funext word
    rw [lookup_reference_eq memoryLog hf bound book built, Word.toField_mulMasked]
    dsimp only [Machine.view, memoryView]
    cases (Addresses.build memoryLog).lookup (word.toField * startInverse.toField) <;> rfl

/-- Native reservation and write-once pointer initialization have the exact reference result. -/
theorem allocateAt_eq (memoryLog : Nat) (hf : 24 * 2 ^ memoryLog < USize.size)
    (book : WordBook (2 ^ memoryLog)) (built : WordBook.build (2 ^ memoryLog) hf = .ok book)
    (frame pointer size : Nat) (machine : Machine (2 ^ memoryLog)) :
    (allocateAt book frame pointer size machine).map (Machine.view memoryLog) =
      Prover.allocateAt frame pointer size (machine.view memoryLog) := by
  have shape : (machine.view memoryLog).memory.cells.size = 2 ^ memoryLog := by
    simp only [Machine.view_memory, memoryView, WordMemory.view_size]
  have free : (machine.view memoryLog).nextFree = machine.nextFree := rfl
  by_cases hi : frame + pointer < 2 ^ memoryLog
  · have hs : frame + pointer < (machine.view memoryLog).memory.cells.size := by rwa [shape]
    have inspected : (machine.memory.peek (frame + pointer)).isNone =
        ((machine.view memoryLog).memory.cells[frame + pointer]'hs).value.isNone :=
      peek_none memoryLog machine.memory (frame + pointer) hi
    simp only [allocateAt, Prover.allocateAt, show ¬ frame + pointer ≥ 2 ^ memoryLog by omega,
      ↓reduceIte, Array.getElem?_eq_getElem hs, ← inspected, shape, free]
    by_cases missing : (machine.memory.peek (frame + pointer)).isNone = true
    · simp only [missing, ↓reduceIte]
      by_cases room : machine.nextFree + size ≥ 2 ^ memoryLog
      · simp only [room, ↓reduceIte]; rfl
      · simp only [room, ↓reduceIte, map_bind, Machine.view_memory, ← base_eq,
          ← WordBook.power_build _ hf book built, ← write_memoryView, bind_map]
        apply congrArg (fun f => machine.memory.write (frame + pointer)
          (base (book.power machine.nextFree)) >>= f)
        funext memory
        rfl
    · simp only [missing]; rfl
  · have hs : (machine.view memoryLog).memory.cells.size ≤ frame + pointer := by rw [shape]; omega
    simp only [allocateAt, Prover.allocateAt, show frame + pointer ≥ 2 ^ memoryLog by omega,
      ↓reduceIte, Array.getElem?_eq_none hs]
    rfl

/-- Each decoded hint preserves the full machine interpretation and every rejection reason. -/
theorem applyHintAt_eq (memoryLog : Nat) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1) (book : WordBook (2 ^ memoryLog))
    (built : WordBook.build (2 ^ memoryLog) hf = .ok book)
    (frame : Nat) (hint : WordHint) (machine : Machine (2 ^ memoryLog)) :
    (applyHintAt book frame hint machine).map (Machine.view memoryLog) =
      Prover.applyHintAt frame hint.view (machine.view memoryLog) := by
  simp only [applyHintAt, Prover.applyHintAt, ← hintAllocation_eq memoryLog hf bound book built, map_bind]
  apply congrArg (fun f => hintAllocation book frame hint machine >>= f)
  funext allocation
  cases allocation with
  | none => rfl
  | some pair => exact allocateAt_eq memoryLog hf book built frame pair.1 pair.2 machine

/-- A sequence of allocation hints preserves its interpreted machine and first failure. -/
theorem hintForIn_eq (memoryLog : Nat) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1) (book : WordBook (2 ^ memoryLog))
    (built : WordBook.build (2 ^ memoryLog) hf = .ok book)
    (frame : Nat) (hints : List WordHint) (machine : Machine (2 ^ memoryLog)) :
    (forIn hints machine (fun hint m => do
      pure (ForInStep.yield (← applyHintAt book frame hint m)))).map (Machine.view memoryLog) =
    forIn (hints.map WordHint.view) (machine.view memoryLog) (fun hint m => do
      pure (ForInStep.yield (← Prover.applyHintAt frame hint m))) := by
  induction hints generalizing machine with
  | nil => rfl
  | cons hint hints ih =>
    rw [List.map_cons, List.forIn_cons, List.forIn_cons]
    have hs := applyHintAt_eq memoryLog hf bound book built frame hint machine
    cases result : applyHintAt book frame hint machine with
    | error error =>
      simp only [result, map_error] at hs
      rw [← hs]
      rfl
    | ok next =>
      simp only [result, map_ok] at hs
      rw [← hs]
      simpa only [pure, Except.pure, bind, Except.bind] using ih next

/-- Allocation schedules with a checked frame have exactly the reference result. -/
theorem applyHints_eq (memoryLog : Nat) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1) (book : WordBook (2 ^ memoryLog))
    (built : WordBook.build (2 ^ memoryLog) hf = .ok book)
    (frame : Nat) (hints : List WordHint) (machine : Machine (2 ^ memoryLog))
    (found : book.lookup machine.fp = some frame) :
    (applyHints book frame hints machine).map (Machine.view memoryLog) =
      Prover.applyHints (hints.map WordHint.view) (machine.view memoryLog) := by
  have allocated := (WordBook.lookup_sound book machine.fp frame found).1
  have lookup := found
  rw [lookup_reference_eq memoryLog hf bound book built] at lookup
  obtain ⟨index, reference, equal⟩ := Option.map_eq_some_iff.mp lookup
  simp only [applyHints, show ¬ frame ≥ 2 ^ memoryLog by omega, ↓reduceIte,
    Prover.applyHints, Machine.view_regs, Registers.view_fp]
  dsimp only [Machine.view]
  rw [reference]
  subst frame
  have result := hintForIn_eq memoryLog hf bound book built index.val hints machine
  simpa only [bind_pure, Machine.view] using result

/-- A successful reservation changes neither scalar control register. -/
theorem allocateAt_registers (book : WordBook n) (frame pointer size : Nat) (machine next : Machine n)
    (success : allocateAt book frame pointer size machine = .ok next) :
    next.pc = machine.pc ∧ next.fp = machine.fp := by
  dsimp only [allocateAt] at success
  split at success
  · cases success
  · split at success
    · split at success
      · cases success
      · cases written : machine.memory.write (frame + pointer) (base (book.power machine.nextFree)) with
        | error error => simp only [written, bind, Except.bind] at success; cases success
        | ok memory =>
          simp only [written, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at success
          cases success
          exact ⟨rfl, rfl⟩
    · cases success; exact ⟨rfl, rfl⟩

/-- One successful hint preserves both scalar control registers. -/
theorem applyHintAt_registers (book : WordBook n) (frame : Nat) (hint : WordHint)
    (machine next : Machine n) (success : applyHintAt book frame hint machine = .ok next) :
    next.pc = machine.pc ∧ next.fp = machine.fp := by
  unfold applyHintAt at success
  cases allocated : hintAllocation book frame hint machine with
  | error error => simp only [allocated, bind, Except.bind] at success; cases success
  | ok allocation =>
    simp only [allocated, bind, Except.bind] at success
    cases allocation with
    | none => cases success; exact ⟨rfl, rfl⟩
    | some pair => exact allocateAt_registers book frame pair.1 pair.2 machine next success

/-- A successful allocation loop preserves both scalar control registers. -/
theorem hintForIn_registers (book : WordBook n) (frame : Nat) (hints : List WordHint)
    (machine next : Machine n) (success :
      forIn hints machine (fun hint m => do
        pure (ForInStep.yield (← applyHintAt book frame hint m))) = .ok next) :
    next.pc = machine.pc ∧ next.fp = machine.fp := by
  induction hints generalizing machine with
  | nil => cases success; exact ⟨rfl, rfl⟩
  | cons hint hints ih =>
    rw [List.forIn_cons] at success
    cases step : applyHintAt book frame hint machine with
    | error error => simp only [step, bind, Except.bind] at success; cases success
    | ok middle =>
      have first := applyHintAt_registers book frame hint machine middle step
      simp only [step, bind, Except.bind] at success
      have rest := ih middle success
      exact ⟨rest.1.trans first.1, rest.2.trans first.2⟩

/-- A successful allocation schedule preserves both scalar control registers. -/
theorem applyHints_registers (book : WordBook n) (frame : Nat) (hints : List WordHint)
    (machine next : Machine n) (success : applyHints book frame hints machine = .ok next) :
    next.pc = machine.pc ∧ next.fp = machine.fp := by
  dsimp only [applyHints] at success
  split at success
  · cases success
  · exact hintForIn_registers book frame hints machine next (by
      simpa only [bind_pure] using success)

end LeanVmSecurity.Prover.Fast.Native
