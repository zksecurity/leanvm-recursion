/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.NativeRowRefinement

/-! Operand-index invariants retained by successful native instruction records. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast.Native
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization BF64

attribute [local irreducible] WordMemory.peek WordMemory.read WordMemory.write WordMemory.equate
  product inverse base

/-- A successful bind has a successful intermediate value and continuation. -/
theorem bind_ok_exists {α β : Type} (action : Except Error α) (next : α → Except Error β)
    (result : β) (success : action >>= next = .ok result) :
    ∃ value, action = .ok value ∧ next value = .ok result := by
  cases action with
  | error error => cases success
  | ok value => exact ⟨value, rfl, success⟩

/-- Successful resolution records exactly the address-book lookup. -/
theorem resolve_ok_lookup (book : WordBook n) (address : Word) (index : Nat)
    (success : resolve book address = .ok index) : book.lookup address = some index := by
  unfold resolve at success
  split at success
  · cases success; assumption
  · cases success

/-- Two initialized arithmetic inputs, including the unique-unknown multiplicand rule. -/
def arithmeticValues (memory : WordMemory n) (isXor : Bool) (ia ib ic : Nat) :
    Except Error (WordExt3 × WordExt3 × WordMemory n) := do
  match memory.peek ia, memory.peek ib with
  | some va, some vb => pure (va, vb, memory)
  | some known, none => do
    if isXor then throw .uninitialized
    let result ← memory.read ic
    if known = base ⟨0⟩ then throw .zeroDivisor
    let missing := product result (inverse known)
    let memory ← memory.write ib missing
    pure (known, missing, memory)
  | none, some known => do
    if isXor then throw .uninitialized
    let result ← memory.read ic
    if known = base ⟨0⟩ then throw .zeroDivisor
    let missing := product result (inverse known)
    let memory ← memory.write ia missing
    pure (missing, known, memory)
  | none, none => throw .uninitialized

/-- Arithmetic dispatch factors through input resolution without changing its result or errors. -/
theorem performArithmetic_values (book : WordBook n) (memory : WordMemory n) (r : Registers)
    (isXor : Bool) (a b c : Word) :
    performArithmetic book memory r none isXor a b c = (do
      let ia ← resolve book (addressProduct r.fp a)
      let ib ← resolve book (addressProduct r.fp b)
      let ic ← resolve book (addressProduct r.fp c)
      let (va, vb, memory) ← arithmeticValues memory isXor ia ib ic
      let memory ← memory.write ic (if isXor then WordExt3.add va vb else product va vb)
      pure (memory, #[ia, ib, ic], ⟨⟨Word.xtime r.pc.val⟩, r.fp⟩)) := by
  simp only [performArithmetic, pure_bind]
  apply bind_congr_ok
  intro ia _
  apply bind_congr_ok
  intro ib _
  apply bind_congr_ok
  intro ic _
  simp only [List.getElem!_toArray, List.getElem!_cons_zero, List.getElem!_cons_succ]
  cases ha : memory.peek ia <;> cases hb : memory.peek ib <;> cases isXor <;>
    simp only [arithmeticValues, ha, hb, Bool.false_eq_true, ↓reduceIte, throw_eq_error,
      pure_bind, bind_assoc] <;> try rfl
  all_goals
    apply bind_congr_ok
    intro value _
    split <;> simp_all only [bind_assoc, pure_bind]

/-- Arithmetic instructions retain all three resolved operand indices on success. -/
theorem arithmetic_cells (book : WordBook n) (memory : WordMemory n) (r : Registers)
    (isXor : Bool) (a b c : Word) (result : WordMemory n × Array Nat × Registers)
    (success : performArithmetic book memory r none isXor a b c = .ok result) :
    ∃ ia ib ic, result.2.1 = #[ia, ib, ic] ∧
      book.lookup (addressProduct r.fp a) = some ia ∧
      book.lookup (addressProduct r.fp b) = some ib ∧
      book.lookup (addressProduct r.fp c) = some ic := by
  rw [performArithmetic_values] at success
  obtain ⟨ia, ha, success⟩ := bind_ok_exists _ _ _ success
  obtain ⟨ib, hb, success⟩ := bind_ok_exists _ _ _ success
  obtain ⟨ic, hc, success⟩ := bind_ok_exists _ _ _ success
  obtain ⟨values, _, success⟩ := bind_ok_exists _ _ _ success
  rcases values with ⟨va, vb, memory⟩
  obtain ⟨next, _, success⟩ := bind_ok_exists _ _ _ success
  cases success
  exact ⟨ia, ib, ic, rfl, resolve_ok_lookup _ _ _ ha,
    resolve_ok_lookup _ _ _ hb, resolve_ok_lookup _ _ _ hc⟩

/-- A successful ordered resolution relates every address to its recorded index. -/
theorem resolveList_lookup (book : WordBook n) (addresses : List Word) (cells : List Nat)
    (success : addresses.mapM (resolve book) = .ok cells) :
    List.Forall₂ (fun address index => book.lookup address = some index) addresses cells := by
  induction addresses generalizing cells with
  | nil => cases success; exact .nil
  | cons address addresses ih =>
    rw [List.mapM_cons] at success
    obtain ⟨index, found, success⟩ := bind_ok_exists _ _ _ success
    obtain ⟨indices, resolved, success⟩ := bind_ok_exists _ _ _ success
    cases success
    exact .cons (resolve_ok_lookup _ _ _ found) (ih indices resolved)

/-- Successful array resolution retains its length and the exact lookup at every position. -/
theorem resolveAll_lookup (book : WordBook n) (addresses : Array Word) (cells : Array Nat)
    (success : resolveAll book addresses = .ok cells) :
    cells.size = addresses.size ∧ ∀ i (hi : i < addresses.size),
      book.lookup addresses[i] = some (cells[i]?.getD n) := by
  simp only [resolveAll, Array.mapM_eq_mapM_toList] at success
  cases resolved : addresses.toList.mapM (resolve book) with
  | error error => simp only [resolved, Functor.map, Except.map] at success; cases success
  | ok indices =>
    simp only [resolved, Functor.map, Except.map, Except.ok.injEq] at success
    subst cells
    have related := resolveList_lookup book addresses.toList indices resolved
    have length := related.length_eq
    refine ⟨by simpa only [List.size_toArray, Array.length_toList] using length.symm, ?_⟩
    intro i hi
    have hj : i < indices.length := by rw [← length, Array.length_toList]; exact hi
    have atIndex := related.get hi hj
    simpa only [List.get_eq_getElem, Array.getElem_toList, List.getElem?_toArray,
      List.getElem?_eq_getElem hj, Option.getD_some] using atIndex

/-- Every successful uncached instruction records the static indices used by final row expansion. -/
theorem perform_addressed (book : WordBook n) (memory : WordMemory n) (r : Registers)
    (instruction : WordInstr) (result : WordMemory n × Array Nat × Registers)
    (counts : Array Word) (bc : Word)
    (success : perform book memory r none instruction = .ok result) :
    (WordStep.mk r.pc r.fp instruction counts result.2.1 bc).Addressed book := by
  cases instruction with
  | xor a b c =>
    obtain ⟨ia, ib, ic, cells, ha, hb, _⟩ := arithmetic_cells book memory r true a b c result success
    simp only [WordStep.Addressed, cells, List.getElem?_toArray, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    exact ⟨ha, hb⟩
  | mulNative a b c =>
    obtain ⟨ia, ib, ic, cells, ha, hb, _⟩ := arithmetic_cells book memory r false a b c result success
    simp only [WordStep.Addressed, cells, List.getElem?_toArray, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    exact ⟨ha, hb⟩
  | setConstant offset value => trivial
  | deref a b c mode =>
    simp only [perform] at success
    obtain ⟨ia, ha, success⟩ := bind_ok_exists _ _ _ success
    obtain ⟨value, _, success⟩ := bind_ok_exists _ _ _ success
    obtain ⟨pointer, _, success⟩ := bind_ok_exists _ _ _ success
    obtain ⟨ib, _, success⟩ := bind_ok_exists _ _ _ success
    obtain ⟨ic, hc, success⟩ := bind_ok_exists _ _ _ success
    have cells : result.2.1 = #[ia, ib, ic] := by
      cases mode <;> obtain ⟨next, _, success⟩ := bind_ok_exists _ _ _ success <;> cases success <;> rfl
    simp only [WordStep.Addressed, cells, List.getElem?_toArray, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    exact ⟨resolve_ok_lookup _ _ _ ha, resolve_ok_lookup _ _ _ hc⟩
  | jump a b c =>
    simp only [perform] at success
    obtain ⟨cells, resolved, success⟩ := bind_ok_exists _ _ _ success
    obtain ⟨words, _, success⟩ := bind_ok_exists _ _ _ success
    obtain ⟨values, _, success⟩ := bind_ok_exists _ _ _ success
    cases success
    have found := (resolveAll_lookup book _ cells resolved).2
    exact ⟨found 0 (by change 0 < 3; decide), found 1 (by change 1 < 3; decide), found 2 (by change 2 < 3; decide)⟩
  | keccak om tail b8 cap out oddIn oddOut =>
    simp only [perform] at success
    obtain ⟨inputs, resolved, success⟩ := bind_ok_exists _ _ _ success
    obtain ⟨words, _, success⟩ := bind_ok_exists _ _ _ success
    split at success
    · cases success
    obtain ⟨outputs, _, success⟩ := bind_ok_exists _ _ _ success
    obtain ⟨next, _, success⟩ := bind_ok_exists _ _ _ success
    cases success
    have found := resolveAll_lookup book _ inputs resolved
    intro c
    simpa only [Array.getElem?_append_left (by rw [found.1, Array.size_ofFn]; exact c.isLt)] using
      found.2 c.val (by simp only [Array.size_ofFn]; exact c.isLt)

/-- Reservation hints retain the chronological instruction trace. -/
theorem allocateAt_steps (book : WordBook n) (frame pointer size : Nat) (machine next : Machine n)
    (success : allocateAt book frame pointer size machine = .ok next) : next.steps = machine.steps := by
  dsimp only [allocateAt] at success
  split at success
  · cases success
  · split at success
    · split at success
      · cases success
      · obtain ⟨memory, _, success⟩ := bind_ok_exists _ _ _ success
        cases success
        rfl
    · cases success; rfl

/-- One successful advice item retains every existing instruction record. -/
theorem applyHintAt_steps (book : WordBook n) (frame : Nat) (hint : WordHint)
    (machine next : Machine n) (success : applyHintAt book frame hint machine = .ok next) :
    next.steps = machine.steps := by
  unfold applyHintAt at success
  obtain ⟨allocation, _, success⟩ := bind_ok_exists _ _ _ success
  cases allocation with
  | none => cases success; rfl
  | some pair => exact allocateAt_steps book frame pair.1 pair.2 machine next success

/-- An entire successful allocation schedule retains the chronological instruction trace. -/
theorem hintForIn_steps (book : WordBook n) (frame : Nat) (hints : List WordHint)
    (machine next : Machine n) (success :
      forIn hints machine (fun hint m => do
        pure (ForInStep.yield (← applyHintAt book frame hint m))) = .ok next) :
    next.steps = machine.steps := by
  induction hints generalizing machine with
  | nil => cases success; rfl
  | cons hint hints ih =>
    rw [List.forIn_cons] at success
    cases first : applyHintAt book frame hint machine with
    | error error => simp only [first, bind, Except.bind] at success; cases success
    | ok middle =>
      simp only [first, bind, Except.bind] at success
      exact (ih middle success).trans (applyHintAt_steps book frame hint machine middle first)

/-- Scheduled allocation hints preserve all previously emitted records. -/
theorem applyHints_steps (book : WordBook n) (frame : Nat) (hints : List WordHint)
    (machine next : Machine n) (success : applyHints book frame hints machine = .ok next) :
    next.steps = machine.steps := by
  dsimp only [applyHints] at success
  split at success
  · cases success
  · exact hintForIn_steps book frame hints machine next (by simpa only [bind_pure] using success)

/-- A successful advice schedule certifies its retained frame index is in range. -/
theorem applyHints_frame_bound (book : WordBook n) (frame : Nat) (hints : List WordHint)
    (machine next : Machine n) (success : applyHints book frame hints machine = .ok next) : frame < n := by
  by_contra outside
  simp only [applyHints, show frame ≥ n by omega, ↓reduceIte, throw_eq_error] at success
  cases success

/-- All records of a trace have checked static operand indices in the same address book. -/
def Machine.Addressed (book : WordBook n) (machine : Machine n) : Prop :=
  ∀ step ∈ machine.steps, step.Addressed book

/-- Decoded dispatch appends a record with valid static inputs and preserves all earlier records. -/
theorem advance_addressed (hf : 24 * n < USize.size) (bound : n ≤ 2 ^ 64 - 1)
    (book : WordBook n) (built : WordBook.build n hf = .ok book) (code : Executable)
    (pc frame : Nat) (machine next : Machine n)
    (frameCorrect : frame = (book.lookup machine.fp).getD n)
    (previous : machine.Addressed book)
    (success : advance book (WordCode.decode code book) pc frame machine = .ok next) :
    next.Addressed book := by
  have hpc := advance_pc_bound book (WordCode.decode code book) pc frame machine next success
  have sourceBound : pc < 2 ^ code.program.logSize := by simpa only [WordCode.instructions_size] using hpc
  simp only [advance, hpc, ↓reduceDIte] at success
  obtain ⟨hinted, hints, success⟩ := bind_ok_exists _ _ _ success
  have registers := applyHints_registers book frame _ machine hinted hints
  have retained := applyHints_steps book frame _ machine hinted hints
  have frameBound := applyHints_frame_bound book frame _ machine hinted hints
  have frameFound := lookup_of_getD_lt book machine.fp frame frameCorrect frameBound
  have cached : (do
      let operands ← (WordCode.decode code book).operands[pc]?.join
      let cells := operands.map (frame + ·)
      if cells.all (fun i => decide (i < n)) then some cells else none) =
      shiftedOperands n frame (preparedOperands book
        ((WordCode.decode code book).instructions[pc]'hpc)) := by
    rw [preparedOperands_decode code book ⟨pc, sourceBound⟩]
    rfl
  rw [cached] at success
  obtain ⟨result, performed, success⟩ := bind_ok_exists _ _ _ success
  rw [perform_prepared_cache hf bound book built hinted.memory ⟨hinted.pc, hinted.fp⟩ frame
    (by simpa only [registers.2] using frameFound)] at performed
  obtain ⟨bumped, _, success⟩ := bind_ok_exists _ _ _ success
  rcases bumped with ⟨counts, memory⟩
  cases counted : hinted.bytecodeCounts[pc]? with
  | none => simp only [counted] at success; cases success
  | some count =>
    simp only [counted, pure, Except.pure, Except.ok.injEq] at success
    subst next
    intro step member
    simp only [Array.mem_push] at member
    rcases member with old | rfl
    · exact previous step (by rwa [← retained])
    · exact perform_addressed book hinted.memory ⟨hinted.pc, hinted.fp⟩ _ result counts (book.power count) performed

/-- Successful bounded loops retain the shared book and valid operand indices for every emitted record. -/
theorem loop_addressed (hf : 24 * n < USize.size) (bound : n < 2 ^ 64 - 1)
    (book : WordBook n) (built : WordBook.build n hf = .ok book) (code : Executable)
    (codeBound : 2 ^ code.program.logSize ≤ n) (target : Registers) (fuel : Nat)
    (machine result : Machine n) (pcIndex frame : Nat)
    (pcCorrect : pcIndex = (book.lookup machine.pc).getD n)
    (frameCorrect : frame = (book.lookup machine.fp).getD n)
    (previous : machine.Addressed book)
    (success : loop book (WordCode.decode code book) target.pc.val target.fp.val fuel
      machine.memory machine.pc.val machine.fp.val pcIndex frame
      machine.bytecodeCounts machine.steps machine.nextFree = .ok result) :
    result.book = book ∧ result.Addressed book := by
  induction fuel generalizing machine pcIndex frame with
  | zero =>
    simp only [loop] at success
    split at success
    · cases success; exact ⟨rfl, previous⟩
    · cases success
  | succ fuel ih =>
    simp only [loop] at success
    split at success
    · cases success; exact ⟨rfl, previous⟩
    · let current : Machine n := ⟨book, machine.memory, machine.pc, machine.fp,
        machine.bytecodeCounts, machine.steps, machine.nextFree⟩
      obtain ⟨next, advanced, success⟩ := bind_ok_exists _ _ _ success
      have inside := advance_pc_bound book (WordCode.decode code book) pcIndex frame current next advanced
      rw [WordCode.instructions_size] at inside
      have found := lookup_of_getD_lt book machine.pc pcIndex pcCorrect (inside.trans_le codeBound)
      have addressed := advance_addressed hf bound.le book built code pcIndex frame current next
        frameCorrect previous advanced
      exact ih next _ _ (updated_pc_eq n hf bound book built machine.pc next.pc pcIndex found)
        (updated_frame_eq book machine.fp next.fp frame frameCorrect) addressed success

/-- Native execution emits only correctly indexed records and retains its constructed address book. -/
theorem execute_addressed (code : Executable) (input : PublicInput) (memoryLog fuel : Nat)
    (fits : 24 * 2 ^ memoryLog < USize.size) (result : Machine (2 ^ memoryLog))
    (success : execute code input memoryLog fuel = .ok result) :
    WordBook.build (2 ^ memoryLog) fits = .ok result.book ∧ result.Addressed result.book := by
  by_cases admitted : (minLogMem ≤ memoryLog && memoryLog ≤ maxLogMem &&
      code.program.logSize ≤ memoryLog && 2 ≤ code.mainFrame && code.mainFrame < 2 ^ memoryLog) = true
  · have domain := admitted
    simp only [Bool.and_eq_true, decide_eq_true_eq] at domain
    obtain ⟨⟨⟨⟨_, cap⟩, programBound⟩, _⟩, _⟩ := domain
    have exponentBound : 2 ^ memoryLog < 2 ^ 64 - 1 := by
      have small : 2 ^ memoryLog ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) cap
      omega
    obtain ⟨book, built⟩ := WordBook.build_total (2 ^ memoryLog) fits (by omega)
    have packedFits : 8 * (3 * 2 ^ memoryLog) < USize.size := by omega
    simp only [execute, admitted, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      dite_eq_left packedFits, built, ok_bind] at success
    obtain ⟨first, _, success⟩ := bind_ok_exists _ _ _ success
    obtain ⟨memory, _, success⟩ := bind_ok_exists _ _ _ success
    have valid := loop_addressed fits exponentBound book built code
      (Nat.pow_le_pow_right (by decide) programBound)
      ⟨book.power (2 ^ code.program.logSize - 1), ⟨1⟩⟩ fuel
      ⟨book, memory, ⟨1⟩, ⟨1⟩, Array.replicate (WordCode.decode code book).instructions.size 0,
        #[], code.mainFrame⟩ result _ _ rfl rfl (by intro step member; exact (Array.not_mem_empty step member).elim) success
    rw [valid.1]
    exact ⟨built, valid.2⟩
  · have rejected : (minLogMem ≤ memoryLog && memoryLog ≤ maxLogMem &&
        code.program.logSize ≤ memoryLog && 2 ≤ code.mainFrame && code.mainFrame < 2 ^ memoryLog) = false :=
      Bool.eq_false_iff.mpr admitted
    simp only [execute, rejected, Bool.not_false, ↓reduceIte, throw_eq_error] at success
    cases success

/-- A successful executor run satisfies the exact public shape guard. -/
theorem execute_admitted (code : Executable) (input : PublicInput) (memoryLog fuel : Nat)
    (result : Machine (2 ^ memoryLog)) (success : execute code input memoryLog fuel = .ok result) :
    (minLogMem ≤ memoryLog && memoryLog ≤ maxLogMem && code.program.logSize ≤ memoryLog &&
      2 ≤ code.mainFrame && code.mainFrame < 2 ^ memoryLog) = true := by
  by_contra rejected
  have denied := Bool.eq_false_iff.mpr rejected
  simp only [execute, denied, Bool.not_false, ↓reduceIte, throw_eq_error] at success
  cases success

/-- Every record actually generated by the native executor expands to its full specification row. -/
theorem execute_row_eq (code : Executable) (input : PublicInput) (memoryLog fuel : Nat)
    (fits : 24 * 2 ^ memoryLog < USize.size) (result : Machine (2 ^ memoryLog))
    (success : execute code input memoryLog fuel = .ok result)
    (step : WordStep) (member : step ∈ result.steps) :
    (row result step).map Word.toField =
      Prover.Step.row (memoryView memoryLog result.memory) step.view := by
  obtain ⟨built, addressed⟩ := execute_addressed code input memoryLog fuel fits result success
  have admitted := execute_admitted code input memoryLog fuel result success
  simp only [Bool.and_eq_true, decide_eq_true_eq] at admitted
  have bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1 := by
    have small : 2 ^ memoryLog ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) admitted.1.1.1.2
    omega
  exact row_eq memoryLog fits bound result.book built result step (addressed step member)

end LeanVmSecurity.Prover.Fast.Native
