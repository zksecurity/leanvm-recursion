/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.NativeHintRefinement

/-! Simulation of decoded dispatch and the scalar-register execution loop. -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace LeanVmSecurity.Prover.Fast.Native
open LeanVmSecurity.Field LeanVmSecurity.Semantics BF64

/-- Reading decoded advice as an optional array entry retains its scheduled order. -/
theorem hints_getD_decode (code : Executable) (book : WordBook n)
    (i : Fin (2 ^ code.program.logSize)) :
    (((WordCode.decode code book).hints[i.val]?).getD []).map WordHint.view = code.hints i := by
  simp only [WordCode.decode, Array.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some,
    List.map_map, Function.comp_def, WordHint.view_decode]
  exact List.map_id _

/-- Decoded dispatch with checked retained indices has the exact reference machine result. -/
theorem advance_found_eq (memoryLog : Nat) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1) (book : WordBook (2 ^ memoryLog))
    (built : WordBook.build (2 ^ memoryLog) hf = .ok book)
    (code : Executable) (machine : Machine (2 ^ memoryLog)) (pc frame : Nat)
    (pcFound : book.lookup machine.pc = some pc) (frameFound : book.lookup machine.fp = some frame) :
    (advance book (WordCode.decode code book) pc frame machine).map (Machine.view memoryLog) =
      Prover.advance code (machine.view memoryLog) := by
  have reference := pcFound
  rw [lookup_reference_eq memoryLog hf bound book built] at reference
  obtain ⟨index, pcReference, equal⟩ := Option.map_eq_some_iff.mp reference
  subst pc
  have refPC : (machine.view memoryLog).memory.addresses.lookup (machine.view memoryLog).regs.pc = some index := by
    simpa only [Machine.view] using pcReference
  simp only [advance, Prover.advance, refPC, WordCode.instructions_size]
  by_cases hi : index.val < 2 ^ code.program.logSize
  · simp only [hi, ↓reduceDIte]
    rw [← hints_getD_decode code book ⟨index.val, hi⟩,
      ← applyHints_eq memoryLog hf bound book built frame _ machine frameFound]
    simp only [map_bind, bind_map]
    cases hintedResult : applyHints book frame
        ((WordCode.decode code book).hints[index.val]?.getD []) machine with
    | error error => rfl
    | ok hinted =>
      simp only [ok_bind]
      have control := applyHints_registers book frame _ machine hinted hintedResult
      have cached : (do
          let operands ← (WordCode.decode code book).operands[index.val]?.join
          let cells := operands.map (frame + ·)
          if cells.all (fun i => decide (i < 2 ^ memoryLog)) then some cells else none) =
          shiftedOperands (2 ^ memoryLog) frame (preparedOperands book
            ((WordCode.decode code book).instructions[index.val]'(by simpa only [WordCode.instructions_size] using hi))) := by
        rw [preparedOperands_decode code book ⟨index.val, hi⟩]
        rfl
      rw [cached]
      have dispatch := perform_cached_eq memoryLog hf bound book built hinted.memory
        ⟨hinted.pc, hinted.fp⟩ frame (by simpa only [control.2] using frameFound)
        ((WordCode.decode code book).instructions[index.val]'(by simpa only [WordCode.instructions_size] using hi))
      rw [WordCode.instruction_decode code book ⟨index.val, hi⟩] at dispatch
      simp only [Machine.view_memory, Machine.view_regs]
      rw [← dispatch]
      simp only [bind_map]
      apply congrArg (fun f => perform book hinted.memory ⟨hinted.pc, hinted.fp⟩
        (shiftedOperands (2 ^ memoryLog) frame (preparedOperands book
          ((WordCode.decode code book).instructions[index.val]'(by simpa only [WordCode.instructions_size] using hi))))
        ((WordCode.decode code book).instructions[index.val]'(by simpa only [WordCode.instructions_size] using hi)) >>= f)
      funext result
      simp only [resultView]
      rw [← bumpAll_memoryView memoryLog book (WordBook.build_correct _ hf book built)]
      simp only [bind_map]
      apply congrArg (fun f => bumpAll book result.1 result.2.1 >>= f)
      funext bumped
      simp only [Machine.view]
      cases hinted.bytecodeCounts[index.val]? with
      | none => rfl
      | some count =>
        simp only [pure, Except.pure, map_ok, Machine.view, Array.map_push, WordStep.view,
          WordBook.power_build _ hf book built, WordCode.instruction_decode code book ⟨index.val, hi⟩]
        rfl
  · simp only [hi, ↓reduceDIte]
    rfl

/-- The missing-lookup sentinel agrees with both address books. -/
theorem lookup_none_reference (memoryLog : Nat) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1) (book : WordBook (2 ^ memoryLog))
    (built : WordBook.build (2 ^ memoryLog) hf = .ok book) (word : Word)
    (missing : book.lookup word = none) :
    (Addresses.build memoryLog).lookup word.toField = none := by
  rw [lookup_reference_eq memoryLog hf bound book built] at missing
  exact Option.map_eq_none_iff.mp missing

/-- Indexed decoded dispatch preserves successful steps and every failed PC or frame lookup. -/
theorem advance_eq (memoryLog : Nat) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1) (book : WordBook (2 ^ memoryLog))
    (built : WordBook.build (2 ^ memoryLog) hf = .ok book)
    (code : Executable) (codeBound : 2 ^ code.program.logSize ≤ 2 ^ memoryLog)
    (machine : Machine (2 ^ memoryLog)) :
    (advance book (WordCode.decode code book)
      ((book.lookup machine.pc).getD (2 ^ memoryLog))
      ((book.lookup machine.fp).getD (2 ^ memoryLog)) machine).map (Machine.view memoryLog) =
      Prover.advance code (machine.view memoryLog) := by
  cases pcFound : book.lookup machine.pc with
  | none =>
    have missing := lookup_none_reference memoryLog hf bound book built machine.pc pcFound
    have refPC : (machine.view memoryLog).memory.addresses.lookup (machine.view memoryLog).regs.pc = none := by
      simpa only [Machine.view] using missing
    simp only [Option.getD_none, advance, WordCode.instructions_size,
      show ¬ 2 ^ memoryLog < 2 ^ code.program.logSize by omega, ↓reduceDIte, Prover.advance, refPC]
    rfl
  | some pc =>
    cases frameFound : book.lookup machine.fp with
    | some frame => exact advance_found_eq memoryLog hf bound book built code machine pc frame pcFound frameFound
    | none =>
      have missing := lookup_none_reference memoryLog hf bound book built machine.fp frameFound
      have reference := pcFound
      rw [lookup_reference_eq memoryLog hf bound book built] at reference
      obtain ⟨index, pcReference, equal⟩ := Option.map_eq_some_iff.mp reference
      subst pc
      have refPC : (machine.view memoryLog).memory.addresses.lookup (machine.view memoryLog).regs.pc = some index := by
        simpa only [Machine.view] using pcReference
      have refFP : (machine.view memoryLog).memory.addresses.lookup (machine.view memoryLog).regs.fp = none := by
        simpa only [Machine.view] using missing
      simp only [Option.getD_some, Option.getD_none, advance, WordCode.instructions_size,
        Prover.advance, refPC]
      split
      · simp only [applyHints, ge_iff_le, le_refl, ↓reduceIte, Prover.applyHints,
          refFP, throw_eq_error, bind, Except.bind, map_error]
      · rfl

/-- Successful decoded dispatch starts at an allocated bytecode slot. -/
theorem advance_pc_bound (book : WordBook n) (code : WordCode) (pc frame : Nat)
    (machine next : Machine n) (success : advance book code pc frame machine = .ok next) :
    pc < code.instructions.size := by
  by_contra outside
  simp only [advance, outside, ↓reduceDIte, throw_eq_error] at success
  cases success

/-- A retained successor index, including the missing sentinel, equals a fresh checked lookup. -/
theorem next_lookup_getD (n : Nat) (hf : 24 * n < USize.size) (bound : n < 2 ^ 64 - 1)
    (book : WordBook n) (built : WordBook.build n hf = .ok book)
    (pc : Word) (i : Nat) (found : book.lookup pc = some i) :
    (book.lookup ⟨Word.xtime pc.val⟩).getD n = i + 1 := by
  have hi := (WordBook.lookup_sound book pc i found).1
  by_cases inside : i + 1 < n
  · rw [next_lookup n hf bound.le book built pc i found inside]
    rfl
  · have endIndex : i + 1 = n := by omega
    have nextValue := next_index pc i (WordBook.lookup_build_sound n hf book built pc i found).2
    cases nextFound : book.lookup ⟨Word.xtime pc.val⟩ with
    | none => exact endIndex.symm
    | some j =>
      obtain ⟨hj, value⟩ := WordBook.lookup_build_sound n hf book built _ j nextFound
      have same : j = i + 1 := gpow_injOn (show j < 2 ^ 64 - 1 by omega)
        (show i + 1 < 2 ^ 64 - 1 by omega) (value.symm.trans nextValue)
      omega

/-- Scalar register comparisons are exactly the ISA register comparison. -/
theorem registers_eq_iff (a b : Registers) :
    a.view = b.view ↔ a.pc.val = b.pc.val ∧ a.fp.val = b.fp.val := by
  rcases a with ⟨⟨ap⟩, ⟨af⟩⟩
  rcases b with ⟨⟨bp⟩, ⟨bf⟩⟩
  simp only [Registers.view, Regs.mk.injEq, Word.toField_injective.eq_iff, Word.mk.injEq]

/-- An in-range retained index is the successful reverse lookup it represents. -/
theorem lookup_of_getD_lt (book : WordBook n) (word : Word) (index : Nat)
    (represented : index = (book.lookup word).getD n) (inside : index < n) :
    book.lookup word = some index := by
  cases found : book.lookup word with
  | none => simp only [found, Option.getD_none] at represented; omega
  | some j => simpa only [found, Option.getD_some] using congrArg some represented.symm

/-- Retaining the ordinary successor PC index is exactly a fresh checked lookup. -/
theorem updated_pc_eq (n : Nat) (hf : 24 * n < USize.size) (bound : n < 2 ^ 64 - 1)
    (book : WordBook n) (built : WordBook.build n hf = .ok book)
    (pc next : Word) (index : Nat) (found : book.lookup pc = some index) :
    (if next.val = Word.xtime pc.val then index + 1 else (book.lookup next).getD n) =
      (book.lookup next).getD n := by
  split
  · next equal =>
    have word : next = ⟨Word.xtime pc.val⟩ := by cases next; exact congrArg Word.mk equal
    rw [word, next_lookup_getD n hf bound book built pc index found]
  · rfl

/-- Retaining an unchanged frame index is exactly a fresh checked lookup. -/
theorem updated_frame_eq (book : WordBook n) (fp next : Word) (frame : Nat)
    (represented : frame = (book.lookup fp).getD n) :
    (if next.val = fp.val then frame else (book.lookup next).getD n) =
      (book.lookup next).getD n := by
  split
  · next equal =>
    have word : next = fp := by cases next; cases fp; exact congrArg Word.mk equal
    rw [word, represented]
  · rfl

/-- The scalar loop is exactly the reference bounded run, including early halts and errors. -/
theorem loop_eq (memoryLog : Nat) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog < 2 ^ 64 - 1) (book : WordBook (2 ^ memoryLog))
    (built : WordBook.build (2 ^ memoryLog) hf = .ok book)
    (code : Executable) (codeBound : 2 ^ code.program.logSize ≤ 2 ^ memoryLog)
    (target : Registers) (final : target.view = Regs.final code.program)
    (fuel : Nat) (machine : Machine (2 ^ memoryLog)) (pcIndex frame : Nat)
    (pcCorrect : pcIndex = (book.lookup machine.pc).getD (2 ^ memoryLog))
    (frameCorrect : frame = (book.lookup machine.fp).getD (2 ^ memoryLog)) :
    (loop book (WordCode.decode code book) target.pc.val target.fp.val fuel
      machine.memory machine.pc.val machine.fp.val pcIndex frame
      machine.bytecodeCounts machine.steps machine.nextFree).map (Machine.view memoryLog) =
      Prover.run code fuel (machine.view memoryLog) := by
  induction fuel generalizing machine pcIndex frame with
  | zero =>
    have halt : (machine.view memoryLog).regs = Regs.final code.program ↔
        machine.pc.val = target.pc.val ∧ machine.fp.val = target.fp.val := by
      rw [← final, Machine.view_regs, registers_eq_iff]
    simp only [loop, Prover.run, halt]
    split <;> rfl
  | succ fuel ih =>
    have halt : (machine.view memoryLog).regs = Regs.final code.program ↔
        machine.pc.val = target.pc.val ∧ machine.fp.val = target.fp.val := by
      rw [← final, Machine.view_regs, registers_eq_iff]
    simp only [loop, Prover.run, halt]
    split
    · rfl
    · let current : Machine (2 ^ memoryLog) := ⟨book, machine.memory, machine.pc, machine.fp,
        machine.bytecodeCounts, machine.steps, machine.nextFree⟩
      have dispatch := advance_eq memoryLog hf bound.le book built code codeBound current
      change (advance book (WordCode.decode code book) ((book.lookup machine.pc).getD (2 ^ memoryLog))
        ((book.lookup machine.fp).getD (2 ^ memoryLog)) current).map (Machine.view memoryLog) =
          Prover.advance code (machine.view memoryLog) at dispatch
      rw [← pcCorrect, ← frameCorrect] at dispatch
      rw [← dispatch]
      simp only [map_bind, bind_map]
      cases advanced : advance book (WordCode.decode code book) pcIndex frame current with
      | error error => rfl
      | ok next =>
        simp only [ok_bind]
        have inside := advance_pc_bound book (WordCode.decode code book) pcIndex frame current next advanced
        rw [WordCode.instructions_size] at inside
        have found := lookup_of_getD_lt book machine.pc pcIndex pcCorrect (inside.trans_le codeBound)
        exact ih next _ _ (updated_pc_eq _ hf bound book built machine.pc next.pc pcIndex found)
          (updated_frame_eq book machine.fp next.fp frame frameCorrect)

/-- Entering the scalar loop with freshly resolved indices preserves the reference bounded run. -/
theorem runTo_eq (memoryLog : Nat) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog < 2 ^ 64 - 1) (book : WordBook (2 ^ memoryLog))
    (built : WordBook.build (2 ^ memoryLog) hf = .ok book)
    (code : Executable) (codeBound : 2 ^ code.program.logSize ≤ 2 ^ memoryLog)
    (target : Registers) (final : target.view = Regs.final code.program)
    (fuel : Nat) (machine : Machine (2 ^ memoryLog)) :
    (runTo book (WordCode.decode code book) target fuel machine).map (Machine.view memoryLog) =
      Prover.run code fuel (machine.view memoryLog) :=
  loop_eq memoryLog hf bound book built code codeBound target final fuel machine _ _ rfl rfl

end LeanVmSecurity.Prover.Fast.Native
