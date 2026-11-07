/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.NativeExecutorRefinement

/-! Initialization and complete bounded native-executor refinement. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast.Native
open LeanVmSecurity.Field LeanVmSecurity.Semantics BF64

/-- Packed allocation with its canonical address interpretation is the reference empty memory. -/
theorem memoryView_empty (memoryLog : Nat) (hf : 8 * (3 * 2 ^ memoryLog) < USize.size)
    (addresses : Addresses) :
    memoryView memoryLog (WordMemory.empty addresses (2 ^ memoryLog) hf) = Memory.empty memoryLog := by
  simp only [memoryView, WordMemory.view_empty, Memory.empty]

/-- Initializing a decoded input word preserves both the stored field value and every write failure. -/
theorem write_ofField_memoryView (memoryLog : Nat) (memory : WordMemory n) (i : Nat) (value : E) :
    (memory.write i (.ofField value)).map (memoryView memoryLog) =
      (memoryView memoryLog memory).write i value := by
  rw [write_memoryView, WordExt3.toField_ofField]

/-- Native initialization and execution equal the specification for every representable memory allocation. -/
theorem execute_eq (code : Executable) (input : PublicInput) (memoryLog fuel : Nat)
    (fits : 24 * 2 ^ memoryLog < USize.size) :
    (execute code input memoryLog fuel).map (Machine.view memoryLog) =
      Prover.execute code input memoryLog fuel := by
  by_cases admitted : (minLogMem ≤ memoryLog && memoryLog ≤ maxLogMem &&
      code.program.logSize ≤ memoryLog && 2 ≤ code.mainFrame && code.mainFrame < 2 ^ memoryLog) = true
  · have domain := admitted
    simp only [Bool.and_eq_true, decide_eq_true_eq] at domain
    obtain ⟨⟨⟨⟨_, maxBound⟩, programBound⟩, _⟩, _⟩ := domain
    have exponentBound : 2 ^ memoryLog < 2 ^ 64 - 1 := by
      have small : 2 ^ memoryLog ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) maxBound
      omega
    obtain ⟨book, built⟩ := WordBook.build_total (2 ^ memoryLog) fits (by omega)
    have packedFits : 8 * (3 * 2 ^ memoryLog) < USize.size := by omega
    simp only [execute, Prover.execute, admitted, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      dite_eq_left packedFits, built, ok_bind]
    rw [← memoryView_empty memoryLog packedFits ⟨memoryLog, {}⟩,
      ← write_ofField_memoryView memoryLog _ 0 input.word0]
    simp only [map_bind, bind_map]
    apply congrArg (fun f => (WordMemory.empty ⟨memoryLog, {}⟩ (2 ^ memoryLog) packedFits).write
      0 (.ofField input.word0) >>= f)
    funext first
    rw [← write_ofField_memoryView memoryLog first 1 input.word1]
    simp only [bind_map]
    apply congrArg (fun f => first.write 1 (.ofField input.word1) >>= f)
    funext memory
    have final : (Registers.mk (book.power (2 ^ code.program.logSize - 1)) ⟨1⟩).view =
        Regs.final code.program := by
      simp only [Registers.view, WordBook.power_build _ fits book built, Regs.final]
      rfl
    have refined := runTo_eq memoryLog fits exponentBound book built code
      (Nat.pow_le_pow_right (by decide) programBound) _ final fuel
      ⟨book, memory, ⟨1⟩, ⟨1⟩, Array.replicate (2 ^ code.program.logSize) 0, #[], code.mainFrame⟩
    have one : (Word.mk 1).toField = (1 : K) := Word.toField_ofField 1
    simpa only [one, WordCode.instructions_size, Machine.view, memoryView, Regs.initial,
      Array.map_empty] using refined
  · have rejected : (minLogMem ≤ memoryLog && memoryLog ≤ maxLogMem &&
        code.program.logSize ≤ memoryLog && 2 ≤ code.mainFrame && code.mainFrame < 2 ^ memoryLog) = false :=
      Bool.eq_false_iff.mpr admitted
    simp only [execute, Prover.execute, rejected, Bool.not_false, ↓reduceIte]
    rfl

end LeanVmSecurity.Prover.Fast.Native
