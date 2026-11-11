/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractCalls
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.MemoryRange

/-! Complete bounded-memory ranges export the same exact callee continuation contract as compositional traces. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.MemoryContract
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Complete bounded range acceptance proves every source assertion, ABI result and exact saved-caller continuation. -/
theorem sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contract : ContractCalls.Contract)
    (certificate : MemoryRange.Certificate) (noPost : contract.postconditions = [])
    (checked : MemoryRange.validateAt ast raw contract.home contract.map certificate = true) :
    ContractCalls.Correct ast raw contract := by
  intro κ image memoryBound initialized steps fp pc caller env represented valid baseValid savedPc savedFp execution
  obtain ⟨actual, output, source, tuple, transfers, widthX, widthY⟩ :=
    MemoryRange.checkAt_sound ast raw contract.home contract.map certificate checked image memoryBound steps fp execution env represented
  simp only [MemoryRange.validateAt, Bool.and_eq_true] at checked
  have size : (Range.linearCode raw contract.home).length + 1 = contract.home.size := by
    simpa only [beq_iff_eq] using checked.1.1.1.1.2
  obtain ⟨before, fetched⟩ := checkInterval_sound (Range.program raw) contract.home.entry
    (Range.linearCode raw contract.home) checked.1.1.1.2
  have instructionValid := prefixEquations_sound (Range.program raw) image (Range.linearCode raw contract.home)
    contract.home.entry steps fp before fetched execution
  have equations := addressClosure_sound _ image.read fp instructionValid
  obtain ⟨value, hc, hone⟩ := checkTermEq_sound _ (.local (gpow certificate.condition)) (.constant 1)
    certificate.conditionProof image.read fp equations checked.1.2
  cases hone
  have finalJump := Range.checkReturn_sound raw contract.home certificate.condition checked.1.1.2
  obtain ⟨rest, count, _, suffix⟩ := linearPrefix_split (Range.program raw) image (Range.linearCode raw contract.home)
    contract.home.entry steps fp before fetched execution
  have index : contract.home.entry + (Range.linearCode raw contract.home).length =
      contract.home.entry + contract.home.size - 1 := by omega
  have finalFetch := Range.fetch_raw raw (contract.home.entry + contract.home.size - 1) (.jump certificate.condition 0 1)
    (by change _ < 2 ^ 19 - 1 at before; omega) finalJump
  rw [← index] at finalFetch
  change (Range.program raw).fetch (gpow (contract.home.entry + (Range.linearCode raw contract.home).length)) =
    some (.jump (gpow certificate.condition) (gpow 0) (gpow 1)) at finalFetch
  obtain ⟨remaining, restCount, continuation⟩ := jump_split (Range.program raw) image
    (gpow (contract.home.entry + (Range.linearCode raw contract.home).length)) fp rest (gpow certificate.condition)
    (gpow 0) (gpow 1) pc caller (beforeSentinel (Range.program raw) _ fp before) finalFetch hc
    (by simpa only [pow_zero, mul_one] using savedPc)
    (by simpa only [pow_one] using savedFp) suffix
  exact ⟨actual, output, remaining, Or.inl source, tuple, transfers, widthX, widthY, by omega, continuation,
    by rw [noPost]; intro equation member; cases member⟩

end LeanVmSecurity.Recursion.Translation.Dsl.MemoryContract
