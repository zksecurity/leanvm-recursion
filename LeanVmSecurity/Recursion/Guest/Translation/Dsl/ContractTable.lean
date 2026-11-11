/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Retrospective
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.MemoryContract

/-! Finite ordered contract tables discharge every referenced callee before checking its caller. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.ContractTable
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A complete contract body is checked by the static range checker or the compositional source-flow checker. -/
inductive Evidence where
  /-- Every source statement and the complete ABI return belong to one checked nonjump range. -/
  | static (certificate : Range.Certificate)
  /-- Every bounded-memory assertion and exact ABI return is checked over the complete range. -/
  | memory (certificate : MemoryRange.Certificate)
  /-- A complete source trace may invoke only earlier accepted contracts. -/
  | source (certificate : SourceRange.Certificate)
  /-- Auxiliary traces establish fixed-image facts before checking the complete unchanged source body. -/
  | retrospective (certificate : Retrospective.Certificate)

/-- Each table entry retains its complete exact contract and independently checked body evidence. -/
structure Entry where
  /-- The exact specialized function and its complete formal environment. -/
  contract : ContractCalls.Contract
  /-- The complete body checker certificate. -/
  evidence : Evidence

/-- Check one complete source contract against the actual program and the already accepted callee table. -/
def checkEntry (ast : Ast) (raw : Array Translation.Pinned.RawInstruction)
    (contracts : Array ContractCalls.Contract) (loops : Array LoopContract.Contract) (entry : Entry) : Bool :=
  match entry.evidence with
  | .static certificate => decide (entry.contract.postconditions = []) && Flow.check ast raw entry.contract.home entry.contract.home.entry entry.contract.map entry.contract.equations []
      entry.contract.home.source.body (.finish entry.contract.home.size certificate)
  | .memory certificate => decide (entry.contract.postconditions = []) && MemoryRange.validateAt ast raw entry.contract.home entry.contract.map certificate
  | .source certificate => (SourceRange.check ast raw entry.contract.home contracts loops entry.contract.map entry.contract.equations entry.contract.postconditions certificate).isSome

  | .retrospective certificate => (Retrospective.check ast raw contracts loops entry.contract certificate).isSome

/-- Successful entry checking exports the unchanged exact source-body and saved-caller contract. -/
theorem checkEntry_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction)
    (contracts : Array ContractCalls.Contract) (loops : Array LoopContract.Contract)
    (sound : ∀ contract ∈ contracts.toList, ContractCalls.Correct ast raw contract)
    (loopsSound : ∀ contract ∈ loops.toList, LoopContract.Correct ast raw contract)
    (entry : Entry) (checked : checkEntry ast raw contracts loops entry = true) :
    ContractCalls.Correct ast raw entry.contract := by
  cases evidence : entry.evidence with
  | static certificate =>
    simp only [checkEntry, evidence, Bool.and_eq_true, decide_eq_true_eq] at checked
    have checked' := checked
    intro κ image memoryBound initialized steps fp pc caller env represented valid baseValid savedPc savedFp execution
    obtain ⟨actual, output, remaining, body, tuple, transfers, widthX, widthY, decrease, continuation⟩ := Flow.check_sound ast raw entry.contract.home (.finish entry.contract.home.size certificate)
      entry.contract.home.entry entry.contract.map entry.contract.equations [] entry.contract.home.source.body
      checked'.2 image steps fp pc caller env represented valid baseValid savedPc savedFp execution
    exact ⟨actual, output, remaining, Or.inl body, tuple, transfers, widthX, widthY, decrease, continuation,
      by rw [checked'.1]; intro equation member; cases member⟩
  | memory certificate =>
    simp only [checkEntry, evidence, Bool.and_eq_true, decide_eq_true_eq] at checked
    have checked' := checked
    exact @MemoryContract.sound ast raw entry.contract certificate checked'.1 checked'.2
  | source certificate =>
    simp only [checkEntry, evidence, Option.isSome_iff_exists] at checked
    obtain ⟨result, accepted⟩ := checked
    exact SourceRange.check_sound ast raw entry.contract.home contracts loops sound loopsSound entry.contract.map entry.contract.equations entry.contract.postconditions certificate result accepted

  | retrospective certificate =>
    simp only [checkEntry, evidence, Option.isSome_iff_exists] at checked
    obtain ⟨result, accepted⟩ := checked
    exact Retrospective.check_sound ast raw contracts loops sound loopsSound entry.contract certificate result accepted

/-- Validate every explicit table entry in order, rejecting failed bodies and unresolved callee references. -/
def check (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (loops : Array LoopContract.Contract) :
    Array ContractCalls.Contract → List Entry → Option (Array ContractCalls.Contract)
  | contracts, [] => some contracts
  | contracts, entry :: rest => do
    guard (checkEntry ast raw contracts loops entry)
    check ast raw loops (contracts.push entry.contract) rest

/-- Ordered validation makes every contract in the resulting table available through its proved complete body. -/
theorem check_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (loops : Array LoopContract.Contract) (entries : List Entry)
    (contracts result : Array ContractCalls.Contract)
    (sound : ∀ contract ∈ contracts.toList, ContractCalls.Correct ast raw contract)
    (loopsSound : ∀ contract ∈ loops.toList, LoopContract.Correct ast raw contract)
    (checked : check ast raw loops contracts entries = some result) :
    ∀ contract ∈ result.toList, ContractCalls.Correct ast raw contract := by
  induction entries generalizing contracts with
  | nil => cases checked; exact sound
  | cons entry rest ih =>
    obtain ⟨accepted, tail⟩ := guard_some checked
    apply ih (contracts.push entry.contract) ?_ tail
    intro contract member
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at member
    rcases member with old | rfl
    · exact sound contract old
    · exact checkEntry_sound ast raw contracts loops sound loopsSound entry accepted

end LeanVmSecurity.Recursion.Translation.Dsl.ContractTable
