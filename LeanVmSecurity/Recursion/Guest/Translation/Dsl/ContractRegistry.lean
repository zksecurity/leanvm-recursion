/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractConstruction
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceLoopSynthesis

/-! Ordered mixed contract registries establish complete function and loop bodies before their callers. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.ContractRegistry
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A registry keeps ordinary ABI contracts and exact anchored loop contracts in separate indexed tables. -/
structure State where
  /-- Complete ordinary function contracts in their original template scopes. -/
  functions : Array ContractCalls.Contract
  /-- Complete recursive helper contracts in their enclosing lexical scopes. -/
  loops : Array LoopContract.Contract

/-- Every available contract supplies its complete original source execution and exact saved caller continuation. -/
def State.Sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (state : State) : Prop :=
  (∀ contract ∈ state.functions.toList, ContractCalls.Correct ast raw contract) ∧
  (∀ contract ∈ state.loops.toList, LoopContract.Correct ast raw contract)

/-- One explicit obligation checks an entire ordinary function or one complete invariant-preserving recursive helper. -/
inductive Entry where
  /-- Ordinary functions retain every specialized source statement and ABI transfer. -/
  | function (entry : ContractTable.Entry)
  /-- Recursive helpers retain their complete source iteration and every recursive-frame copy. -/
  | loop (contract : LoopContract.Contract) (certificate : SourceLoopValidation.Certificate)

/-- Independently check a complete body using only contracts already established in the registry. -/
def checkEntry (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (state : State) : Entry → Option State
  | .function entry => do
    guard (ContractTable.checkEntry ast raw state.functions state.loops entry)
    pure ⟨state.functions.push entry.contract, state.loops⟩
  | .loop contract certificate => do
    let _ ← SourceLoopValidation.check ast raw state.functions state.loops contract.helper contract.outer
      contract.counter contract.body contract.stop contract.equations contract.bases certificate
    pure ⟨state.functions, state.loops.push contract⟩

/-- Complete helper checking exports a fallthrough source loop in its exact original enclosing environment. -/
theorem loop_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (state : State)
    (sound : state.Sound ast raw) (contract : LoopContract.Contract) (certificate : SourceLoopValidation.Certificate)
    (result : FrameMap)
    (checked : SourceLoopValidation.check ast raw state.functions state.loops contract.helper contract.outer
      contract.counter contract.body contract.stop contract.equations contract.bases certificate = some result) :
    LoopContract.Correct ast raw contract := by
  intro κ image memoryBound env steps fp current bound pc parent represented different valid baseValid counterRead stopRead savedPc savedFp execution
  exact SourceLoopValidation.check_sound ast raw state.functions state.loops contract.helper contract.outer
    contract.counter contract.body contract.stop contract.equations contract.bases certificate result sound.1 sound.2 checked
    image memoryBound env steps fp current bound pc parent represented different valid baseValid counterRead stopRead savedPc savedFp execution

/-- A successful registry step preserves every earlier contract and proves the complete newly added body. -/
theorem checkEntry_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (state : State)
    (sound : state.Sound ast raw) (entry : Entry) (result : State)
    (checked : checkEntry ast raw state entry = some result) : result.Sound ast raw := by
  cases entry with
  | function entry =>
    obtain ⟨accepted, same⟩ := guard_some checked
    cases same
    refine ⟨?_, sound.2⟩
    intro contract member
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at member
    rcases member with old | rfl
    · exact sound.1 contract old
    · exact ContractTable.checkEntry_sound ast raw state.functions state.loops sound.1 sound.2 entry accepted
  | loop contract certificate =>
    obtain ⟨map, accepted, same⟩ := Option.bind_eq_some_iff.mp checked
    cases same
    refine ⟨sound.1, ?_⟩
    intro selected member
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at member
    rcases member with old | rfl
    · exact sound.2 selected old
    · exact loop_sound ast raw state sound selected certificate map accepted

/-- Validate every explicit complete-body obligation in dependency order without discarding failed entries. -/
def check (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) : State → List Entry → Option State
  | state, [] => some state
  | state, entry :: rest => do
    let next ← checkEntry ast raw state entry
    check ast raw next rest

/-- The complete accepted registry contains only contracts proved against the original AST and exact pinned bytecode. -/
theorem check_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (entries : List Entry)
    (state result : State) (sound : state.Sound ast raw)
    (checked : check ast raw state entries = some result) : result.Sound ast raw := by
  induction entries generalizing state with
  | nil => cases checked; exact sound
  | cons entry rest ih =>
    obtain ⟨next, accepted, tail⟩ := Option.bind_eq_some_iff.mp checked
    exact ih next (checkEntry_sound ast raw state sound entry next accepted) tail

end LeanVmSecurity.Recursion.Translation.Dsl.ContractRegistry
