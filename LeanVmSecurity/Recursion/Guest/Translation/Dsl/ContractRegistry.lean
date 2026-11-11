/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractConstruction
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceLoopSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceLoopCasesSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceLoopDomainSynthesis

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

/-- Every finite helper variant is independently checked before it becomes available to callers. -/
def checkCases (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (functions : Array ContractCalls.Contract) :
    Array LoopContract.Contract → List (LoopContract.Contract × SourceLoopCases.Certificate) → Option (Array LoopContract.Contract)
  | loops, [] => some loops
  | loops, (contract, certificate) :: rest => do
    guard (SourceLoopCases.check ast raw functions loops contract certificate)
    checkCases ast raw functions (loops.push contract) rest

/-- Checked helper families export only proved complete source contracts. -/
theorem checkCases_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (functions : Array ContractCalls.Contract)
    (functionsSound : ∀ contract ∈ functions.toList, ContractCalls.Correct ast raw contract)
    (entries : List (LoopContract.Contract × SourceLoopCases.Certificate)) (loops result : Array LoopContract.Contract)
    (loopsSound : ∀ contract ∈ loops.toList, LoopContract.Correct ast raw contract)
    (checked : checkCases ast raw functions loops entries = some result) :
    ∀ contract ∈ result.toList, LoopContract.Correct ast raw contract := by
  induction entries generalizing loops with
  | nil => cases checked; exact loopsSound
  | cons entry rest ih =>
    obtain ⟨accepted, tail⟩ := guard_some checked
    apply ih (loops.push entry.1) ?_ tail
    intro contract member
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at member
    rcases member with old | rfl
    · exact loopsSound contract old
    · exact SourceLoopCases.sound ast raw functions loops functionsSound loopsSound entry.1 entry.2 accepted

/-- Each symbolic bounded alternative checks its complete body under the exact active counter interval. -/
def checkBounded (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (functions : Array ContractCalls.Contract) :
    Array LoopContract.Contract → List (LoopContract.Contract × SourceLoopDomain.Certificate) → Option (Array LoopContract.Contract)
  | loops, [] => some loops
  | loops, (contract, certificate) :: rest => do
    guard (SourceLoopDomain.check ast raw functions loops contract certificate)
    checkBounded ast raw functions (loops.push contract) rest

/-- Every accepted bounded alternative supplies the unchanged complete loop contract. -/
theorem checkBounded_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (functions : Array ContractCalls.Contract)
    (functionsSound : ∀ contract ∈ functions.toList, ContractCalls.Correct ast raw contract)
    (entries : List (LoopContract.Contract × SourceLoopDomain.Certificate)) (loops result : Array LoopContract.Contract)
    (loopsSound : ∀ contract ∈ loops.toList, LoopContract.Correct ast raw contract)
    (checked : checkBounded ast raw functions loops entries = some result) :
    ∀ contract ∈ result.toList, LoopContract.Correct ast raw contract := by
  induction entries generalizing loops with
  | nil => cases checked; exact loopsSound
  | cons entry rest ih =>
    obtain ⟨accepted, tail⟩ := guard_some checked
    apply ih (loops.push entry.1) ?_ tail
    intro contract member
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at member
    rcases member with old | rfl
    · exact loopsSound contract old
    · exact SourceLoopDomain.sound ast raw functions loops functionsSound loopsSound entry.1 entry.2 accepted

/-- One explicit obligation checks an entire ordinary function or one complete invariant-preserving recursive helper. -/
inductive Entry where
  /-- Ordinary functions retain every specialized source statement and ABI transfer. -/
  | function (entry : ContractTable.Entry)
  /-- Recursive helpers retain their complete source iteration and every recursive-frame copy. -/
  | loop (contract : LoopContract.Contract) (certificate : SourceLoopValidation.Certificate)
  /-- Finite counter cases preserve the same complete recursive helper contract. -/
  | loopCases (contract : LoopContract.Contract) (certificate : SourceLoopCases.Certificate)
  /-- Every alternative has the same original source range and a fully checked exact caller premise. -/
  | functions (entries : List ContractTable.Entry)
  /-- Finite loop alternatives retain their exact count and occurrence-specific memory facts. -/
  | cases (entries : List (LoopContract.Contract × SourceLoopCases.Certificate))
  /-- Symbolic bounded alternatives preserve the same exact count-specific caller requirements. -/
  | bounded (entries : List (LoopContract.Contract × SourceLoopDomain.Certificate))

/-- Independently check a complete body using only contracts already established in the registry. -/
def checkEntry (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (state : State) : Entry → Option State
  | .function entry => do
    guard (ContractTable.checkEntry ast raw state.functions state.loops entry)
    pure ⟨state.functions.push entry.contract, state.loops⟩
  | .loop contract certificate => do
    let _ ← SourceLoopValidation.check ast raw state.functions state.loops contract.helper contract.outer
      contract.counter contract.body contract.stop contract.equations contract.bases contract.postconditions certificate
    pure ⟨state.functions, state.loops.push contract⟩
  | .loopCases contract certificate => do
    guard (SourceLoopCases.check ast raw state.functions state.loops contract certificate)
    pure ⟨state.functions, state.loops.push contract⟩
  | .functions entries => do
    let functions ← ContractTable.check ast raw state.loops state.functions entries
    pure ⟨functions, state.loops⟩
  | .cases entries => do
    let loops ← checkCases ast raw state.functions state.loops entries
    pure ⟨state.functions, loops⟩
  | .bounded entries => do
    let loops ← checkBounded ast raw state.functions state.loops entries
    pure ⟨state.functions, loops⟩

/-- Complete helper checking exports a fallthrough source loop in its exact original enclosing environment. -/
theorem loop_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (state : State)
    (sound : state.Sound ast raw) (contract : LoopContract.Contract) (certificate : SourceLoopValidation.Certificate)
    (result : FrameMap)
    (checked : SourceLoopValidation.check ast raw state.functions state.loops contract.helper contract.outer
      contract.counter contract.body contract.stop contract.equations contract.bases contract.postconditions certificate = some result) :
    LoopContract.Correct ast raw contract := by
  intro κ image memoryBound initialized env steps fp current bound pc parent represented different _domain valid baseValid counterRead stopRead savedPc savedFp execution
  exact SourceLoopValidation.check_sound ast raw state.functions state.loops contract.helper contract.outer
    contract.counter contract.body contract.stop contract.equations contract.bases contract.postconditions certificate result sound.1 sound.2 checked
    image memoryBound initialized env steps fp current bound pc parent represented different valid baseValid counterRead stopRead savedPc savedFp execution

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

  | loopCases contract certificate =>
    obtain ⟨accepted, same⟩ := guard_some checked
    cases same
    refine ⟨sound.1, ?_⟩
    intro selected member
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at member
    rcases member with old | rfl
    · exact sound.2 selected old
    · exact SourceLoopCases.sound ast raw state.functions state.loops sound.1 sound.2 selected certificate accepted
  | functions entries =>
    obtain ⟨functions, accepted, same⟩ := Option.bind_eq_some_iff.mp checked
    cases same
    exact ⟨ContractTable.check_sound ast raw state.loops entries state.functions functions sound.1 sound.2 accepted, sound.2⟩
  | cases entries =>
    obtain ⟨loops, accepted, same⟩ := Option.bind_eq_some_iff.mp checked
    cases same
    exact ⟨sound.1, checkCases_sound ast raw state.functions sound.1 entries state.loops loops sound.2 accepted⟩

  | bounded entries =>
    obtain ⟨loops, accepted, same⟩ := Option.bind_eq_some_iff.mp checked
    cases same
    exact ⟨sound.1, checkBounded_sound ast raw state.functions sound.1 entries state.loops loops sound.2 accepted⟩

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
