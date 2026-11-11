/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractTable
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Synthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceTraceSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PreconditionSynthesis

/-! Complete contract candidates retain original Const bindings and exact runtime ABI locations. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.ContractConstruction
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Build the original parameter scope from explicit Const hints and exact runtime ABI locations. -/
def parameters (ast : Ast) (runtime : FrameMap) (constants : List (String × Expr)) : List Param → Option FrameMap
  | [] => some []
  | ⟨name, .const⟩ :: rest => do
    let expression ← constants.lookup name
    let replacement ← constArgument ast [] expression
    let binding ← match replacement with
      | .lit n => some (⟨some n, .constant (n, n / 2 ^ 64, 0)⟩ : Compiler.FrameBinding)
      | .gpow n => some ⟨none, .address none n none⟩
      | _ => none
    pure ((name, binding) :: (← parameters ast runtime constants rest))
  | ⟨name, .runtime _⟩ :: rest => do
    let binding ← runtime.lookup name
    pure ((name, binding) :: (← parameters ast runtime constants rest))

/-- A contract's entry scope retains all original formals and its complete specialized compiler range. -/
def contract (ast : Ast) (f : Compiler.Function) (template : String) (constants : List (String × Expr)) :
    Option ContractCalls.Contract := do
  let source ← ast.function template
  guard (!source.inline)
  let runtime ← Range.parameters 2 f.source.params
  let map ← parameters ast runtime constants source.params
  pure ⟨f, map, PreconditionSynthesis.required ast map template, PreconditionSynthesis.exported ast map template⟩

/-- Construct a complete static contract in its original parameter scope; independent table checking decides acceptance. -/
def staticEntry (ast : Ast) (raw : Array Translation.Pinned.RawInstruction)
    (home : ContractCalls.Contract) (hints : List Synthesis.Hint) : Option ContractTable.Entry := do
  let code := Range.linearCode raw home.home
  let premises := addressClosure (code.filterMap instructionEquation)
  let (source, actual, _) ← Synthesis.body ast premises (hints.length + home.home.size + 1) home.map home.home.source.body hints
  let .jump condition 0 1 ← raw[home.home.entry + home.home.size - 1]? | none
  let certificate : Range.Certificate := ⟨source,
    ← Synthesis.transfers premises home.home.source.returns actual (Range.results (2 + home.home.argumentCells) home.home.source.returns),
    condition, ← Derive.equality premises (.local (gpow condition)) (.constant 1)⟩
  pure ⟨home, .static certificate⟩

/-- Construct a complete bounded-memory contract in its exact original Const and runtime parameter scope. -/
def memoryEntry (ast : Ast) (raw : Array Translation.Pinned.RawInstruction)
    (home : ContractCalls.Contract) (hints : List Synthesis.Hint) : Option ContractTable.Entry := do
  let code := Range.linearCode raw home.home
  let premises := addressClosure (code.filterMap instructionEquation)
  let (source, actual, _) ← MemorySynthesis.body ast premises (hints.length + home.home.size + 1) home.map home.home.source.body hints
  let .jump condition 0 1 ← raw[home.home.entry + home.home.size - 1]? | none
  let certificate : MemoryRange.Certificate := ⟨source,
    ← Synthesis.transfers premises home.home.source.returns actual (Range.results (2 + home.home.argumentCells) home.home.source.returns),
    condition, ← Derive.equality premises (.local (gpow condition)) (.constant 1)⟩
  pure ⟨home, .memory certificate⟩

/-- Construct a complete source-flow contract with access only to already checked callee contracts. -/
def sourceCertificate (ast : Ast) (raw : Array Translation.Pinned.RawInstruction)
    (contracts : Array ContractCalls.Contract) (loops : Array LoopContract.Contract) (home : ContractCalls.Contract) (premises : List Equation) (occurrences : List FlowOccurrence) :
    Option SourceRange.Certificate := do
  let (source, result) ← SourceSynthesis.body ast raw contracts loops home.home.entry (home.home.entry + home.home.size - 1)
    (SourceTraceSynthesis.workBudget home.home.size) home.home.entry home.map premises [] home.home.source.body occurrences
  let .jump condition 0 1 ← raw[result.stop]? | none
  let search := Derive.searchIndex result.equations (Derive.defined result.equations)
  let certificate : SourceRange.Certificate := ⟨source,
    ← Synthesis.transfers result.equations home.home.source.returns result.terms
      (Range.results (2 + home.home.argumentCells) home.home.source.returns),
    condition, ← Derive.equality result.equations (.local (gpow condition)) (.constant 1),
    ← home.postconditions.mapM (fun equation => PreconditionSynthesis.establishedIndexed result.equations search equation)⟩
  pure certificate

/-- Construct a complete source-flow contract under its independently established original requirements. -/
def sourceEntry (ast : Ast) (raw : Array Translation.Pinned.RawInstruction)
    (contracts : Array ContractCalls.Contract) (loops : Array LoopContract.Contract)
    (home : ContractCalls.Contract) (occurrences : List FlowOccurrence) : Option ContractTable.Entry := do
  pure ⟨home, .source (← sourceCertificate ast raw contracts loops home home.equations occurrences)⟩

/-- Construct an auxiliary same-entry trace before independently validating the complete unchanged original body. -/
def retrospectiveEntry (ast : Ast) (raw : Array Translation.Pinned.RawInstruction)
    (contracts : Array ContractCalls.Contract) (loops : Array LoopContract.Contract)
    (home : ContractCalls.Contract) (stop : Nat) (statements : List Stmt)
    (observations occurrences : List FlowOccurrence) : Option ContractTable.Entry := do
  let (observation, observed) ← SourceTraceSynthesis.body ast raw contracts loops home.home.entry
    stop (SourceTraceSynthesis.workBudget home.home.size) home.home.entry home.map home.equations [] statements observations
  let exports := home.postconditions
  let search := Derive.searchIndex observed.equations (Derive.defined observed.equations)
  let exportEvidence ← exports.mapM (PreconditionSynthesis.establishedIndexed observed.equations search)
  let original ← sourceCertificate ast raw contracts loops home (home.equations ++ exports) occurrences
  pure ⟨home, .retrospective ⟨statements, observation, exports, exportEvidence, original⟩⟩

/-- Each explicit table obligation retains complete function metadata and either flat or nested source hints. -/
structure Hint where
  /-- The exact function contract selected from compiler metadata. -/
  home : ContractCalls.Contract
  /-- Flat hints are used for complete nonjump bodies. -/
  staticHints : Option (List Synthesis.Hint)
  /-- Nested hints are used for complete bodies with source control flow. -/
  sourceHints : Option (List FlowOccurrence)

/-- Construct one explicit complete contract candidate from its selected hint representation. -/
def entry (ast : Ast) (raw : Array Translation.Pinned.RawInstruction)
    (contracts : Array ContractCalls.Contract) (loops : Array LoopContract.Contract) (hint : Hint) : Option ContractTable.Entry :=
  match hint.staticHints, hint.sourceHints with
  | some hints, _ => staticEntry ast raw hint.home hints
  | none, some occurrences => sourceEntry ast raw contracts loops hint.home occurrences
  | _, _ => none

/-- Construct and independently check every explicit obligation against only the earlier accepted table. -/
def build (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (loops : Array LoopContract.Contract) :
    Array ContractCalls.Contract → List Hint → Option (Array ContractCalls.Contract)
  | contracts, [] => some contracts
  | contracts, hint :: rest => do
    let entry ← entry ast raw contracts loops hint
    guard (entry.contract.home.entry = hint.home.home.entry)
    guard (ContractTable.checkEntry ast raw contracts loops entry)
    build ast raw loops (contracts.push entry.contract) rest

/-- Accepted construction exports only independently checked complete contracts, including every original Const binding. -/
theorem build_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (loops : Array LoopContract.Contract) (hints : List Hint)
    (contracts result : Array ContractCalls.Contract)
    (sound : ∀ contract ∈ contracts.toList, ContractCalls.Correct ast raw contract)
    (loopsSound : ∀ contract ∈ loops.toList, LoopContract.Correct ast raw contract)
    (checked : build ast raw loops contracts hints = some result) :
    ∀ contract ∈ result.toList, ContractCalls.Correct ast raw contract := by
  induction hints generalizing contracts with
  | nil => cases checked; exact sound
  | cons hint rest ih =>
    unfold build at checked
    obtain ⟨entry, _, tail⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨_, tail⟩ := guard_some tail
    obtain ⟨accepted, tail⟩ := guard_some tail
    apply ih (contracts.push entry.contract) ?_ tail
    intro contract member
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at member
    rcases member with old | rfl
    · exact sound contract old
    · exact ContractTable.checkEntry_sound ast raw contracts loops sound loopsSound entry accepted

end LeanVmSecurity.Recursion.Translation.Dsl.ContractConstruction
