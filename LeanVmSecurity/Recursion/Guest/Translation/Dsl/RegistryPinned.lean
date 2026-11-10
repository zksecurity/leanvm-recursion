/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractRegistry
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractHints
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SynthesisHints
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FlowHints
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopFlowHints
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopPinned

/-! Complete pinned contract candidates consume exact specialization, lexical-map and nested occurrence certificates. -/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.RegistryPinned

/-- Construct an explicit complete-range entry using only previously established function and loop contracts. -/
def candidate (raw : Array Translation.Pinned.RawInstruction) (state : ContractRegistry.State) (index : Nat) :
    Option ContractRegistry.Entry := do
  let helper ← CompilerData.functions[index]?
  if helper.source.name.startsWith "__loop" then
    let occurrence ← LoopHints.candidates.find? (fun occurrence => occurrence.index == index)
    let selected ← LoopPinned.obligation occurrence.outer helper occurrence.statement
    let hints ← LoopFlowHints.candidates.lookup index
    let certificate ← SourceLoopSynthesis.candidate Pinned.source raw state.functions state.loops helper occurrence.outer
      selected.counter selected.body selected.stop selected.equations [] hints
    pure (.loop ⟨helper, occurrence.outer, selected.counter, selected.body, selected.stop, selected.equations, []⟩ certificate)
  else
    let (_, name, constants) ← ContractHints.candidates.find? (fun hint => hint.1 == index)
    let home ← ContractConstruction.contract Pinned.source helper name constants
    if let some hints := SynthesisHints.candidates.lookup index then
      if let some entry := ContractConstruction.staticEntry Pinned.source raw home hints then
        if ContractTable.checkEntry Pinned.source raw state.functions state.loops entry then
          return .function entry
      if let some entry := ContractConstruction.memoryEntry Pinned.source raw home hints then
        if ContractTable.checkEntry Pinned.source raw state.functions state.loops entry then
          return .function entry
    let hints ← FlowHints.candidates.lookup index
    pure (.function (← ContractConstruction.sourceEntry Pinned.source raw state.functions state.loops home hints))

/-- An explicit complete-range candidate must independently validate before it extends the available contracts. -/
def step (raw : Array Translation.Pinned.RawInstruction) (state : ContractRegistry.State) (index : Nat) :
    Option ContractRegistry.State := do
  let entry ← candidate raw state index
  ContractRegistry.checkEntry Pinned.source raw state entry

/-- Candidate generation cannot bypass complete-body soundness or make unresolved callees available. -/
theorem step_sound (raw : Array Translation.Pinned.RawInstruction) (state : ContractRegistry.State) (index : Nat)
    (result : ContractRegistry.State) (sound : state.Sound Pinned.source raw)
    (checked : step raw state index = some result) : result.Sound Pinned.source raw := by
  unfold step at checked
  obtain ⟨entry, _, accepted⟩ := Option.bind_eq_some_iff.mp checked
  exact ContractRegistry.checkEntry_sound Pinned.source raw state sound entry result accepted

/-- Check every explicit compiler index in dependency order, rejecting any unresolved complete range. -/
def check (raw : Array Translation.Pinned.RawInstruction) : ContractRegistry.State → List Nat → Option ContractRegistry.State
  | state, [] => some state
  | state, index :: rest => do
    let next ← step raw state index
    check raw next rest

/-- Every resulting pinned contract is proved over the exact original source and the complete supplied program. -/
theorem check_sound (raw : Array Translation.Pinned.RawInstruction) (indices : List Nat)
    (state result : ContractRegistry.State) (sound : state.Sound Pinned.source raw)
    (checked : check raw state indices = some result) : result.Sound Pinned.source raw := by
  induction indices generalizing state with
  | nil => cases checked; exact sound
  | cons index rest ih =>
    unfold check at checked
    obtain ⟨next, accepted, tail⟩ := Option.bind_eq_some_iff.mp checked
    exact ih next (step_sound raw state index next sound accepted) tail

end LeanVmSecurity.Recursion.Translation.Dsl.RegistryPinned
