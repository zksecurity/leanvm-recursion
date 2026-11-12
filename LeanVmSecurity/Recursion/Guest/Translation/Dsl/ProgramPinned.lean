/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ProgramValidation
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RegistryPinned
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ReaderBindings
public import LeanVmSecurity.Recursion.Guest.Layout

/-! Whole-program candidates retain all helper certificates and main's original final allocation environment. -/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.ProgramPinned
open LeanVmSecurity.Semantics

/-- Reader-visible source names retain the exact original main-frame allocations used by decoding. -/
def readerLocations : List (String × Compiler.Location) := [
  ("meta", .stack GuestLayout.metaOffset GuestLayout.metaCells),
  ("fs_seed", .stack GuestLayout.seedOffset GuestLayout.digestCells),
  ("lx_table", .scalar GuestLayout.xmssTableOffset),
  ("lean_sphincs_table", .scalar GuestLayout.sphincsTableOffset),
  ("cover", .scalar GuestLayout.coverageOffset),
  ("da_digests", .scalar GuestLayout.daDigestsOffset),
  ("child_pi", .scalar GuestLayout.childPiOffset),
  ("child_fresh", .scalar GuestLayout.childFreshOffset),
  ("child_carried", .scalar GuestLayout.childCarriedOffset),
  ("defer_stmt", .scalar GuestLayout.deferredOffset)]

/-- Whole-program acceptance checks exact frame offsets independently of source-certificate generation. -/
def readerBindings (map : FrameMap) : Bool := readerLocations.all fun (name, location) =>
  decide (map.lookup name = some ⟨none, location⟩)

/-- Every checked reader binding interprets the identical source name at its exact physical location. -/
theorem readerBindings_sound (map : FrameMap) (checked : readerBindings map = true)
    (read : LeanVmSecurity.Field.K → Option LeanVmSecurity.Field.E) (env : Env)
    (represented : map.Represents env read 1) (name : String) (location : Compiler.Location)
    (member : (name, location) ∈ readerLocations) :
    Dsl.lookup env name = some ((⟨none, location⟩ : Compiler.FrameBinding).total read 1) := by
  have binding := of_decide_eq_true (List.all_eq_true.mp checked (name, location) member)
  rw [represented name, binding]
  rfl

/-- Advisory summaries guide later candidate search without establishing any semantic premise. -/
def advisoryState (state : ContractRegistry.State) : ContractRegistry.Entry → ContractRegistry.State
  | .function entry => ⟨state.functions.push entry.contract, state.loops⟩
  | .functions entries => ⟨state.functions ++ (entries.map (·.contract)).toArray, state.loops⟩
  | .loop contract _ | .loopCases contract _ => ⟨state.functions, state.loops.push contract⟩
  | .cases entries => ⟨state.functions, state.loops ++ (entries.map (·.1)).toArray⟩
  | .bounded entries => ⟨state.functions, state.loops ++ (entries.map (·.1)).toArray⟩

/-- Collect complete helper candidates in their explicit dependency order for independent whole-program checking. -/
def entries (raw : Array Translation.Pinned.RawInstruction) :
    ContractRegistry.State → List Nat → Option (List ContractRegistry.Entry × ContractRegistry.State)
  | state, [] => some ([], state)
  | state, index :: rest => do
    let entry ← RegistryPinned.candidate raw state index
    let next := advisoryState state entry
    let (remaining, final) ← entries raw next rest
    pure (entry :: remaining, final)

/-- Construct the original main prefix from frame one after the actual global initialization. -/
def candidate (raw : Array Translation.Pinned.RawInstruction) : Option ProgramValidation.Certificate := do
  let (contracts, state) ← entries raw ⟨#[], #[]⟩ RegistryPinned.checkedIndices
  let main ← Pinned.source.function "main"
  let .return_ line [] :: reversed := main.body.reverse | none
  let statements := reversed.reverse
  let home ← CompilerData.functions[0]?
  let hints ← FlowHints.candidates.lookup 0
  let (body, _) ← SourceTraceSynthesis.body Pinned.source raw state.functions state.loops home.entry
    (home.entry + home.size - 1) (SourceTraceSynthesis.workBudget home.size) 0 [] ProgramValidation.initialFacts [] statements hints
  pure ⟨contracts, statements, line, body⟩

/-- Saved-pointer evidence comes only from already established defined subterms of the checked main trace. -/
def readerEvidence (equations : List Equation) : Option (List EqualityProof) :=
  let known := Derive.defined equations
  ReaderBindings.offsets.mapM fun offset => Derive.reflexive known (.local (LeanVmSecurity.Field.gpow offset))

/-- Whole-program acceptance independently checks every generated helper and main's initialized source trace. -/
def check (raw : Array Translation.Pinned.RawInstruction) : Option FrameMap := do
  let certificate ← candidate raw
  let detail ← ProgramValidation.checkDetailed Pinned.source raw certificate
  let evidence ← readerEvidence detail.2
  guard (ReaderBindings.check detail.2 ReaderBindings.offsets evidence)
  guard (readerBindings detail.1)
  pure detail.1

/-- The acceptance bit includes the exact allocation map exported by whole-program simulation. -/
def accepted (raw : Array Translation.Pinned.RawInstruction) : Bool := (check raw).isSome

/-- Complete acceptance binds main's original final environment and both public-input cells to this exact run. -/
theorem check_sound (raw : Array Translation.Pinned.RawInstruction) (map : FrameMap)
    (checked : check raw = some map) (input : PublicInput) (trace : Trace (Range.program raw))
    (valid : ValidExecution (Range.program raw) input trace) :
    ProgramValidation.BoundMain Pinned.source trace.image.read input map := by
  unfold check at checked
  obtain ⟨certificate, _, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨detail, accepted, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨evidence, _, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨_, checked⟩ := guard_some checked
  obtain ⟨_, checked⟩ := guard_some checked
  cases checked
  exact (ProgramValidation.checkDetailed_sound Pinned.source raw certificate detail accepted input trace valid).1

/-- The exported simulation map fixes every reader allocation at its deployed main-frame offset. -/
theorem check_readerBindings (raw : Array Translation.Pinned.RawInstruction) (map : FrameMap)
    (checked : check raw = some map) : readerBindings map = true := by
  unfold check at checked
  obtain ⟨_, _, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨_, _, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨_, _, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨_, checked⟩ := guard_some checked
  obtain ⟨bindings, checked⟩ := guard_some checked
  cases checked
  exact bindings

/-- Every unconditionally decoded pointer cell is actually readable, including pointers to empty source regions. -/
theorem check_readerReads (raw : Array Translation.Pinned.RawInstruction) (map : FrameMap)
    (checked : check raw = some map) (input : PublicInput) (trace : Trace (Range.program raw))
    (valid : ValidExecution (Range.program raw) input trace) :
    ∀ offset ∈ ReaderBindings.offsets, ∃ value, trace.image.read (LeanVmSecurity.Field.gpow offset) = some value := by
  unfold check at checked
  obtain ⟨certificate, _, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨detail, accepted, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨evidence, _, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨reads, _⟩ := guard_some checked
  exact ReaderBindings.check_sound detail.2 ReaderBindings.offsets evidence reads trace.image.read
    (ProgramValidation.checkDetailed_sound Pinned.source raw certificate detail accepted input trace valid).2

/-- Accepted pinned whole-program validation reconstructs main over the identical execution image. -/
theorem accepted_sound (raw : Array Translation.Pinned.RawInstruction) (checked : accepted raw = true)
    (input : PublicInput) (trace : Trace (Range.program raw))
    (valid : ValidExecution (Range.program raw) input trace) : Main Pinned.source trace.image.read := by
  unfold accepted at checked
  obtain ⟨map, checked⟩ := Option.isSome_iff_exists.mp checked
  exact ProgramValidation.BoundMain.main Pinned.source trace.image.read input map
    (check_sound raw map checked input trace valid)

end LeanVmSecurity.Recursion.Translation.Dsl.ProgramPinned
