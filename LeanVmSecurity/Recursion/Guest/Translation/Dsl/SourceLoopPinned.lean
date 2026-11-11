/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceLoopSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopPinned
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopFlowHints

/-! Explicit complete compositional loop obligations retain their original source statement and exact anchored invariants. -/

set_option autoImplicit false
set_option maxRecDepth 16384
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.SourceLoopPinned

/-- Each complete helper obligation must resolve and validate independently. -/
def checkedIndices : List Nat := [449, 450, 451, 465, 466, 467, 484, 485, 503, 504, 517, 518, 519, 531, 532, 533, 549, 550, 559, 560, 561, 568, 569, 570, 580, 581, 592, 593, 603, 604, 605, 615, 616, 617, 631, 632, 640, 641, 642, 649, 650, 651, 660, 661, 671, 672, 682, 683, 684, 693, 694, 695, 709, 710, 718, 719, 720, 727, 728, 729, 738, 739, 749, 750, 760, 761, 762, 772, 773, 774, 787, 788]

/-- Construct one complete finite helper certificate from its exact source loop and nested occurrences. -/
def candidate (raw : Array Translation.Pinned.RawInstruction) (index : Nat) : Option SourceLoopValidation.Certificate := do
  let occurrence ← LoopHints.candidates.lookup index
  let helper ← CompilerData.functions[index]?
  let selected ← LoopPinned.obligation occurrence.outer helper occurrence.statement
  let hints ← LoopFlowHints.candidates.lookup index
  SourceLoopSynthesis.candidate Pinned.source raw #[] #[] helper occurrence.outer selected.counter selected.body
    selected.stop selected.equations [] selected.postconditions hints

/-- Accepted synthesis supplies the exact compiler range, original source loop and independently checked complete trace. -/
theorem candidate_checked (raw : Array Translation.Pinned.RawInstruction) (index : Nat)
    (certificate : SourceLoopValidation.Certificate) (generated : candidate raw index = some certificate) :
    ∃ (occurrence : LoopOccurrence) (helper : Compiler.Function) (selected : LoopPinned.Obligation) (result : FrameMap), CompilerData.functions[index]? = some helper ∧
      LoopPinned.obligation occurrence.outer helper occurrence.statement = some selected ∧
      SourceLoopValidation.check Pinned.source raw #[] #[] helper occurrence.outer selected.counter selected.body selected.stop
        selected.equations [] selected.postconditions certificate = some result := by
  unfold candidate at generated
  obtain ⟨occurrence, _, tail⟩ := Option.bind_eq_some_iff.mp generated
  obtain ⟨helper, found, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨selected, source, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨hints, _, constructed⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨result, checked⟩ := SourceLoopSynthesis.candidate_checked Pinned.source raw #[] #[] helper occurrence.outer
    selected.counter selected.body selected.stop selected.equations [] selected.postconditions hints certificate constructed
  exact ⟨occurrence, helper, selected, result, found, source, checked⟩

/-- Failed construction rejects an explicit complete-range obligation rather than removing it from coverage. -/
def check (raw : Array Translation.Pinned.RawInstruction) (index : Nat) : Bool := (candidate raw index).isSome

/-- Every listed helper must validate all source operations, exact cutpoints, recursive copies and final return. -/
def accepted (raw : Array Translation.Pinned.RawInstruction) : Bool := checkedIndices.all (check raw)

end LeanVmSecurity.Recursion.Translation.Dsl.SourceLoopPinned
