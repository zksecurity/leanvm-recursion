/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Correctness
public import LeanVmSecurity.Recursion.Guest.NativeAddressing
public import LeanVmSecurity.Recursion.Guest.CoverageMarks
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-! The execution-to-reader boundary uses ordinary kernel proofs, including its packed optimization. -/

open Lean Elab Command in
run_cmd do
  let approved := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``LeanVmSecurity.Recursion.GuestReader.represented_events,
      ``LeanVmSecurity.Recursion.GuestReader.memory_image_imageBytes,
      ``LeanVmSecurity.Recursion.GuestReader.siteEvent_stack_cell,
      ``LeanVmSecurity.Recursion.GuestReader.siteEvent_heap_cell,
      ``LeanVmSecurity.Recursion.GuestReader.source_stack_count,
      ``LeanVmSecurity.Recursion.GuestReader.source_frame_count,
      ``LeanVmSecurity.Recursion.GuestReader.source_meta_count_in_trace,
      ``LeanVmSecurity.Recursion.GuestReader.total_claim_count_of_power,
      ``LeanVmSecurity.Recursion.GuestReader.decoded_publicInput,
      ``LeanVmSecurity.Recursion.GuestReader.Memory.logPacked_eq,
      ``LeanVmSecurity.Recursion.GuestReader.coverage_valid_pair_of_marks,
      ``LeanVmSecurity.Recursion.GuestReader.childSlots_coverage_distinct] do
    for axiomName in ← collectAxioms name do
      unless approved.contains axiomName do
        throwError "Unapproved axiom {axiomName} in {name}"
