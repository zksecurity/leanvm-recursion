/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Layout
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-! Generated witness metadata retains exact fields and occurrence order. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestLayout
open LeanVmSecurity.Recursion.GuestLayout

/-- Fixed-width decoding retains every numeric field, heap mode and occurrence order. -/
theorem record_fields :
    (unpackSites 2 0x600000c0002e0001200010000000000400007).toArray =
      #[⟨7, false, 2, 0, 8⟩, ⟨9, true, 11, 3, 24⟩] := rfl

/-- The first pinned channel carries the guest's eight meta cells at frame offset two. -/
theorem meta_destination : metaSites = #[WitnessSite.mk 16555 false 2 0 8] := rfl

end LeanVmSecurityTests.GuestLayout

open Lean Elab Command in
run_cmd do
  for name in [``LeanVmSecurity.Recursion.GuestLayout.witnessSites,
      ``LeanVmSecurityTests.GuestLayout.record_fields,
      ``LeanVmSecurityTests.GuestLayout.meta_destination] do
    for axiomName in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unapproved axiom {axiomName} in {name}"
