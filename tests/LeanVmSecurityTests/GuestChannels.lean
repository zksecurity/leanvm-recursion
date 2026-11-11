/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.SiteFacts
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-! Interleaved advice occurrences retain FIFO order and consuming one channel preserves the others. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestChannels
open LeanVmSecurity.Recursion.GuestReader

/-- Interleaving the seed event between two meta events does not reverse or drop either occurrence. -/
theorem interleaved (first second seed : Span) :
    ((channels #[⟨"meta", first⟩, ⟨"fs_seed", seed⟩, ⟨"meta", second⟩])["meta"]?).getD [] =
      [first, second] := by
  rw [channels_order]
  rfl

/-- Consuming the seed queue leaves the meta queue and both of its ordered occurrences untouched. -/
theorem seed_preserves_meta (first second seed : Span) :
    (((channels #[⟨"meta", first⟩, ⟨"fs_seed", seed⟩, ⟨"meta", second⟩]).insert "fs_seed" [])[
      "meta"]?).getD [] = [first, second] := by
  rw [Std.HashMap.getElem?_insert]
  exact interleaved first second seed

/-- A second read of the same channel advances to its second occurrence. -/
theorem second_occurrence (first second seed : Span) :
    popSpan "meta" ((channels #[⟨"meta", first⟩, ⟨"fs_seed", seed⟩, ⟨"meta", second⟩]).insert
      "meta" [second]) =
      .ok (second, ((channels #[⟨"meta", first⟩, ⟨"fs_seed", seed⟩, ⟨"meta", second⟩]).insert
        "meta" [second]).insert "meta" []) := by
  apply popSpan_of_queue
  simp only [Std.HashMap.getElem?_insert_self, Option.getD_some]

end LeanVmSecurityTests.GuestChannels

open Lean Elab Command in
run_cmd do
  for name in [``LeanVmSecurity.Recursion.GuestReader.pop_preserves_other,
      ``LeanVmSecurity.Recursion.GuestReader.instructionEvents_meta,
      ``LeanVmSecurity.Recursion.GuestReader.instructionEvents_seed,
      ``LeanVmSecurity.Recursion.GuestReader.eventList_append,
      ``LeanVmSecurity.Recursion.GuestReader.eventList_at,
      ``LeanVmSecurity.Recursion.GuestReader.channels_at,
      ``LeanVmSecurity.Recursion.GuestReader.channels_order,
      ``LeanVmSecurity.Recursion.GuestReader.pop_of_first_event,
      ``LeanVmSecurityTests.GuestChannels.interleaved,
      ``LeanVmSecurityTests.GuestChannels.seed_preserves_meta,
      ``LeanVmSecurityTests.GuestChannels.second_occurrence] do
    for axiomName in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unapproved axiom {axiomName} in {name}"
