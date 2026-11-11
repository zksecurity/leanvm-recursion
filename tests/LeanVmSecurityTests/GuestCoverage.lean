/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Coverage
public import LeanVmSecurity.Recursion.Guest.ChildSlots
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-! Coverage counts occurrences, permits repeated claims, and rejects repeated slots. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestCoverage
open LeanVmSecurity.Recursion

/-- Two equal claims remain distinct occurrences and may fill their slots in reverse order. -/
theorem repeated_claims (claim : SignatureClaim) :
    (CoverageTable.mk [] [1, 0]).Valid [claim, claim] [claim, claim] := by
  apply CoverageTable.valid_of_count
  · rfl
  · decide
  · intro i bound
    have bound : i < 2 := bound
    have cases : i = 0 ∨ i = 1 := by omega
    rcases cases with rfl | rfl
    · exact ⟨1, rfl, rfl⟩
    · exact ⟨0, rfl, rfl⟩
  · rfl

/-- Equal counts and matching claim values cannot compensate for a duplicated slot. -/
theorem duplicate_slots_rejected (claim : SignatureClaim) :
    ¬ (CoverageTable.mk [] [0, 0]).Valid [claim, claim] [claim, claim] := by
  intro valid
  have distinct := valid.2.1
  simp only [List.pairwise_cons, List.mem_singleton, ne_eq, forall_eq, not_true_eq_false,
    false_and] at distinct

/-- Empty support and publication regions satisfy coverage without any address or mark premise. -/
theorem empty_coverage : (CoverageTable.mk [] []).Valid [] [] := by
  apply CoverageTable.valid_of_count
  · rfl
  · exact .nil
  · intro i impossible
    exact (Nat.not_lt_zero i impossible).elim
  · rfl

/-- A child may reuse one physical mark when its assigned slots increase strictly. -/
theorem shared_mark_ordered : [0, 1].Pairwise (fun a b : Nat => a ≠ b) := by
  apply CoverageTable.distinct_of_marks [0, 1] (fun _ => some ()) (fun _ => ())
  · intro i
    rfl
  · intro i j before _
    have ibound : i.val < 2 := i.isLt
    have jbound : j.val < 2 := j.isLt
    have left : i.val = 0 := by omega
    have right : j.val = 1 := by omega
    simp only [left, right, List.getElem_cons_zero, List.getElem_cons_succ]
    decide

end LeanVmSecurityTests.GuestCoverage

open Lean Elab Command in
run_cmd do
  for (name, _) in (← getEnv).constants.toList do
    if ["LeanVmSecurity.Recursion.CoverageTable.", "LeanVmSecurity.Recursion.GuestReader.childSlots_spec", "LeanVmSecurityTests.GuestCoverage."].any
        (fun namespaceName => name.toString.startsWith namespaceName) then
      for axiomName in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
          throwError "Unapproved axiom {axiomName} in {name}"
