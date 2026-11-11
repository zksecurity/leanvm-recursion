/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.MerkleTrace
public import VCVio.OracleComp.QueryTracking.RandomOracle.FreshQuery

/-! The oracle log before a first query is independent of that query's response. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace LeanVmSecurity.Compiled.ChallengeSnapshot
open OracleComp OracleSpec
open Interaction.Oracle.Security

variable {D α : Type} {R : D → Type} [DecidableEq D]

/-- Retain precisely the chronological query prefix preceding the first selected query. -/
def before (program : OracleComp (ofFn R) α) (table : ∀ key, R key) (target : D) :
    QueryLog (ofFn R) :=
  (tableQueryLog program table).takeWhile fun entry => entry.1 != target

/-- Resampling the selected oracle cell cannot change the log preceding its first query. -/
theorem before_update (program : OracleComp (ofFn R) α) (table : ∀ key, R key)
    (target : D) (value : R target) :
    before program (Function.update table target value) target = before program table target := by
  induction program using OracleComp.inductionOn with
  | pure result => rfl
  | query_bind key next ih =>
      unfold before at *
      rw [tableQueryLog_query_bind, tableQueryLog_query_bind]
      by_cases same : key = target
      · subst key
        simp only [bne_self_eq_false, List.takeWhile_cons_of_neg, Bool.false_eq_true, not_false_eq_true]
      · rw [Function.update_of_ne same]
        simp [same, ih]

/-- Process a chronological log into a newest-first log retaining each key's first answer. -/
def freshen (log : QueryLog (ofFn R)) (retained : QueryLog (ofFn R)) : QueryLog (ofFn R) :=
  match log with
  | [] => retained
  | entry :: rest => freshen rest
      (if (Bcs.cacheOf retained entry.1).isSome then retained else entry :: retained)
termination_by structural log

/-- The finite fresh snapshot just before a challenge is independent of its answer. -/
theorem freshen_before_update (program : OracleComp (ofFn R) α) (table : ∀ key, R key)
    (target : D) (value : R target) :
    freshen (before program (Function.update table target value) target) [] =
      freshen (before program table target) [] := by rw [before_update]

/-- Appending chronological traces resumes the same first-answer-only log construction. -/
theorem freshen_append (left right retained : QueryLog (ofFn R)) :
    freshen (left ++ right) retained = freshen right (freshen left retained) := by
  induction left generalizing retained with
  | nil => rfl
  | cons entry left ih => simp only [List.cons_append, freshen.eq_2, ih]

end LeanVmSecurity.Compiled.ChallengeSnapshot
