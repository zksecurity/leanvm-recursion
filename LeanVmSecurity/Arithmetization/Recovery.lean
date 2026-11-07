/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Arithmetization.Soundness

/-! Executable recovery of a first-hit execution and its exact row-occurrence assignment. -/

@[expose] public section
namespace LeanVmSecurity.Arithmetization
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- The explicit source register pair in a row's state pull. -/
def Witness.rowSource {prog : Program} (w : Witness prog) (occ : RowOccurrence w) : Regs K :=
  (w.rowStates occ .pull).headD Regs.initial

/-- The explicit target register pair in a row's state push. -/
def Witness.rowTarget {prog : Program} (w : Witness prog) (occ : RowOccurrence w) : Regs K :=
  (w.rowStates occ .push).headD Regs.initial

/-- A valid instruction row has exactly its decoded source and target and performs their step. -/
theorem Witness.row_decoded {prog : Program} {input : PublicInput} {w : Witness prog}
    (h : SatisfiedBy prog input w) (occ : RowOccurrence w) :
    w.rowStates occ .pull = [w.rowSource occ] ∧
      w.rowStates occ .push = [w.rowTarget occ] ∧
      step prog (imageOf w.data).2 (w.rowSource occ) = some (w.rowTarget occ) := by
  obtain ⟨source, target, pull, push, actual⟩ := row_step_sound h occ
  simpa only [Witness.rowSource, Witness.rowTarget, pull, push, List.headD_cons] using
    And.intro pull (And.intro push actual)

/-- An execution materialized from the committed image and ordered row occurrences. -/
structure RecoveredExecution {prog : Program} (w : Witness prog) where
  /-- The memory image and exact number of recovered main transitions. -/
  trace : Trace prog
  /-- Register pairs in execution order, including the complete final pair. -/
  states : Array (Regs K)
  /-- The row occurrence used by each transition, in execution order. -/
  rows : Array (RowOccurrence w)

/-- Correctness of the returned trace, ordered registers, and exact occurrence map. -/
structure RecoveredExecution.Correct {prog : Program} {w : Witness prog}
    (input : PublicInput) (result : RecoveredExecution w) : Prop where
  /-- The returned trace satisfies the fixed-image semantics and public boundary. -/
  valid : ValidExecution prog input result.trace
  /-- The returned trace represents the committed assignment. -/
  represents : AssignmentRepresents w result.trace
  /-- There is one returned row occurrence for each main transition. -/
  rows_size : result.rows.size = result.trace.steps
  /-- Each returned row occurrence is used at most once. -/
  rows_nodup : result.rows.toList.Nodup
  /-- Registers are materialized from those rows in one pass, followed by the full final pair. -/
  states_eq : result.states = (result.rows.toList.map w.rowSource ++ [Regs.final prog]).toArray
  /-- Each returned row's endpoints are exactly its two semantic run prefixes. -/
  row_runs : ∀ j : Fin result.rows.size,
    run prog result.trace.image j.val Regs.initial = some (w.rowSource result.rows[j]) ∧
      run prog result.trace.image (j.val + 1) Regs.initial = some (w.rowTarget result.rows[j])
  /-- Each returned occurrence carries precisely its decoded singleton state messages. -/
  row_messages : ∀ j : Fin result.rows.size,
    w.rowStates result.rows[j] .pull = [w.rowSource result.rows[j]] ∧
      w.rowStates result.rows[j] .push = [w.rowTarget result.rows[j]]

/-- Recover the first complete final pair using unused explicit row endpoints and bounded fuel. -/
def recoverExecution {prog : Program} (w : Witness prog) : Option (RecoveredExecution w) := do
  if !w.occurrences.all (fun occ =>
      w.rowStates occ .pull == [w.rowSource occ] &&
      w.rowStates occ .push == [w.rowTarget occ]) then none else do
    let path ← recoverWalk w.rowSource w.rowTarget (Regs.final prog)
      w.occurrences.length w.occurrences Regs.initial
    return ⟨⟨(imageOf w.data).1, (imageOf w.data).2, path.length⟩,
      (path.map w.rowSource ++ [Regs.final prog]).toArray, path.toArray⟩

/-- Satisfied constraints recover a concrete execution with exactly the committed memory and rows. -/
theorem recoverExecution_complete {prog : Program} {input : PublicInput} {w : Witness prog}
    (hwf : WellFormedBytecode prog) (h : SatisfiedBy prog input w) :
    ∃ result, recoverExecution w = some result ∧ result.Correct input := by
  have decoded := Witness.row_decoded h
  have hpush : w.messages StatePush .push = w.occurrences.map w.rowTarget := by
    simpa only [reduceCtorEq, ite_false, (decoded _).2.1, ← List.map_eq_flatMap] using
      w.state_messages .push
  have hpull : w.messages StatePull .pull = w.occurrences.map w.rowSource := by
    simpa only [ite_true, (decoded _).1, ← List.map_eq_flatMap] using w.state_messages .pull
  have balance := h.balanced.1
  change (Regs.initial :: w.messages StatePush .push).Perm
    (Regs.final prog :: w.messages StatePull .pull) at balance
  rw [hpush, hpull] at balance
  obtain ⟨path, recovered, walk, distinct, subset⟩ := recoverWalk_complete
    w.rowSource w.rowTarget (Regs.final prog) w.occurrences.length w.occurrences Regs.initial
    le_rfl w.occurrences_nodup balance
  have nonfinal (occ : RowOccurrence w) : w.rowSource occ ≠ Regs.final prog := by
    intro equal
    exact no_row_at_sentinel hwf h occ (w.rowSource occ)
      (by rw [(decoded occ).1]; exact List.mem_cons_self) (congrArg Regs.pc equal)
  let result : RecoveredExecution w :=
    ⟨⟨(imageOf w.data).1, (imageOf w.data).2, path.length⟩,
      (path.map w.rowSource ++ [Regs.final prog]).toArray, path.toArray⟩
  refine ⟨result, ?_, ⟨⟨h.boundary, walk.execution (fun e _ => (decoded e).2.2)
    (fun e _ => nonfinal e)⟩, ⟨rfl, ?_⟩, rfl, ?_, rfl, ?_, ?_⟩⟩
  · have validRows : w.occurrences.all (fun occ =>
        w.rowStates occ .pull == [w.rowSource occ] &&
        w.rowStates occ .push == [w.rowTarget occ]) = true := by
      apply List.all_eq_true.mpr
      intro occ _
      simp only [(decoded occ).1, (decoded occ).2.1, beq_self_eq_true, Bool.and_self]
    simp only [recoverExecution, validRows, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      recovered, Option.bind_eq_bind, Option.bind_some, Option.pure_def, result]
  · refine ⟨fun j => path[j.val], ?_, ?_⟩
    · intro i j equal
      apply Fin.ext
      exact (List.Nodup.getElem_inj_iff distinct).mp equal
    · intro j
      obtain ⟨before, after⟩ := walk.run_prefixes (fun e _ => (decoded e).2.2)
        (fun e _ => nonfinal e) j.val j.isLt
      exact ⟨_, _, before, after, (decoded _).1, (decoded _).2.1⟩

  · exact distinct
  · intro j
    exact walk.run_prefixes (fun e _ => (decoded e).2.2) (fun e _ => nonfinal e) j.val
      (by simpa only [result, List.size_toArray] using j.isLt)
  · intro j
    exact ⟨(decoded _).1, (decoded _).2.1⟩

end LeanVmSecurity.Arithmetization
