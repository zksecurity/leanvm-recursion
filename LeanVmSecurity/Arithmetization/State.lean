/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Arithmetization.Statement

@[expose] public section

namespace LeanVmSecurity.Arithmetization

open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- All row occurrences retain their table and index, including identical rows. -/
def Witness.occurrences {prog : Program} (w : Witness prog) : List (RowOccurrence w) :=
  opcodes.flatMap fun op ↦ (List.finRange (w.rows op).length).map (Sigma.mk op)

/-- Distinct table/index pairs occur exactly once in the occurrence list. -/
theorem Witness.occurrences_nodup {prog : Program} (w : Witness prog) : w.occurrences.Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro op _
    apply (List.nodup_finRange _).map
    intro i j hij
    cases hij
    rfl
  · have hops : opcodes.Nodup := by decide
    apply hops.imp
    intro a b hab x hx hy
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hy
    exact hab (congrArg Sigma.fst (hi.trans hj.symm))

/-- Every actual table row has its own occurrence. -/
theorem Witness.mem_occurrences {prog : Program} (w : Witness prog) (occ : RowOccurrence w) :
    occ ∈ w.occurrences := by
  rcases occ with ⟨op, j⟩
  exact List.mem_flatMap.mpr ⟨op, by cases op <;> simp [opcodes],
    List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩

/-- Indexed row enumeration preserves flat-map messages. -/
theorem flatMap_indexed {α β : Type*} (rows : List α) (f : α → List β) :
    (List.finRange rows.length).flatMap (fun i ↦ f rows[i]) = rows.flatMap f := by
  have hm : (List.finRange rows.length).map (fun i ↦ rows[i]) = rows := by
    rw [← List.ofFn_eq_map]
    simp only [Fin.getElem_fin, List.ofFn_getElem]
  rw [← List.flatMap_map, hm]

/-- The state messages are exactly the concatenation over indexed row occurrences. -/
theorem Witness.state_messages {prog : Program} (w : Witness prog)
    (direction : Channel.Direction) :
    w.messages (if direction = .pull then StatePull else StatePush) direction =
      w.occurrences.flatMap (fun occ ↦ w.rowStates occ direction) := by
  rw [w.messages_eq_flatMap]
  simp only [Witness.occurrences, List.flatMap_assoc, List.flatMap_map]
  congr 1
  funext op
  change _ = (List.finRange (w.rows op).length).flatMap (fun i ↦
    w.rowMessages op (w.rows op)[i] (if direction = .pull then StatePull else StatePush) direction)
  exact (flatMap_indexed (w.rows op) (fun row ↦ w.rowMessages op row
    (if direction = .pull then StatePull else StatePush) direction)).symm

/-- A walk of real nonfinal steps is an exact VM run. -/
theorem EdgeWalk.execution {ι : Type*} {κ : ℕ} {prog : Program} {mem : MemImage κ}
    {source target : ι → Regs K} {a b : Regs K} {path : List ι}
    (hw : EdgeWalk source target a b path)
    (hstep : ∀ e ∈ path, step prog mem (source e) = some (target e))
    (hn : ∀ e ∈ path, source e ≠ Regs.final prog) :
    run prog mem path.length a = some b := by
  induction path generalizing a with
  | nil => exact congrArg some hw
  | cons e es ih =>
    obtain ⟨rfl, ht⟩ := hw
    rw [List.length_cons, run_succ_of_ne (hn e (by simp)), hstep e (by simp), Option.bind_eq_bind, Option.bind_some]
    exact ih ht (fun x hx ↦ hstep x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ hn x (List.mem_cons_of_mem _ hx))

/-- Every indexed edge of a walk is the corresponding pair of exact run prefixes. -/
theorem EdgeWalk.run_prefixes {ι : Type*} {κ : ℕ} {prog : Program} {mem : MemImage κ}
    {source target : ι → Regs K} {a b : Regs K} {path : List ι}
    (hw : EdgeWalk source target a b path)
    (hstep : ∀ e ∈ path, step prog mem (source e) = some (target e))
    (hn : ∀ e ∈ path, source e ≠ Regs.final prog) :
    ∀ j (hj : j < path.length),
      run prog mem j a = some (source path[j]) ∧
      run prog mem (j + 1) a = some (target path[j]) := by
  induction path generalizing a with
  | nil => simp
  | cons e es ih =>
    obtain ⟨rfl, ht⟩ := hw
    intro j hj
    cases j with
    | zero =>
      refine ⟨rfl, ?_⟩
      rw [run_succ_of_ne (hn e (by simp)), hstep e (by simp), Option.bind_eq_bind, Option.bind_some]
      rfl
    | succ j =>
      have htail := ih ht (fun x hx ↦ hstep x (List.mem_cons_of_mem _ hx))
        (fun x hx ↦ hn x (List.mem_cons_of_mem _ hx)) j (by simpa using hj)
      simpa only [List.getElem_cons_succ, run_succ_of_ne (hn e (by simp)),
        hstep e (by simp), Option.bind_eq_bind, Option.bind_some] using htail

end LeanVmSecurity.Arithmetization
