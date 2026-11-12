/-
  Recursion.Rpm.Logged

  The random-oracle experiment of the transfer, with the adversary's cache, read on the ordered
  log; and a failure bound for events of it.
-/

import Recursion.Rpm.Transcript
import Recursion.Rom.Collision

/-!
# The transfer's random-oracle experiment on the log

`rpmT_le_rom` ends at the experiment `(simulateQ randomOracle A').run ∅ >>= …`, whose event reads
the adversary's output, the computation's result and the adversary's cache. `roExpT_eq_logged`:
it is the two-stage run against leanVM's logged oracle (`loggedRO`), the adversary's cache its log.
`roExpT_le_fail`: an event that, on every outcome, makes the final log fail is at most leanVM's
failure bound at the total budget.
-/

namespace Recursion.Rpm

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd.Sound Recursion.Rom
open OracleComp OracleSpec
open scoped ENNReal

variable {α β : Type}

/-- The two-stage logged run: the adversary from the empty log, then the computation from its log;
the adversary's output and log, the computation's result and the final log. -/
noncomputable def logged2T (A : OracleComp KeccakCalls α) (V : α → OracleComp KeccakCalls β) :
    ProbComp ((α × Log) × (β × Log)) :=
  (simulateQ loggedRO A).run [] >>= fun p ↦ (fun r ↦ (p, r)) <$> (simulateQ loggedRO (V p.1)).run p.2

/-- **The transfer's random-oracle experiment, on the log.** -/
theorem roExpT_eq_logged (A : OracleComp KeccakCalls α) (V : α → OracleComp KeccakCalls β) :
    ((simulateQ KeccakCalls.randomOracle A).run ∅ >>= fun p ↦
        (fun v ↦ (p.1, v, p.2)) <$> (simulateQ KeccakCalls.randomOracle (V p.1)).run' p.2) =
      (fun w ↦ (w.1.1, w.2.1, cacheOf w.1.2)) <$> logged2T A V := by
  rw [← map_run_simulateQ_loggedRO_nil, bind_map_left, logged2T, map_bind]
  refine bind_congr fun p ↦ ?_
  rw [StateT.run'_eq, ← map_run_simulateQ_loggedRO, Functor.map_map, Functor.map_map,
    Functor.map_map]

/-- The two-stage logged run is the logged run of the composition. -/
theorem logged2T_final (A : OracleComp KeccakCalls α) (V : α → OracleComp KeccakCalls β) :
    (fun w ↦ (w.1.1, w.2.2)) <$> logged2T A V =
      (fun z ↦ (z.1.1, z.2)) <$>
        (simulateQ loggedRO (A >>= fun a ↦ (fun b ↦ (a, b)) <$> V a)).run [] := by
  rw [Rom.run_simulateQ_bind, logged2T, map_bind, map_bind]
  refine bind_congr fun p ↦ ?_
  rw [simulateQ_map, StateT.run_map, Functor.map_map, Functor.map_map]

/-- **An event that makes the final log fail** has at most leanVM's failure bound. -/
theorem roExpT_le_fail (A : OracleComp KeccakCalls α) (QA : ℕ) (hA : IsTotalQueryBound A QA)
    (V : α → OracleComp KeccakCalls β) (QV : ℕ) (hV : ∀ a, IsTotalQueryBound (V a) QV)
    (E : α → β → KeccakCalls.QueryCache → Prop)
    (hE : ∀ a v ℓA ℓ, ℓA <+: ℓ → simulateQ (lookImpl ℓ) (V a) = some v →
      E a v (cacheOf ℓA) → Fail leanVmSeeds ℓ) :
    Pr{let y ← (simulateQ KeccakCalls.randomOracle A).run ∅ >>= fun p ↦
        (fun v ↦ (p.1, v, p.2)) <$> (simulateQ KeccakCalls.randomOracle (V p.1)).run' p.2}[
      E y.1 y.2.1 y.2.2] ≤ (QA + QV : ℕ) * failBound leanVmSeeds (QA + QV) := by
  rw [roExpT_eq_logged, prEvent_map]
  have h := failure_rom leanVmSeeds A QA hA V QV hV
  have e := congrArg (fun d ↦ Pr{let z ← d}[Fail leanVmSeeds z.2]) (logged2T_final A V)
  simp only [prEvent_map] at e
  rw [← e] at h
  refine (prEvent_mono_of_support _ _ _ fun w hw hEw ↦ ?_).trans h
  rw [logged2T, mem_support_bind_iff] at hw
  obtain ⟨p, -, hw⟩ := hw
  rw [support_map] at hw
  obtain ⟨r, hr, rfl⟩ := hw
  obtain ⟨hpre, hlook⟩ := simulateQ_look_of_mem_support (V p.1) p.2 r hr
  exact hE p.1 r.1 p.2 r.2 hpre (hlook r.2 (List.prefix_refl _)) hEw

end Recursion.Rpm
