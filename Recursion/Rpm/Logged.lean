/-
  Recursion.Rpm.Logged

  The random-oracle experiment of the transfer, with the adversary's cache, read on the ordered
  log.
-/

import Recursion.Rpm.Transcript
import RecursionStatement.Ideal
import Recursion.Rom.List
import Recursion.Rom.Hits
import LeanVM.Protocol.EndToEnd.Sound.Statements

/-!
# The transfer's random-oracle experiment on the log

`rpmT_le_rom` ends at the experiment `(simulateQ randomOracle A').run ∅ >>= …`, whose event reads
the adversary's output, the computation's result and the adversary's cache. `roExpT_eq_logged`:
it is the two-stage run against leanVM's logged oracle (`loggedRO`), the adversary's cache its log.
`logged2T_final`: the two-stage logged run is the logged run of the composition.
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

end Recursion.Rpm
