/-
  Recursion.Rpm.Bridge

  The random-oracle experiment of leanVM's transfer (`romStep`), for a computation that keeps its
  outputs, read on the ordered log.
-/

import Recursion.Rom.List
import RecursionStatement.Ideal
import LeanVM.Protocol.Rpm.Generic

/-!
# From the transfer's experiment to the ordered log

leanVM's transfer to the random-oracle model (`Rpm.detRun_le_rom`) ends at the experiment
`(simulateQ randomOracle A').run ∅ >>= romStep V`, whose event reads the adversary's output and
`V`'s. `romStep_le_logged`: such an event is at most an event of the ordered log of the same run,
if every outcome of `V` that the event allows forces it when `V` is answered from the log
(`simulateQ_look_of_mem_support`).
-/

namespace Recursion.Rpm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom
open LeanVM.Rpm
open OracleComp OracleSpec
open scoped ENNReal

/-- **The transfer's experiment, on the ordered log.** -/
theorem romStep_le_logged {α β : Type} (A : OracleComp KeccakCalls α)
    (V : α → OracleComp KeccakCalls β) (E : α × β → Prop) (G : α → Log → Prop)
    (hEG : ∀ a b ℓ, simulateQ (lookImpl ℓ) (V a) = some b → E (a, b) → G a ℓ) :
    Pr{let z ← (simulateQ KeccakCalls.randomOracle A).run ∅ >>= romStep V}[E z] ≤
      Pr{let w ← (simulateQ loggedRO (A >>= fun a ↦ (fun b ↦ (a, b)) <$> V a)).run []}[
        G w.1.1 w.2] := by
  have e : (simulateQ KeccakCalls.randomOracle A).run ∅ >>= romStep V =
      (fun r ↦ r.1) <$> (simulateQ KeccakCalls.randomOracle
        (A >>= fun a ↦ (fun b ↦ (a, b)) <$> V a)).run ∅ := by
    rw [Rom.run_simulateQ_bind, map_bind]
    refine bind_congr fun p ↦ ?_
    simp only [romStep, simulateQ_map, StateT.run_map, Functor.map_map]
  rw [e, prEvent_map]
  rw [prEvent_run_randomOracle_eq_loggedRO (A >>= fun a ↦ (fun b ↦ (a, b)) <$> V a)
    (fun r _ ↦ E r)]
  refine prEvent_mono_of_support _ _ _ fun w hw hE ↦ ?_
  have h := (simulateQ_look_of_mem_support _ [] w hw).2 w.2 (List.prefix_refl _)
  rw [simulateQ_bind] at h
  obtain ⟨a, -, h⟩ := Option.bind_eq_some_iff.mp h
  rw [simulateQ_map] at h
  obtain ⟨b, hb, hab⟩ := Option.map_eq_some_iff.mp h
  rw [← hab] at hE ⊢
  exact hEG a b w.2 hb hE

variable {X : Type}

end Recursion.Rpm
