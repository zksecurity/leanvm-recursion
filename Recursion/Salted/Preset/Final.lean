/-
  Recursion.Salted.Preset.Final

  The end statements of `RecursionStatement.Salted.Preset`, proved: lemma S1 and the four local
  games from preset edges.
-/

import Recursion.Salted.Preset.Arith
import Recursion.Salted.Ideal.Rpm

/-!
# Lemma S1 and the four games from preset edges

**`presetEdgesSimulated`** (lemma S1): for a check of the four games' shape and
`seedBlocks G ≤ w`, an event of the preset experiment is at most the event or meeting the list in
the run without preset edges of the simulation of the list (`presetExperiment_le`), whose output is
the salted experiment's (`simulatedRun_map`); meeting the list has probability at most the sum of
`prEvent_simulatedRun_meets_le`, within `presetBadBound` (`badSum_le`). For `w < seedBlocks G` no
records are checked, since `Records.evaluations` counts the seed's hash twice.

**`saltedLocalGamesPreset`**: the simulation of the list makes at most as many calls of `π` and
`π⁻¹` as the adversary (`cost_presetSimulator`), so for each salt the salted experiment of the
simulation is bounded by the game's end statement without advice (`saltedCollisionRpm`,
`saltedBatchingRpm`, `saltedMembershipRpm`, `saltedProofRpm`), and lemma S1 adds
`presetBadBound`.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.KeccakHash
open Common (PermutationEdges RandomPermutationOracles)
open OracleComp OracleSpec
open scoped ENNReal

/-- **The simulation of the list calls `π` and `π⁻¹` at most as often as the adversary.** -/
theorem cost_presetSimulator (E₀ : PermutationEdges KeccakState)
    {B : Salt × Digest → OracleComp RandomPermutationOracles Records} {Q : ℕ}
    (hB : ∀ x, Common.QueryCostAtMost (B x) Common.permutationCallCost Q) (x : Salt × Digest) :
    Common.QueryCostAtMost (presetSimulator E₀ B x) Common.permutationCallCost Q := by
  refine Common.isWeightBound_simulateQ (presetAnswers E₀) _ _ (fun t ↦ ?_) (hB x)
  rcases t with n | q
  · exact Common.isWeightBound_query (spec := RandomPermutationOracles) _ (.inl n)
  · cases q with
    | forward y =>
      simp only [presetAnswers]
      split
      · exact Common.isWeightBound_pure _ _ _
      · exact Common.isWeightBound_query (spec := RandomPermutationOracles) _ (.inr (.forward y))
    | inverse y =>
      simp only [presetAnswers]
      split
      · exact Common.isWeightBound_pure _ _ _
      · exact Common.isWeightBound_query (spec := RandomPermutationOracles) _ (.inr (.inverse y))

theorem checkShape_of_mem {G : SaltedGuest} {check : Salt → Records → OracleComp KeccakCalls Unit}
    (h : check ∈ [collisionCheck G, batchingCheck G, matrixCheck G, proofCheck G]) :
    CheckShape G check := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact checkShape_collision G
  · exact checkShape_batching G
  · exact checkShape_matrix G
  · exact checkShape_proof G

/-- **Lemma S1: the list is simulated up to the bad event.** -/
theorem presetEdgesSimulated : PresetEdgesSimulated := by
  intro G E₀ P₀ _ hE B Q hB w hrange check hcheck ev
  by_cases hw : seedBlocks G ≤ w
  swap
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z _ hz ↦ ?_) bot_le
    have := seedBlocks_le_evaluations G z.2.1
    omega
  set ev' : Salt → Records × Unit × Log → Prop := fun salt y ↦
    y.1.evaluations G ≤ w ∧ ev salt y.1 y.2.2
  have h1 := presetExperiment_le G E₀ B w check ev'
  have h3 : Pr{let z ← simulatedRun G E₀ B w check}[ev' z.1 z.2.1] =
      Pr{let z ← simulatedExperiment G E₀ B w check}[ev' z.1 z.2.1] := by
    have := congrArg (fun m ↦ Pr{let y ← m}[ev' y.1 y.2]) (simulatedRun_map G E₀ B w check)
    simpa only [prEvent_map] using this
  have h4 := prEvent_simulatedRun_meets_le G E₀ P₀ hE B Q hB w hw (checkShape_of_mem hcheck)
  have h5 := badSum_le P₀ (Q + w) (by omega)
  calc Pr{let z ← presetExperiment G E₀ B w check}[z.2.1.evaluations G ≤ w ∧ ev z.1 z.2.1 z.2.2.2]
      = Pr{let z ← presetExperiment G E₀ B w check}[ev' z.1 z.2] := rfl
    _ ≤ Pr{let z ← simulatedRun G E₀ B w check}[ev' z.1 z.2.1 ∨ Meets E₀ z.2.2] := h1
    _ ≤ Pr{let z ← simulatedRun G E₀ B w check}[ev' z.1 z.2.1] +
          Pr{let z ← simulatedRun G E₀ B w check}[Meets E₀ z.2.2] := prEvent_or_le _ _ _
    _ ≤ Pr{let z ← simulatedExperiment G E₀ B w check}[ev' z.1 z.2.1] +
          presetBadBound P₀ ((Q + w : ℕ) : ℝ≥0∞) := by
        rw [h3]
        refine add_le_add le_rfl (h4.trans ?_)
        exact_mod_cast h5

/-- An event of the experiment of the simulation over a uniform salt is at most a bound on it for
every salt. -/
theorem prEvent_simulatedExperiment_le (G : SaltedGuest) (E₀ : PermutationEdges KeccakState)
    (B : Salt × Digest → OracleComp RandomPermutationOracles Records) (w : ℕ)
    (check : Salt → Records → OracleComp KeccakCalls Unit)
    (P : Salt → (Records × Unit × Log) × PermutationTranscript → Prop) (bound : ℝ≥0∞)
    (h : ∀ salt, Pr{let z ← saltedExperiment G (presetSimulator E₀ B) salt w (check salt)}[
      P salt z] ≤ bound) :
    Pr{let z ← simulatedExperiment G E₀ B w check}[P z.1 z.2] ≤ bound := by
  unfold simulatedExperiment
  refine prEvent_bind_le_of_forall_le _ _ _ fun salt ↦ ?_
  rw [bind_pure_comp, prEvent_map]
  exact h salt

/-- **Four local games from preset edges.** -/
theorem saltedLocalGamesPreset : SaltedLocalGamesPreset := by
  intro G E₀ P₀ hpp hE B Q hB w hrange e
  have hB' := cost_presetSimulator E₀ hB
  have key : ∀ check ∈ [collisionCheck G, batchingCheck G, matrixCheck G, proofCheck G],
      ∀ (ev : Salt → Records → Log → Prop) (bound : ℝ≥0∞),
        (∀ salt, Pr{let z ← saltedExperiment G (presetSimulator E₀ B) salt w (check salt)}[
          z.1.1.evaluations G ≤ w ∧ ev salt z.1.1 z.1.2.2] ≤ bound) →
        Pr{let z ← presetExperiment G E₀ B w check}[
          z.2.1.evaluations G ≤ w ∧ ev z.1 z.2.1 z.2.2.2] ≤ bound + presetBadBound P₀ e :=
    fun check hc ev bound hb ↦
      (presetEdgesSimulated G E₀ P₀ hpp hE B Q hB w hrange check hc ev).trans
      (add_le_add (prEvent_simulatedExperiment_le G E₀ B w check
        (fun salt z ↦ z.1.1.evaluations G ≤ w ∧ ev salt z.1.1 z.1.2.2) bound hb) le_rfl)
  exact ⟨key _ (by simp) (fun salt r ℓ ↦ WinsCollisionWith (lookH ℓ) (lookF ℓ) G salt r.collisions)
      _ fun salt ↦ saltedCollisionRpm G _ Q hB' w salt,
    key _ (by simp) (fun salt r ℓ ↦ WinsBatchingWith (lookH ℓ) (lookF ℓ) G salt r.batchings)
      _ fun salt ↦ saltedBatchingRpm G _ Q hB' w salt,
    key _ (by simp) (fun salt r ℓ ↦ WinsMembershipWith (lookH ℓ) (lookF ℓ) G salt r.matrices)
      _ fun salt ↦ saltedMembershipRpm G _ Q hB' w salt,
    key _ (by simp) (fun salt r ℓ ↦ WinsProofWith (lookH ℓ) (lookF ℓ) G salt r.proofs)
      _ fun salt ↦ saltedProofRpm G _ Q hB' w salt⟩

end Recursion.Salted
