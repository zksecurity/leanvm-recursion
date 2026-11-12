/-
  Recursion.Rpm.ListCollision

  The collision among the listed inputs in the random-permutation model, the list the Keccak-256
  evaluations of the adversary's transcript.
-/

import Recursion.Rpm.Logged
import Recursion.Rpm.Hashes

/-!
# The list's collision in the random-permutation model

An adversary with coins, querying `π` and `π⁻¹` at most `Q` times, outputs programs. The list of
hash inputs is its own transcript's, read as leanVM's extractor reads it: the inputs of its
Keccak-256 evaluations (`keccakEvaluationsOfTranscript`), with their digests as the answers. The
experiment hashes the IV inputs of the first `N` programs whose IV input has at most `b` bytes.
**`listCollision_rpm`**: the probability that, for one of them, the IV input and the listed inputs
hold two different inputs with one answer (`Collision`, at the answers of the evaluations and the
experiment's hashes) is at most

  `(Q + N) · failBound leanVmSeeds (Q + N) + rpmError (Q + N · (b / 136 + 1))`.
-/

namespace Recursion.Rpm

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Rpm Recursion.Rom
open OracleComp OracleSpec
open scoped ENNReal

/-- The inputs of a transcript's Keccak-256 evaluations, the list leanVM's extractor reads. -/
def transcriptInputs (T : PermutationTranscript) : List Bytes :=
  (keccakEvaluationsOfTranscript T).map (·.1)

/-- The answers the experiment reads: its hashes, then the transcript's evaluations. -/
def viewAnswers (xs : List Bytes) (ds : List Digest) (T : PermutationTranscript) :
    Bytes → Option Digest :=
  fun x ↦ (answersOf xs ds x).or (lookupEvaluation (keccakEvaluationsOfTranscript T) x)

/-- The first `N` programs whose IV input has at most `b` bytes. -/
def shortPrograms (b N : ℕ) (ps : List LeanIsaProgram) : List LeanIsaProgram :=
  (ps.take N).filter fun p ↦ decide ((ivInput p).length ≤ b)

theorem mem_inputs_iff (P : List (Bytes × Digest)) (x : Bytes) :
    x ∈ P.map (·.1) ↔ lookupEvaluation P x ≠ none := by
  simp only [lookupEvaluation, ne_eq, Option.map_eq_none_iff, List.find?_eq_none, not_forall,
    decide_eq_true_eq, not_not, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩

/-- **The list's collision in the random-permutation model.** -/
theorem listCollision_rpm (b : ℕ)
    (B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) (List LeanIsaProgram))
    (Q : ℕ) (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) (N : ℕ) :
    Pr{let z ← runAdversaryThen B (fun ps ↦ hashEach ((shortPrograms b N ps).map ivInput))}[
      ∃ prog ∈ shortPrograms b N z.1.1,
        Collision prog (viewAnswers ((shortPrograms b N z.1.1).map ivInput) z.1.2 z.2)
          (transcriptInputs z.2)] ≤
      (Q + N : ℕ) * failBound leanVmSeeds (Q + N) + rpmError (Q + N * (b / 136 + 1)) := by
  set V := fun ps : List LeanIsaProgram ↦ hashEach ((shortPrograms b N ps).map ivInput)
  set E := fun (ps : List LeanIsaProgram) (ds : List Digest) (t : Bytes → Option Digest) ↦
    ∃ prog ∈ shortPrograms b N ps, ∃ x, (x = ivInput prog ∨ t x ≠ none) ∧ ∃ y,
      (y = ivInput prog ∨ t y ≠ none) ∧ x ≠ y ∧ ∃ d,
        (answersOf ((shortPrograms b N ps).map ivInput) ds x).or (t x) = some d ∧
        (answersOf ((shortPrograms b N ps).map ivInput) ds y).or (t y) = some d
  have hlen : ∀ ps, ((shortPrograms b N ps).map ivInput).length ≤ N := fun ps ↦ by
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (List.length_take_le N ps)
  have hcost : ∀ ps, Common.QueryCostAtMost (V ps) hashBlocks (N * (b / 136 + 1)) := fun ps ↦
    (cost_hashEach b _ fun x hx ↦ by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      simpa using (List.mem_filter.mp hp).2).mono (Nat.mul_le_mul_right _ (hlen ps))
  obtain ⟨A', hA', h1⟩ := rpmT_le_rom B Q hB V (fun _ ↦ duplexVm_hashEach _) _ hcost E
  have hmem : ∀ {prog : LeanIsaProgram} {T : PermutationTranscript} {u : Bytes},
      u ∈ ivInput prog :: transcriptInputs T →
        u = ivInput prog ∨ lookupEvaluation (keccakEvaluationsOfTranscript T) u ≠ none := by
    intro prog T u hu
    rcases List.mem_cons.mp hu with hu | hu
    · exact Or.inl hu
    · exact Or.inr ((mem_inputs_iff _ _).mp hu)
  refine le_trans (prEvent_mono _ _ _ fun z ⟨prog, hp, x, hx, y, hy, hne, d, hxd, hyd⟩ ↦
    ⟨prog, hp, x, hmem hx, y, hmem hy, hne, d, hxd, hyd⟩) (h1.trans (add_le_add ?_ le_rfl))
  refine roExpT_le_fail A' Q hA' V N (fun ps ↦ (isTotalQueryBound_hashEach _).mono (hlen ps))
    (fun ps ds c ↦ E ps ds fun m ↦ c (.inl m)) fun ps ds ℓA ℓ hpre hl ⟨_, _, x, _, y, _, hne, d, hxd, hyd⟩ ↦ ?_
  have hview : ∀ {u : Bytes}, (answersOf ((shortPrograms b N ps).map ivInput) ds u).or
      ((cacheOf ℓA) (.inl u)) = some d → lookH ℓ u = some d := by
    intro u hu
    rcases ha : answersOf ((shortPrograms b N ps).map ivInput) ds u with _ | d'
    · rw [ha] at hu
      exact lookH_of_prefix hpre hu
    · rw [ha] at hu
      cases hu
      exact lookH_of_answersOf hl ha
  exact fail_of_two leanVmSeeds hne (hview hxd) (hview hyd)

end Recursion.Rpm
