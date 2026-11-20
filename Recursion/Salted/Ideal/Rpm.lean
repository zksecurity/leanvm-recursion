/-
  Recursion.Salted.Ideal.Rpm

  The salted games against an ideal permutation: the end statements of
  `RecursionStatement.Salted.Ideal`, proved, and the hypothesis at the five games.
-/

import Recursion.Salted.Ideal.Transfer
import Recursion.Salted.Ideal.Collision
import Recursion.Salted.Ideal.Bounds
import Recursion.Salted.Ideal.BatchingRom
import Recursion.Salted.Ideal.Membership
import Recursion.Salted.Ideal.Proof

/-!
# The salted games against an ideal permutation

Each end statement is `saltedExperiment_le` at the game's check, with the game's event monotone in
the answers (`Recursion/Salted/Ideal/Answers.lean`), and a two-oracle bound on the ordered log of
at most `N = Q + w` queries:

* collision and seed link (`saltedCollisionRpm`, `saltedSeedLinkRpm`): a win makes the log collide,
  at most `N · N/2^256` (`prob_hashCollides_le`);
* batching (`saltedBatchingRpm`): a win is an acceptance of the program that accepts on a bad
  batching challenge, at most `N · (batchε 17 + 5N/2^256)` (`prob_winsBatching_le`);
* membership (`saltedMembershipRpm`): a win spoils the log's goodness, at most
  `N · (membershipError + 3N/2^256)` (`prob_not_sGood_le`).

The game of a proof's challenge groups is `saltedProofRpm` (`Recursion/Salted/Ideal/Proof.lean`).
`saltedLocalGamesRpm` gathers the five, each within the hypothesis's bound
(`idealBoundsWithinHypothesis`).
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.KeccakHash LeanVM.Node
open LeanVM.Rpm Recursion.Rpm Recursion.Rom
open OracleComp OracleSpec
open scoped ENNReal

theorem isTotalQueryBound_logged {α β : Type} {A : OracleComp KeccakCalls α} {QA : ℕ}
    (hA : IsTotalQueryBound A QA) {V : α → OracleComp KeccakCalls β} {QV : ℕ}
    (hV : ∀ a, IsTotalQueryBound (V a) QV) :
    IsTotalQueryBound (A >>= fun a ↦ (fun b ↦ (a, b)) <$> V a) (QA + QV) :=
  isTotalQueryBound_bind hA fun a ↦ (isQueryBound_map_iff (V a) _ QV _ _).mpr (hV a)

/-- **The collision game against an ideal permutation.** -/
theorem saltedCollisionRpm : SaltedCollisionRpm := by
  intro G B Q hB w salt
  have h := saltedExperiment_le G B Q hB w salt (collisionCheck G salt)
    (cost_collisionCheck' G salt)
    (duplexVm_collisionCheck G salt)
    (fun r ℓ ↦ WinsCollisionWith (lookH ℓ) (lookF ℓ) G salt r.collisions)
    (fun _ _ _ hH hF hw ↦ winsCollisionWith_mono hH hF hw)
    (((Q + w : ℕ) : ℝ≥0∞) * (((Q + w : ℕ) : ℝ≥0∞) / 2 ^ 256))
    (fun A QA hA V QV hV hle ↦ (prEvent_mono _ _ _ fun y hy ↦ hashCollides_of_collision hy).trans
      (prob_hashCollides_le _ (QA + QV) (Q + w) (isTotalQueryBound_logged hA hV) hle))
  rwa [idealCollisionBound_eq] at h

/-- **The seed-link game against an ideal permutation.** -/
theorem saltedSeedLinkRpm : SaltedSeedLinkRpm := by
  intro G B Q hB w salt
  have h := saltedExperiment_le G B Q hB w salt (seedLinkCheck G salt) (cost_seedLinkCheck' G salt)
    (duplexVm_seedLinkCheck G salt)
    (fun r ℓ ↦ WinsSeedLinkWith (lookH ℓ) G salt r.seedLinks)
    (fun _ _ _ hH _ hw ↦ winsSeedLinkWith_mono hH hw)
    (((Q + w : ℕ) : ℝ≥0∞) * (((Q + w : ℕ) : ℝ≥0∞) / 2 ^ 256))
    (fun A QA hA V QV hV hle ↦ (prEvent_mono _ _ _ fun y hy ↦ hashCollides_of_seedLink hy).trans
      (prob_hashCollides_le _ (QA + QV) (Q + w) (isTotalQueryBound_logged hA hV) hle))
  rwa [idealCollisionBound_eq] at h

/-- **The batching game against an ideal permutation.** -/
theorem saltedBatchingRpm : SaltedBatchingRpm := by
  intro G B Q hB w salt
  have h := saltedExperiment_le G B Q hB w salt (batchingCheck G salt) (cost_batchingCheck' G salt)
    (duplexVm_batchingCheck G salt)
    (fun r ℓ ↦ WinsBatchingWith (lookH ℓ) (lookF ℓ) G salt r.batchings)
    (fun _ _ _ hH hF hw ↦ winsBatchingWith_mono hH hF hw)
    (((Q + w : ℕ) : ℝ≥0∞) * (LeanVM.Guest.Batch.batchε 17 + ((5 * (Q + w) : ℕ) : ℝ≥0∞) / 2 ^ 256))
    (fun A QA hA V QV hV hle ↦ prob_winsBatching_le G salt (fun a ↦ a.1.batchings) _ (Q + w)
      ((isTotalQueryBound_logged hA hV).mono hle))
  exact h.trans (idealZeroTestBound_le _ (by norm_num) _)

/-- **The membership game against an ideal permutation.** -/
theorem saltedMembershipRpm : SaltedMembershipRpm := by
  intro G B Q hB w salt
  have h := saltedExperiment_le G B Q hB w salt (matrixCheck G salt) (cost_matrixCheck' G salt)
    (duplexVm_matrixCheck G salt)
    (fun r ℓ ↦ WinsMembershipWith (lookH ℓ) (lookF ℓ) G salt r.matrices)
    (fun _ _ _ hH hF hw ↦ winsMembershipWith_mono hH hF hw)
    (((Q + w : ℕ) : ℝ≥0∞) * (membershipError + ((3 * (Q + w) : ℕ) : ℝ≥0∞) / 2 ^ 256))
    (fun A QA hA V QV hV hle ↦
      (prEvent_mono _ _ _ fun y hy ↦ not_sGood_of_winsMembership hy).trans
        (prob_not_sGood_le _ (Q + w) ((isTotalQueryBound_logged hA hV).mono hle)))
  exact h.trans (idealZeroTestBound_le _ (by norm_num) _)

/-- **The hypothesis of salted aggregation's soundness at the five games, against an ideal
permutation.** -/
theorem saltedLocalGamesRpm : SaltedLocalGamesRpm := by
  intro G B Q hB w salt S
  obtain ⟨h1, h2, h3⟩ := idealBoundsWithinHypothesis S ((Q + w : ℕ) : ℝ≥0∞) batchingError
  obtain ⟨-, -, h4⟩ := idealBoundsWithinHypothesis S ((Q + w : ℕ) : ℝ≥0∞) membershipError
  obtain ⟨-, -, h5⟩ := idealBoundsWithinHypothesis S ((Q + w : ℕ) : ℝ≥0∞) proofError
  exact ⟨(saltedCollisionRpm G B Q hB w salt).trans h1,
    (saltedSeedLinkRpm G B Q hB w salt).trans h2,
    (saltedBatchingRpm G B Q hB w salt).trans h3, (saltedMembershipRpm G B Q hB w salt).trans h4,
    (saltedProofRpm G B Q hB w salt).trans h5⟩

end Recursion.Salted
