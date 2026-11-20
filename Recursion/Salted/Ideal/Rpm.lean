/-
  Recursion.Salted.Ideal.Rpm

  The four salted games against an ideal permutation: the end statements of
  `RecursionStatement.Salted.Ideal`, proved.
-/

import Recursion.Salted.Ideal.Transfer
import Recursion.Salted.Ideal.Collision
import Recursion.Salted.Ideal.Bounds
import Recursion.Salted.Ideal.BatchingRom

/-!
# The salted games against an ideal permutation

Each end statement is `saltedExperiment_le` at the game's check, with the game's event monotone in
the answers (`Recursion/Salted/Ideal/Answers.lean`), and a two-oracle bound on the ordered log of
at most `N = Q + w` queries:

* collision and seed link (`saltedCollisionRpm`, `saltedSeedLinkRpm`): a win makes the log collide,
  at most `N · N/2^256` (`prob_hashCollides_le`);
* batching (`saltedBatchingRpm`): a win is an acceptance of the program that accepts on a bad
  batching challenge, at most `N · (batchε 17 + 5N/2^256)` (`prob_winsBatching_le`).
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
  have h := saltedExperiment_le G B Q hB w salt (collisionCheck G salt) (cost_collisionCheck' G salt)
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

end Recursion.Salted
