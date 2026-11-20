/-
  RecursionStatement.Salted.Ideal

  The five local games of the salted leanVM against an ideal permutation, for adversaries without
  advice: the experiment, one end statement per game, and the hypothesis of salted aggregation's
  soundness at these games.
-/

module

public import RecursionStatement.Salted.Generic
public import RecursionStatement.Salted.Checks
public import RecursionStatement.Salted.Statement
public import RecursionStatement.Ideal

/-!
# The salted local games against an ideal permutation

The model is leanVM's random-permutation model (`Rpm.runAdversaryThen`): `π` is a lazily sampled
permutation of Keccak states, Keccak-256 is the sponge over `π` and Keccak-f[1600] is `π`.

**The experiment** (`saltedExperiment G B salt w check`), for a salted guest `G`, an adversary `B`,
a salt and a number of evaluations `w`:

1. the seed of the salt is computed, Keccak-256 over `π` of the salt's string, and the adversary
   runs on the salt and the seed with coins and queries to `π` and `π⁻¹` (`seededAdversary`); it
   outputs records (`Records`);
2. records whose check takes more than `w` evaluations of Keccak-f[1600] (`Records.evaluations`)
   are not checked; the others are checked by the game's part of `Records.check`, the seed then the
   game's records' checks of `RecursionStatement/Salted/Checks.lean` (`collisionCheck`,
   `seedLinkCheck`, `batchingCheck`, `matrixCheck`, `proofCheck`), and the experiment keeps the
   answers the check was given (`withLog`).

The event is that the records' evaluations are at most `w` and the game is won at the answers the
check was given (`RecursionStatement/Salted/Generic.lean`; with Keccak's answers these are the
games of `RecursionStatement/Salted/Games.lean`, `SaltedGamesWithAnswersAtKeccak`). An adversary
of `Q` calls of `π` and `π⁻¹` and the check together call `π` at most `Q + w` times: the seed's
hash is counted twice in `Records.evaluations`, once for the experiment's first step and once for
the check's.

**The five end statements**, for every guest, adversary of at most `Q` calls of `π` and `π⁻¹` on
every input, `w` and salt, with `e = Q + w`:

* `SaltedCollisionRpm`: the collision game, at most `idealCollisionBound e`,
  `e²·2^-256 + e²·2^-508`;
* `SaltedSeedLinkRpm`: the seed-link game, at most `idealCollisionBound e`;
* `SaltedBatchingRpm`: the batching game, at most `idealZeroTestBound batchingError e`,
  `e·δ + 7e²·2^-256 + e²·2^-508` at leanVM's `batchε 17`;
* `SaltedMembershipRpm`: the membership game, at most `idealZeroTestBound membershipError e`;
* `SaltedProofRpm`: the game of a proof's challenge groups, at most
  `idealZeroTestBound proofError e`, at the density `2^-128` of its two events: a group without an
  opening whose challenges are bad on its boundary, and an unsupported member or residual that
  passes a query group.

A bound for every salt is a bound for a uniformly random salt.

**The hypothesis at these games** (`SaltedLocalGamesRpm`): with `e = Q + w` and any bit length `S`,
the five probabilities are at most the bounds of the hypothesis of `SaltedAggregationSoundness`,
`collisionBound S e`, `seedLinkBound S e` and `zeroTestBound δ S e` at the game's density. It
follows from the five end statements and the comparison of the bounds
(`IdealBoundsWithinHypothesis`): each ideal bound is at most the hypothesis's bound at the same
`e` and every `S`. In the hypothesis `e` is a program's budget over the steps of one evaluation plus
the most evaluations of checking its records; here `Q` is the adversary's calls of `π` and `π⁻¹` and
`w` bounds the evaluations of checking its records.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.KeccakHash LeanVM.Node
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/-! ## The experiment -/

/-- **The adversary on a salt**: the salt's seed, Keccak-256 over `π` of the salt's `32` bytes and
the guest's IV input, then the adversary `B` on the salt and the seed. -/
def seededAdversary (G : SaltedGuest)
    (B : Salt × Digest → OracleComp Common.RandomPermutationOracles Records) (salt : Salt) :
    OracleComp Common.RandomPermutationOracles Records := do
  let seed ← keccak256With Common.queryPermutation (digestBytes salt ++ ivInput G.program)
  B (salt, seed)

/-- **The collision check** for a salt: the seed, then the collision records' checks. -/
def collisionCheck (G : SaltedGuest) (salt : Salt) (r : Records) : OracleComp KeccakCalls Unit := do
  let seed ← callKeccak256 (digestBytes salt ++ ivInput G.program)
  let _ ← r.collisions.mapM (CollisionRecord.check seed)
  pure ()

/-- **The seed-link check** for a salt: the seed, then the seed-link records' checks. -/
def seedLinkCheck (G : SaltedGuest) (salt : Salt) (r : Records) : OracleComp KeccakCalls Unit := do
  let seed ← callKeccak256 (digestBytes salt ++ ivInput G.program)
  let _ ← r.seedLinks.mapM (SeedLinkRecord.check seed)
  pure ()

/-- **The batching check** for a salt: the seed, then the batching records' checks. -/
def batchingCheck (G : SaltedGuest) (salt : Salt) (r : Records) : OracleComp KeccakCalls Unit := do
  let seed ← callKeccak256 (digestBytes salt ++ ivInput G.program)
  let _ ← r.batchings.mapM (BatchingRecord.check seed)
  pure ()

/-- **The matrix check** for a salt: the seed, then the matrix records' checks. -/
def matrixCheck (G : SaltedGuest) (salt : Salt) (r : Records) : OracleComp KeccakCalls Unit := do
  let seed ← callKeccak256 (digestBytes salt ++ ivInput G.program)
  let _ ← r.matrices.mapM (MatrixRecord.check seed)
  pure ()

/-- **The proof check** for a salt: the seed, then the proof records' check. -/
def proofCheck (G : SaltedGuest) (salt : Salt) (r : Records) : OracleComp KeccakCalls Unit := do
  let seed ← callKeccak256 (digestBytes salt ++ ivInput G.program)
  let _ ← ProofRecords.check G.program seed r.proofs
  pure ()

/-- **The check within `w` evaluations**: records of at most `w` evaluations are checked, with the
answers the check is given kept; the others are not. -/
def checkWithin (G : SaltedGuest) (w : ℕ) (check : Records → OracleComp KeccakCalls Unit)
    (r : Records) : OracleComp KeccakCalls (Unit × Log) :=
  if r.evaluations G ≤ w then withLog (check r) else pure ((), [])

/-- **The salted experiment**: the adversary on the salt and its seed against `π`, then the check
within `w` evaluations of its records, with Keccak-256 the sponge over `π` and Keccak-f[1600] `π`.
The records, the answers the check was given, and the adversary's transcript. -/
noncomputable def saltedExperiment (G : SaltedGuest)
    (B : Salt × Digest → OracleComp Common.RandomPermutationOracles Records) (salt : Salt) (w : ℕ)
    (check : Records → OracleComp KeccakCalls Unit) :
    ProbComp ((Records × Unit × Log) × PermutationTranscript) :=
  Rpm.runAdversaryThen (seededAdversary G B salt) (checkWithin G w check)

/-! ## The bounds -/

/-- **The collision bound against an ideal permutation** at `e` calls of `π`:
`e²·2^-256 + e²·2^-508`, the bound of the two random functions and the transfer's term. -/
noncomputable def idealCollisionBound (e : ℝ≥0∞) : ℝ≥0∞ :=
  e ^ 2 * 2⁻¹ ^ 256 + e ^ 2 * 2⁻¹ ^ 508

/-- **The zero-testing bound against an ideal permutation** at the density `δ` and `e` calls of
`π`: `e·δ + 7e²·2^-256 + e²·2^-508`, the bound of the two random functions and the transfer's
term. -/
noncomputable def idealZeroTestBound (δ e : ℝ≥0∞) : ℝ≥0∞ :=
  e * δ + 7 * e ^ 2 * 2⁻¹ ^ 256 + e ^ 2 * 2⁻¹ ^ 508

/-! ## The end statements -/

/-- **The collision game against an ideal permutation**: for every salted guest, adversary of at
most `Q` calls of `π` and `π⁻¹` on every salt and seed, `w` and salt, the records have at most `w`
evaluations and win the collision game at the answers of their check with probability at most
`(Q + w)²·2^-256 + (Q + w)²·2^-508`. It is at most `collisionBound S (Q + w)`, the hypothesis's
bound, for every `S`. -/
def SaltedCollisionRpm : Prop :=
  ∀ (G : SaltedGuest) (B : Salt × Digest → OracleComp Common.RandomPermutationOracles Records)
    (Q : ℕ), (∀ x, Common.QueryCostAtMost (B x) Common.permutationCallCost Q) →
    ∀ (w : ℕ) (salt : Salt),
      Pr{let z ← saltedExperiment G B salt w (collisionCheck G salt)}[
        z.1.1.evaluations G ≤ w ∧
          WinsCollisionWith (lookH z.1.2.2) (lookF z.1.2.2) G salt z.1.1.collisions] ≤
        idealCollisionBound ((Q + w : ℕ) : ℝ≥0∞)

/-- **The seed-link game against an ideal permutation**: as `SaltedCollisionRpm`, for the seed-link
game, with the same bound. It is at most `seedLinkBound S (Q + w)`, the hypothesis's bound, for
every `S`. -/
def SaltedSeedLinkRpm : Prop :=
  ∀ (G : SaltedGuest) (B : Salt × Digest → OracleComp Common.RandomPermutationOracles Records)
    (Q : ℕ), (∀ x, Common.QueryCostAtMost (B x) Common.permutationCallCost Q) →
    ∀ (w : ℕ) (salt : Salt),
      Pr{let z ← saltedExperiment G B salt w (seedLinkCheck G salt)}[
        z.1.1.evaluations G ≤ w ∧
          WinsSeedLinkWith (lookH z.1.2.2) G salt z.1.1.seedLinks] ≤
        idealCollisionBound ((Q + w : ℕ) : ℝ≥0∞)

/-- **The batching game against an ideal permutation**: as `SaltedCollisionRpm`, for the batching
game, with the bound `(Q + w)·δ + 7(Q + w)²·2^-256 + (Q + w)²·2^-508` at the batching error `δ`,
leanVM's `batchε 17`. It is at most `zeroTestBound batchingError S (Q + w)`, the hypothesis's bound,
for every `S`. -/
def SaltedBatchingRpm : Prop :=
  ∀ (G : SaltedGuest) (B : Salt × Digest → OracleComp Common.RandomPermutationOracles Records)
    (Q : ℕ), (∀ x, Common.QueryCostAtMost (B x) Common.permutationCallCost Q) →
    ∀ (w : ℕ) (salt : Salt),
      Pr{let z ← saltedExperiment G B salt w (batchingCheck G salt)}[
        z.1.1.evaluations G ≤ w ∧
          WinsBatchingWith (lookH z.1.2.2) (lookF z.1.2.2) G salt z.1.1.batchings] ≤
        idealZeroTestBound batchingError ((Q + w : ℕ) : ℝ≥0∞)

/-- **The membership game against an ideal permutation**: as `SaltedCollisionRpm`, for the
membership game, with the bound `(Q + w)·δ + 7(Q + w)²·2^-256 + (Q + w)²·2^-508` at the membership
error `δ`. It is at most `zeroTestBound membershipError S (Q + w)`, the hypothesis's bound, for
every `S`. -/
def SaltedMembershipRpm : Prop :=
  ∀ (G : SaltedGuest) (B : Salt × Digest → OracleComp Common.RandomPermutationOracles Records)
    (Q : ℕ), (∀ x, Common.QueryCostAtMost (B x) Common.permutationCallCost Q) →
    ∀ (w : ℕ) (salt : Salt),
      Pr{let z ← saltedExperiment G B salt w (matrixCheck G salt)}[
        z.1.1.evaluations G ≤ w ∧
          WinsMembershipWith (lookH z.1.2.2) (lookF z.1.2.2) G salt z.1.1.matrices] ≤
        idealZeroTestBound membershipError ((Q + w : ℕ) : ℝ≥0∞)

/-- **The game of a proof's challenge groups against an ideal permutation**: as
`SaltedCollisionRpm`, for the game of a proof's challenge groups, with the bound
`(Q + w)·δ + 7(Q + w)²·2^-256 + (Q + w)²·2^-508` at the density `δ = proofError`, `2^-128`. It is at
most `zeroTestBound proofError S (Q + w)`, the hypothesis's bound, for every `S`. -/
def SaltedProofRpm : Prop :=
  ∀ (G : SaltedGuest) (B : Salt × Digest → OracleComp Common.RandomPermutationOracles Records)
    (Q : ℕ), (∀ x, Common.QueryCostAtMost (B x) Common.permutationCallCost Q) →
    ∀ (w : ℕ) (salt : Salt),
      Pr{let z ← saltedExperiment G B salt w (proofCheck G salt)}[
        z.1.1.evaluations G ≤ w ∧
          WinsProofWith (lookH z.1.2.2) (lookF z.1.2.2) G salt z.1.1.proofs] ≤
        idealZeroTestBound proofError ((Q + w : ℕ) : ℝ≥0∞)

/-! ## The hypothesis at these games -/

/-- **The ideal bounds are within the hypothesis's**: for every `S` and `e`, the collision bound is
at most `collisionBound S e` and `seedLinkBound S e`, and the zero-testing bound at a density `δ` is
at most `zeroTestBound δ S e`. -/
def IdealBoundsWithinHypothesis : Prop :=
  ∀ (S : ℕ) (e δ : ℝ≥0∞),
    idealCollisionBound e ≤ collisionBound S e ∧ idealCollisionBound e ≤ seedLinkBound S e ∧
      idealZeroTestBound δ e ≤ zeroTestBound δ S e

/-- **The hypothesis of salted aggregation's soundness at the five games, against an ideal
permutation**: for every salted guest, adversary of at most `Q` calls of `π` and `π⁻¹` on every
salt and seed, `w`, salt and `S`, with `e = Q + w`, the records have at most `w` evaluations and win
the collision game with probability at most `collisionBound S e`, the seed-link game at most
`seedLinkBound S e`, the batching game at most `zeroTestBound batchingError S e`, the membership
game at most `zeroTestBound membershipError S e`, and the game of a proof's challenge groups at most
`zeroTestBound proofError S e`. -/
def SaltedLocalGamesRpm : Prop :=
  ∀ (G : SaltedGuest) (B : Salt × Digest → OracleComp Common.RandomPermutationOracles Records)
    (Q : ℕ), (∀ x, Common.QueryCostAtMost (B x) Common.permutationCallCost Q) →
    ∀ (w : ℕ) (salt : Salt) (S : ℕ),
      let e : ℝ≥0∞ := ((Q + w : ℕ) : ℝ≥0∞)
      Pr{let z ← saltedExperiment G B salt w (collisionCheck G salt)}[
          z.1.1.evaluations G ≤ w ∧
            WinsCollisionWith (lookH z.1.2.2) (lookF z.1.2.2) G salt z.1.1.collisions] ≤
          collisionBound S e ∧
        Pr{let z ← saltedExperiment G B salt w (seedLinkCheck G salt)}[
          z.1.1.evaluations G ≤ w ∧
            WinsSeedLinkWith (lookH z.1.2.2) G salt z.1.1.seedLinks] ≤
          seedLinkBound S e ∧
        Pr{let z ← saltedExperiment G B salt w (batchingCheck G salt)}[
          z.1.1.evaluations G ≤ w ∧
            WinsBatchingWith (lookH z.1.2.2) (lookF z.1.2.2) G salt z.1.1.batchings] ≤
          zeroTestBound batchingError S e ∧
        Pr{let z ← saltedExperiment G B salt w (matrixCheck G salt)}[
          z.1.1.evaluations G ≤ w ∧
            WinsMembershipWith (lookH z.1.2.2) (lookF z.1.2.2) G salt z.1.1.matrices] ≤
          zeroTestBound membershipError S e ∧
        Pr{let z ← saltedExperiment G B salt w (proofCheck G salt)}[
          z.1.1.evaluations G ≤ w ∧
            WinsProofWith (lookH z.1.2.2) (lookF z.1.2.2) G salt z.1.1.proofs] ≤
          zeroTestBound proofError S e

end
end Recursion.Salted
