/-
  RecursionStatement.Salted.Ideal

  The four local games of the salted leanVM against an ideal permutation, for adversaries without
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
   `batchingCheck`, `matrixCheck`, `proofCheck`), and the experiment keeps the
   answers the check was given (`withLog`).

The event is that the records' evaluations are at most `w` and the game is won at the answers the
check was given (`RecursionStatement/Salted/Generic.lean`; with Keccak's answers these are the
games of `RecursionStatement/Salted/Games.lean`, `SaltedGamesWithAnswersAtKeccak`). An adversary
of `Q` calls of `π` and `π⁻¹` and the check together call `π` at most `Q + w` times: the seed's
hash is counted twice in `Records.evaluations`, once for the experiment's first step and once for
the check's.

**The four end statements**, for every guest, adversary of at most `Q` calls of `π` and `π⁻¹` on
every input, `w` and salt, with `e = Q + w`:

* `SaltedCollisionRpm`: the collision game, at most `idealCollisionBound e`,
  `e²·2^-256 + e²·2^-508`;
* `SaltedBatchingRpm`: the batching game, at most `idealZeroTestBound batchingError e`,
  `e·δ + 7e²·2^-256 + e²·2^-508` at leanVM's `batchε 17`;
* `SaltedMembershipRpm`: the membership game, at most `idealZeroTestBound membershipError e`;
* `SaltedProofRpm`: the game of a proof's challenge groups, at most
  `idealZeroTestBound proofError e`, at the density `2^-128` of its two events: a group without an
  opening whose challenges are bad on its boundary, and an unsupported member or residual that
  passes a query group.

A bound for every salt is a bound for a uniformly random salt.

**The hypothesis at these games** (`SaltedLocalGamesRpm`): with `e = Q + w` and any bit length `S`,
the four probabilities are at most the bounds of the hypothesis of `SaltedAggregationSoundness`,
`collisionBound S e` and `zeroTestBound δ S e` at the game's density. It follows from the four end
statements and the comparison of the bounds
(`IdealBoundsWithinHypothesis`): each ideal bound is at most the hypothesis's bound at the same
`e` and every `S`. In the hypothesis `e` is a program's budget over the steps of one evaluation plus
the most evaluations of checking its records; here `Q` is the adversary's calls of `π` and `π⁻¹` and
`w` bounds the evaluations of checking its records.

**Awareness with the list read off the queries.** In the experiment of the proof game the list is
not the records' list but the adversary's queries: the messages whose keyed input under the seed is
among the Keccak-256 evaluations leanVM's extractor reads off the adversary's transcript `T`
(`queriedList seed T`). The answers are those the experiment saw (`seenAnswers`): the check's, then the Keccak-256
evaluations of the adversary's transcript. With `e = Q + w`:

* `SaltedAwarenessRpm`: awareness is broken at some proof of the records (`BreaksAwarenessWith`:
  `Unlisted` or `QueryPassIncomplete`, the two events of `BreaksAwarenessAt` at one proof) with
  probability at most `idealAwarenessBound e`, `e·2^-128 + 10e²·2^-256 + e²·2^-508`;
* `SaltedQueriedEventsRpm`: the same bound for awareness and the proof game's events together
  (`QueriedEventsWith`: `Unlisted`, `QueryPassIncomplete`, `BadGroup` or `QueryPassComplete`);
* `SaltedJoinedListRpm`: the same bound at the list read off the queries followed by the list the
  adversary outputs in its proof records.

The list is read as leanVM's extractor reads a transcript, and one forward query at a state of
capacity zero with an answer of capacity zero empties it for the rest of the transcript
(`ReplayShadowed`). Against an ideal permutation such an answer is a fresh state of capacity zero,
which the bound covers; an adversary that fixed the edge before the salt, or holds it as advice,
has it for free.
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
at most `collisionBound S e`, and the zero-testing bound at a density `δ` is
at most `zeroTestBound δ S e`. -/
def IdealBoundsWithinHypothesis : Prop :=
  ∀ (S : ℕ) (e δ : ℝ≥0∞),
    idealCollisionBound e ≤ collisionBound S e ∧ idealZeroTestBound δ e ≤ zeroTestBound δ S e

/-- **The hypothesis of salted aggregation's soundness at the four games, against an ideal
permutation**: for every salted guest, adversary of at most `Q` calls of `π` and `π⁻¹` on every salt
and seed, `w`, salt and `S`, with `e = Q + w`, the records have at most `w` evaluations and win the
collision game with probability at most `collisionBound S e`, the batching game at most
`zeroTestBound batchingError S e`, the membership game at most `zeroTestBound membershipError S e`,
and the game of a proof's challenge groups at most `zeroTestBound proofError S e`. -/
def SaltedLocalGamesRpm : Prop :=
  ∀ (G : SaltedGuest) (B : Salt × Digest → OracleComp Common.RandomPermutationOracles Records)
    (Q : ℕ), (∀ x, Common.QueryCostAtMost (B x) Common.permutationCallCost Q) →
    ∀ (w : ℕ) (salt : Salt) (S : ℕ),
      let e : ℝ≥0∞ := ((Q + w : ℕ) : ℝ≥0∞)
      Pr{let z ← saltedExperiment G B salt w (collisionCheck G salt)}[
          z.1.1.evaluations G ≤ w ∧
            WinsCollisionWith (lookH z.1.2.2) (lookF z.1.2.2) G salt z.1.1.collisions] ≤
          collisionBound S e ∧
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

/-! ## Awareness with the list read off the queries -/

/-- **The list read off a transcript under `seed`**: the messages `x` whose keyed input
`seed ‖ 0^240 ‖ x` is an input of the transcript's Keccak-256 evaluations (`transcriptInputs`, as
leanVM's extractor reads them): a sponge path of forward queries from the zero state, each the
query that first fixed its edge and each extending the newest path whose state has its capacity. -/
def queriedList (seed : Digest) (T : PermutationTranscript) : List Bytes :=
  (transcriptInputs T).filterMap fun y ↦
    if y.take 272 = digestBytes seed ++ List.replicate 240 0 then some (y.drop 272) else none

/-- **The hash answers the experiment saw**: the answers the check was given, then the Keccak-256
evaluations of the adversary's transcript. -/
def seenAnswers (ℓ : Log) (T : PermutationTranscript) : Bytes → Option Digest :=
  coreViewHash ℓ (lookupEvaluation (keccakEvaluationsOfTranscript T))

/-- **Awareness is broken with the answers**, for a salt and a list `list seed` for each seed: for
some statement and proof of the records whose statement's digest under the seed is answered, with
the answers under the seed and the list `list seed`, the verifier with a second public digest
accepts the proof for that digest and the seed by hashing an input outside the list (`Unlisted`),
or an unsupported member or residual passes the query group of a level whose committed word the
list does not hold completely (`QueryPassIncomplete`). These are the two events of
`BreaksAwarenessAt` at one proof. -/
def BreaksAwarenessWith (H : Bytes → Option Digest) (F : KeccakState → Option KeccakState)
    (G : SaltedGuest) (salt : Salt) (list : Digest → List Bytes) (records : ProofRecords) : Prop :=
  ∃ seed, seedWith H G salt = some seed ∧
    let answers := keyedAnswersWith H G seed
    ∃ r ∈ records.proofs, ∃ digest, statementDigestWith H seed r.1 = some digest ∧
      let input : SecondDigest.PublicInput₂ := ⟨PublicInput.ofDigest digest, PublicInput.ofDigest seed⟩
      Unlisted (SecondDigest.seededSecondDigest G.program input) answers F (list seed)
          r.2 ∨
        QueryPassIncomplete (SecondDigest.seededSecondDigest G.program input) answers F
          (list seed) r.2

/-- **An event of a proof with the answers**, for a salt and a list `list seed` for each seed: as
`BreaksAwarenessWith`, with the two events of the proof game besides the two of awareness: the
verifier accepts by hashing an input outside the list (`Unlisted`), a group without an opening has
challenges bad on its boundary (`BadGroup`), or an unsupported member or residual passes the query
group of a level, whose committed word the list holds completely (`QueryPassComplete`) or not
(`QueryPassIncomplete`). These are the events of the statement about one proof for the
erasure-decoding extractor (`ErasureCore`) other than a collision among the listed inputs. -/
def QueriedEventsWith (H : Bytes → Option Digest) (F : KeccakState → Option KeccakState)
    (G : SaltedGuest) (salt : Salt) (list : Digest → List Bytes) (records : ProofRecords) : Prop :=
  ∃ seed, seedWith H G salt = some seed ∧
    let answers := keyedAnswersWith H G seed
    ∃ r ∈ records.proofs, ∃ digest, statementDigestWith H seed r.1 = some digest ∧
      let input : SecondDigest.PublicInput₂ := ⟨PublicInput.ofDigest digest, PublicInput.ofDigest seed⟩
      let V := SecondDigest.seededSecondDigest G.program input
      Unlisted V answers F (list seed) r.2 ∨
        QueryPassIncomplete V answers F (list seed) r.2 ∨
        BadGroup V answers F (list seed) r.2 ∨
        QueryPassComplete V answers F (list seed) r.2

/-- **The bound of awareness against an ideal permutation** at `e` calls of `π`:
`e·2^-128 + 10e²·2^-256 + e²·2^-508`, the proof game's density, the terms of the two random
functions and of a fresh answer of the check that is a root of a proof, and the transfer's term. -/
noncomputable def idealAwarenessBound (e : ℝ≥0∞) : ℝ≥0∞ :=
  e * proofError + 10 * e ^ 2 * 2⁻¹ ^ 256 + e ^ 2 * 2⁻¹ ^ 508

/-- **The events of a proof at the list read off the queries, against an ideal permutation**: for
every salted guest, adversary of at most `Q` calls of `π` and `π⁻¹` on every salt and seed, `w` and
salt, the records have at most `w` evaluations and some proof of their proof records has, at the
answers the experiment saw (`seenAnswers`: the check's, then the Keccak-256 evaluations of the
adversary's transcript) and the list read off the adversary's transcript under the seed
(`queriedList`), an unlisted input, a bad group without an opening, or an unsupported member or
residual that passes a query group (`QueriedEventsWith`), with probability at most
`(Q + w)·2^-128 + 10(Q + w)²·2^-256 + (Q + w)²·2^-508`. -/
def SaltedQueriedEventsRpm : Prop :=
  ∀ (G : SaltedGuest) (B : Salt × Digest → OracleComp Common.RandomPermutationOracles Records)
    (Q : ℕ), (∀ x, Common.QueryCostAtMost (B x) Common.permutationCallCost Q) →
    ∀ (w : ℕ) (salt : Salt),
      Pr{let z ← saltedExperiment G B salt w (proofCheck G salt)}[
        z.1.1.evaluations G ≤ w ∧
          QueriedEventsWith (seenAnswers z.1.2.2 z.2) (lookF z.1.2.2) G salt
            (fun seed ↦ queriedList seed z.2) z.1.1.proofs] ≤
        idealAwarenessBound ((Q + w : ℕ) : ℝ≥0∞)

/-- **Awareness against an ideal permutation, with the list the adversary's queries**: for every
salted guest, adversary of at most `Q` calls of `π` and `π⁻¹` on every salt and seed, `w` and salt,
the records have at most `w` evaluations and awareness is broken at some proof of their proof
records (`BreaksAwarenessWith`: an unlisted input, or an unsupported member or residual that passes
the query group of a level whose committed word the list does not hold completely), at the answers
the experiment saw and the list read off the adversary's transcript under the seed, with
probability at most `(Q + w)·2^-128 + 10(Q + w)²·2^-256 + (Q + w)²·2^-508`.

So with the list the log of the adversary's queries (the inputs of the keyed hash whose chains of
permutation calls it made, as leanVM's extractor reads its transcript), awareness holds except with
this probability, and in the
ideal model the awareness event of the theorem's statement, at the proofs the adversary outputs as
records, needs no knowledge assumption. -/
def SaltedAwarenessRpm : Prop :=
  ∀ (G : SaltedGuest) (B : Salt × Digest → OracleComp Common.RandomPermutationOracles Records)
    (Q : ℕ), (∀ x, Common.QueryCostAtMost (B x) Common.permutationCallCost Q) →
    ∀ (w : ℕ) (salt : Salt),
      Pr{let z ← saltedExperiment G B salt w (proofCheck G salt)}[
        z.1.1.evaluations G ≤ w ∧
          BreaksAwarenessWith (seenAnswers z.1.2.2 z.2) (lookF z.1.2.2) G salt
            (fun seed ↦ queriedList seed z.2) z.1.1.proofs] ≤
        idealAwarenessBound ((Q + w : ℕ) : ℝ≥0∞)

/-- **The events of a proof at the adversary's list joined with its queries, against an ideal
permutation**: as `SaltedQueriedEventsRpm`, with the list under the seed the list read off the
adversary's transcript followed by the list of its proof records, with probability at most
`(Q + w)·2^-128 + 10(Q + w)²·2^-256 + (Q + w)²·2^-508`.

So the bound holds at the list read off the queries with any inputs the adversary adds to it, inputs
it did not query among them. -/
def SaltedJoinedListRpm : Prop :=
  ∀ (G : SaltedGuest) (B : Salt × Digest → OracleComp Common.RandomPermutationOracles Records)
    (Q : ℕ), (∀ x, Common.QueryCostAtMost (B x) Common.permutationCallCost Q) →
    ∀ (w : ℕ) (salt : Salt),
      Pr{let z ← saltedExperiment G B salt w (proofCheck G salt)}[
        z.1.1.evaluations G ≤ w ∧
          QueriedEventsWith (seenAnswers z.1.2.2 z.2) (lookF z.1.2.2) G salt
            (fun seed ↦ queriedList seed z.2 ++ z.1.1.proofs.list) z.1.1.proofs] ≤
        idealAwarenessBound ((Q + w : ℕ) : ℝ≥0∞)

/-! ## The list read off a transcript after a shadowing query -/

/-- **A shadowing query empties the list read off a transcript**: there is a state `x` of capacity
zero such that, for every answer `y` of capacity zero, the list read off a transcript that starts
with the forward query at `x` answered by `y` is empty under every seed, whatever the transcript
holds after it.

The transcript's evaluations (`keccakEvaluationsOfTranscript`) extend, at a forward query, the
newest sponge path whose state has the query's capacity; after the query at `x`, that is never the
path at the zero state, and every path's bytes start with the rate of `x`, which no keyed input's
first block has. So an adversary that fixes the edge `(x, y)` before the salt (a preset edge), or
that holds an `x` of this kind whose image under `π` has capacity zero (advice), and queries `x`
first has no keyed input in the list read off its online queries. -/
def ReplayShadowed : Prop :=
  ∃ x : KeccakState, x.toList.drop 17 = List.replicate 8 0 ∧
    ∀ y : KeccakState, y.toList.drop 17 = List.replicate 8 0 →
      ∀ (seed : Digest) (T : PermutationTranscript),
        queriedList seed ((Common.PermutationQuery.forward x, y) :: T) = []

end
end Recursion.Salted
