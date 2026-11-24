/-
  RecursionStatement.Salted.Preset

  The local games of the salted leanVM against an ideal permutation of which the adversary has fixed
  a list of edges in advance: the experiment, the simulation of the list without it, the bounds of
  four games, and their comparison with the hypothesis of salted aggregation's soundness.
-/

module

public import RecursionStatement.Salted.Ideal

/-!
# The salted local games from preset edges

The model is leanVM's lazily sampled random permutation (`Common.lazyRandomPermutation`) started
from a list `E₀` of edges `(x, π x)` instead of from no edge: `π` is uniform among the permutations
that contain the list. This is the bit-fixing model of Coretti, Dodis and Guo (CRYPTO 2018,
pp. 7–8), in which a first stage fixes at most `P₀` edges and a second stage plays the game.

**The experiment** (`presetExperiment G E₀ B w check`), for a salted guest `G`, a list `E₀`, an
adversary `B`, a number of evaluations `w` and a game's check:

1. the salt is drawn uniformly;
2. the permutation starts from `E₀`; the seed of the salt is computed, Keccak-256 over `π` of the
   salt's string, and the adversary runs on the salt and the seed with coins and queries to `π` and
   `π⁻¹` (`seededAdversary`);
3. records of at most `w` evaluations are checked by the game's check
   (`checkWithin`), with the answers the check was given kept.

The statements quantify over the list before the adversary, so the adversary may depend on it. The
list is consistent (`Common.IsPartialPerm`: its inputs are distinct and its outputs are distinct)
and has at most `P₀` edges.

**The simulation of the list** (`presetSimulator E₀ B`): the adversary without preset edges that
runs `B`, answers a forward query at an input of `E₀` and an inverse query at an output of `E₀` from
the list, and asks every other query of `π` or `π⁻¹` (`presetAnswers`). It makes at most as many
queries as `B`.

**Lemma S1** (`PresetEdgesSimulated`): for the check of each of the collision, batching,
membership and proof games, an event of the salt, the records and the check's answers that asks the
records to have at most `w` evaluations has in the preset experiment at most its probability in the
experiment without preset edges (`saltedExperiment`) for the simulation of the list, over a uniform
salt (`simulatedExperiment`), plus `presetBadBound P₀ e`:

  `2P₀(1 + 2^-1000)·2^-256 + (2eP₀ + 7e²)·2^-512 + e·2^-760`,

for an adversary whose calls of `π` and `π⁻¹` and the evaluations of checking its records are
together at most `e` on every run (`QueryCostThenAtMost`), and `P₀ + e ≤ 2^590`. The bad event is
that the edges `π` fixes in the run without preset edges
meet the list in an input or an output. Its probability is bounded through the chains of the
challenger: every Keccak-256 input of the four checks starts with the salt or the seed, and every
direct call of Keccak-f[1600] has the seed in lanes `0` to `3` and capacity zero, or keeps the
capacity of an earlier answer, so the challenger's calls start in the root sets of the salt and the
seed and continue by capacities. The terms are a preset input in the salt's root set, a preset
input in the seed's root set, a fresh forward answer whose capacity is that of a preset input, of an
input in use or of the query itself, a fresh inverse answer of capacity zero or of an answer in use,
and a fresh answer that is a preset point.

**The four bounds** (`SaltedLocalGamesPreset`): for such an adversary, the preset experiment's
probability of each game is at most its bound without advice at `e` (`idealCollisionBound`,
`idealZeroTestBound` at the game's density) plus `presetBadBound P₀ e`.

**The comparison with the hypothesis** (`PresetBoundsWithinHypothesis`): for every bit length `S`
and `e` with `(S + 512)·e ≤ 2^990`, at `P₀ = 6(S + 512)e`, twice the collision bound of the four
bounds, plus `2·2^-256`, is at most `collisionBound S e`, and for every density `δ`, twice the
zero-testing bound, plus `2·2^-256`, is at most `zeroTestBound δ S e`, the hypothesis's bounds. The
transfer theorem of Coretti, Dodis and Guo (CRYPTO 2018, Theorem 1, part 2; `AdviceTransfer` in
`RecursionStatement/Advice.lean`: a game `ε'`-secure with `P ≥ 6(S + 2 log₂ γ⁻¹)·T` preset edges,
`T` the queries of the second stage and the challenger together, is `(2ε' + 2γ)`-secure against
`S` bits of advice), at `γ = 2^-256` and `T = e`, makes of the four bounds, for
`6(S + 512)e + e ≤ 2^590`, bounds against `S` bits of advice computed from the whole permutation
before the salt is drawn; with this comparison they are within the hypothesis's at the collision,
batching, membership and proof games (`SaltedLocalGamesAdvice` in
`RecursionStatement/Salted/Advice.lean`).
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.KeccakHash LeanVM.Node
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/-! ## The experiment from preset edges -/

/-- **The salted experiment from preset edges**: a uniform salt; the adversary on the salt and its
seed against `π` started from the edges `E₀`; then the check within `w` evaluations of its records,
with Keccak-256 the sponge over `π` and Keccak-f[1600] `π`. The salt, the records, and the answers
the check was given. -/
noncomputable def presetExperiment (G : SaltedGuest) (E₀ : Common.PermutationEdges KeccakState)
    (B : Salt × Digest → OracleComp Common.RandomPermutationOracles Records) (w : ℕ)
    (check : Salt → Records → OracleComp KeccakCalls Unit) :
    ProbComp (Salt × Records × Unit × Log) := do
  let salt ← $ᵗ Salt
  let z ← (simulateQ Common.lazyRandomPermutationOracles (seededAdversary G B salt)).run E₀
  let v ← (simulateQ keccakCallsOverRandomPermutation (checkWithin G w (check salt) z.1)).run' z.2
  pure (salt, z.1, v)

/-! ## The simulation of the list -/

/-- **The list's answers, else the permutation**: a coin is a coin; a forward query at an input of
`E₀` and an inverse query at an output of `E₀` are answered from the list; every other query is
asked of `π` or `π⁻¹`. -/
def presetAnswers (E₀ : Common.PermutationEdges KeccakState) :
    QueryImpl Common.RandomPermutationOracles (OracleComp Common.RandomPermutationOracles)
  | .inl n => liftM (Common.RandomPermutationOracles.query (.inl n))
  | .inr (.forward x) =>
    match Common.forwardLookup E₀ x with
    | some y => pure y
    | none => liftM (Common.RandomPermutationOracles.query (.inr (.forward x)))
  | .inr (.inverse y) =>
    match Common.inverseLookup E₀ y with
    | some x => pure x
    | none => liftM (Common.RandomPermutationOracles.query (.inr (.inverse y)))

/-- **The simulation of the list**: the adversary `B` with its queries answered by the list where
the list answers them, and by `π` and `π⁻¹` otherwise; an adversary without preset edges. -/
def presetSimulator (E₀ : Common.PermutationEdges KeccakState)
    (B : Salt × Digest → OracleComp Common.RandomPermutationOracles Records) :
    Salt × Digest → OracleComp Common.RandomPermutationOracles Records :=
  fun x ↦ simulateQ (presetAnswers E₀) (B x)

/-- **The experiment without preset edges for the simulation of the list**: a uniform salt, then
the salted experiment (`saltedExperiment`) for `presetSimulator E₀ B` on that salt. The salt, and
the experiment's records, check's answers and transcript. -/
noncomputable def simulatedExperiment (G : SaltedGuest) (E₀ : Common.PermutationEdges KeccakState)
    (B : Salt × Digest → OracleComp Common.RandomPermutationOracles Records) (w : ℕ)
    (check : Salt → Records → OracleComp KeccakCalls Unit) :
    ProbComp (Salt × (Records × Unit × Log) × PermutationTranscript) := do
  let salt ← $ᵗ Salt
  let z ← saltedExperiment G (presetSimulator E₀ B) salt w (check salt)
  pure (salt, z)

/-! ## The bad event's bound -/

/-- **The bound of the bad event** for at most `P₀` preset edges and `e` calls of `π` and `π⁻¹`:
`2P₀(1 + 2^-1000)·2^-256 + (2eP₀ + 7e²)·2^-512 + e·2^-760`. -/
noncomputable def presetBadBound (P₀ e : ℝ≥0∞) : ℝ≥0∞ :=
  2 * P₀ * (1 + 2⁻¹ ^ 1000) * 2⁻¹ ^ 256 + (2 * e * P₀ + 7 * e ^ 2) * 2⁻¹ ^ 512 + e * 2⁻¹ ^ 760

/-! ## Lemma S1 -/

/-- **Lemma S1: the list is simulated up to the bad event.** For every salted guest, consistent
list `E₀` of at most `P₀` edges, adversary whose calls of `π` and `π⁻¹` and the evaluations of
checking its records are together at most `e` on every run, on every salt and seed, and `w`, with
`P₀ + e ≤ 2^590`, for the check of the collision, batching, membership or
proof game and every event of the salt, the records and the check's answers, the records have at
most `w` evaluations and the event holds in the preset experiment with probability at most the same
in the experiment without preset edges for the simulation of the list, over a uniform salt, plus
`presetBadBound P₀ e`. -/
def PresetEdgesSimulated : Prop :=
  ∀ (G : SaltedGuest) (E₀ : Common.PermutationEdges KeccakState) (P₀ : ℕ),
    Common.IsPartialPerm E₀ → E₀.length ≤ P₀ →
    ∀ (B : Salt × Digest → OracleComp Common.RandomPermutationOracles Records) (e : ℕ),
      (∀ x, QueryCostThenAtMost (B x) Common.permutationCallCost (fun r ↦ r.evaluations G) e) →
    ∀ (w : ℕ), P₀ + e ≤ 2 ^ 590 →
    ∀ check ∈ [collisionCheck G, batchingCheck G, matrixCheck G, proofCheck G],
    ∀ ev : Salt → Records → Log → Prop,
      Pr{let z ← presetExperiment G E₀ B w check}[
          z.2.1.evaluations G ≤ w ∧ ev z.1 z.2.1 z.2.2.2] ≤
        Pr{let z ← simulatedExperiment G E₀ B w check}[
          z.2.1.1.evaluations G ≤ w ∧ ev z.1 z.2.1.1 z.2.1.2.2] +
        presetBadBound P₀ (e : ℝ≥0∞)

/-! ## The four bounds -/

/-- **Four local games from preset edges**: for every salted guest, consistent list `E₀` of at
most `P₀` edges, adversary whose calls of `π` and `π⁻¹` and the evaluations of checking its
records are together at most `e` on every run, on every salt and seed, and `w`, with
`P₀ + e ≤ 2^590`, the records have at most `w` evaluations and win the
collision game with probability at most `idealCollisionBound e + presetBadBound P₀ e`, the batching
game at most `idealZeroTestBound batchingError e + presetBadBound P₀ e`, the membership game at
most `idealZeroTestBound membershipError e + presetBadBound P₀ e`, and the game of a proof's
challenge groups at most `idealZeroTestBound proofError e + presetBadBound P₀ e`. -/
def SaltedLocalGamesPreset : Prop :=
  ∀ (G : SaltedGuest) (E₀ : Common.PermutationEdges KeccakState) (P₀ : ℕ),
    Common.IsPartialPerm E₀ → E₀.length ≤ P₀ →
    ∀ (B : Salt × Digest → OracleComp Common.RandomPermutationOracles Records) (e : ℕ),
      (∀ x, QueryCostThenAtMost (B x) Common.permutationCallCost (fun r ↦ r.evaluations G) e) →
    ∀ (w : ℕ), P₀ + e ≤ 2 ^ 590 →
      Pr{let z ← presetExperiment G E₀ B w (collisionCheck G)}[
          z.2.1.evaluations G ≤ w ∧
            WinsCollisionWith (lookH z.2.2.2) (lookF z.2.2.2) G z.1 z.2.1.collisions] ≤
          idealCollisionBound e + presetBadBound P₀ e ∧
        Pr{let z ← presetExperiment G E₀ B w (batchingCheck G)}[
          z.2.1.evaluations G ≤ w ∧
            WinsBatchingWith (lookH z.2.2.2) (lookF z.2.2.2) G z.1 z.2.1.batchings] ≤
          idealZeroTestBound batchingError e + presetBadBound P₀ e ∧
        Pr{let z ← presetExperiment G E₀ B w (matrixCheck G)}[
          z.2.1.evaluations G ≤ w ∧
            WinsMembershipWith (lookH z.2.2.2) (lookF z.2.2.2) G z.1 z.2.1.matrices] ≤
          idealZeroTestBound membershipError e + presetBadBound P₀ e ∧
        Pr{let z ← presetExperiment G E₀ B w (proofCheck G)}[
          z.2.1.evaluations G ≤ w ∧
            WinsProofWith (lookH z.2.2.2) (lookF z.2.2.2) G z.1 z.2.1.proofs] ≤
          idealZeroTestBound proofError e + presetBadBound P₀ e

/-! ## The comparison with the hypothesis -/

/-- **The bounds from preset edges, transferred, are within the hypothesis's**: for every bit
length `S` and `e` with `(S + 512)·e ≤ 2^990`, at `P₀ = 6(S + 512)e`, twice
`idealCollisionBound e + presetBadBound P₀ e`, plus `2·2^-256`, is at most `collisionBound S e`,
and for every density `δ`, twice `idealZeroTestBound δ e + presetBadBound P₀ e`, plus `2·2^-256`,
is at most `zeroTestBound δ S e`.

The transfer theorem of Coretti, Dodis and Guo (CRYPTO 2018, Theorem 1, part 2; `AdviceTransfer`)
at `γ = 2^-256` takes a bound `ε'` from `⌈6(S + 2 log₂ γ⁻¹)·e⌉ = 6(S + 512)e` preset edges to the
bound `2ε' + 2γ` against `S` bits of advice. With `SaltedLocalGamesPreset` and this comparison it
gives, for `6(S + 512)e + e ≤ 2^590`, the hypothesis of salted aggregation's soundness at the
collision, batching, membership and proof games for an ideal permutation against `S` bits of
advice (`SaltedLocalGamesAdvice`), every game of that hypothesis. -/
def PresetBoundsWithinHypothesis : Prop :=
  ∀ (S e : ℕ), (S + 512) * e ≤ 2 ^ 990 →
    2 * (idealCollisionBound (e : ℝ≥0∞) +
        presetBadBound ((6 * (S + 512) * e : ℕ) : ℝ≥0∞) (e : ℝ≥0∞)) + 2 * 2⁻¹ ^ 256 ≤
      collisionBound S e ∧
    ∀ δ : ℝ≥0∞, 2 * (idealZeroTestBound δ (e : ℝ≥0∞) +
        presetBadBound ((6 * (S + 512) * e : ℕ) : ℝ≥0∞) (e : ℝ≥0∞)) + 2 * 2⁻¹ ^ 256 ≤
      zeroTestBound δ S e

end
end Recursion.Salted
