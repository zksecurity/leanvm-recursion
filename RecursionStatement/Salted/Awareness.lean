/-
  RecursionStatement.Salted.Awareness

  Awareness of the salted leanVM against an ideal permutation, with the list read off the
  adversary's online queries as the chains of forward queries they contain: the reading, its
  agreement with leanVM's extractor's reading without preset edges, and awareness without advice,
  from preset edges and with advice.
-/

module

public import RecursionStatement.Salted.Advice

/-!
# Awareness with the list read off the chains of the adversary's queries

**The chain reading.** A transcript `T` holds a *chain* for a byte string `m` when some of its
forward queries, taken in the transcript's order (a sublist of `T`), absorb the blocks of `m`'s
padding one after the other from the zero state: each query's input has the capacity of the state
before it (the zero state, then the answer of the query before), and the block it absorbs is the
XOR of their rates (`chainEnd`, `rateBytes`). The chain's evaluation is `m` with the first four lanes
of its last answer (`chainEvaluations`). Under a seed `σ`, the list is the messages `x` whose keyed
input `σ ‖ 0^240 ‖ x` has a chain (`chainList σ T`), and the answers are the check's, then the
chains' evaluations (`chainAnswers`).

It is a function of the queries and the seed alone, and other queries do not hide a chain: the list
of a transcript is in the list of every transcript that holds it as a sublist
(`ChainListMonotone`), so a query at a state of capacity zero, which empties the list read as
leanVM's extractor reads a transcript (`ReplayShadowed`), removes nothing from it. It holds the
list read as leanVM's extractor reads the transcript (`QueriedListInChainList`), and against an
ideal permutation without preset edges the two readings agree except with probability at most
`8Q²·2^-512` for `Q` calls of `π` and `π⁻¹` (`ChainReadingAgrees`).

**Without advice** (`SaltedChainEventsRpm`, `SaltedChainAwarenessRpm`), in the experiment of the
proof game (`saltedExperiment` at `proofCheck`), with `e = Q + w`: awareness, alone and with the
proof game's events, is broken at the chain reading with probability at most
`chainAwarenessBound e`, `e·2^-128 + 10e²·2^-256 + 2e²·2^-508`.

**From preset edges** (`SaltedChainEventsPreset`, `SaltedChainAwarenessPreset`), in the experiment
whose permutation starts from a list `E₀` of at most `P₀` edges and that records the adversary's
queries with their answers (`presetLoggedExperiment`, through `withTranscript`): at most
`chainAwarenessBound e + presetBadBound P₀ e` for `P₀ + e ≤ 2^590`.

**With advice** (`SaltedChainEventsAdvice`, `SaltedChainAwarenessAdvice`), in the experiment whose
second stage holds `S` bits computed from all of `π` (`adviceLoggedExperiment`): at most
`zeroTestBound proofError S e + 6e²·2^-256 + 2e²·2^-508` for `6(S + 512)e + e ≤ 2^590`, the bound of
the hypothesis of `SaltedAggregationSoundness` at the proof game with `20` for its `14` and `4` for
its `2`. The transfer of Coretti, Dodis and Guo (`AdviceTransfer`) at `γ = 2^-256` makes it of the
preset bound at `P₀ = 6(S + 512)e` (`ChainBoundsWithinAdvice`).

So for an ideal permutation a prover that lists the keyed inputs it hashed after the salt was
published is aware, whatever it stored before.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.KeccakHash LeanVM.Node
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/-! ## The chain reading -/

/-- **The bytes a block absorbs** from the state `s` into the query's input `x`: the bytes of the
XOR of their rates, lanes `0` to `16`. -/
def rateBytes (s x : KeccakState) : Bytes :=
  (List.range 17).flatMap fun i ↦ wordBytes (Keccak.lane s i ^^^ Keccak.lane x i)

/-- **One query of a chain**: from the state `s` with the bytes `bs` absorbed, a forward query
whose input has the capacity of `s` (lanes `17` to `24`) absorbs the bytes from `s` to its input and
moves to its answer; an inverse query ends the chain. -/
def chainStep (acc : Option (KeccakState × Bytes))
    (e : Common.PermutationQuery KeccakState × KeccakState) : Option (KeccakState × Bytes) :=
  acc.bind fun p ↦
    match e with
    | (.forward x, y) =>
      if p.1.toList.drop 17 = x.toList.drop 17 then some (y, p.2 ++ rateBytes p.1 x) else none
    | (.inverse _, _) => none

/-- **The end of a chain** of queries from the zero state: the last answer and the bytes absorbed,
if every query continues the chain. -/
def chainEnd (c : PermutationTranscript) : Option (KeccakState × Bytes) :=
  c.foldl chainStep (some (Vector.replicate 25 0, []))

/-- **The evaluations of a transcript's chains**: for every sublist of the transcript that is a
chain from the zero state whose bytes are a padded message, the message and the first four lanes
of the chain's last answer. -/
def chainEvaluations (T : PermutationTranscript) : List (Bytes × Digest) :=
  T.sublists.filterMap fun c ↦ (chainEnd c).bind fun p ↦
    (keccakUnpadded p.2).map fun m ↦ (m, #v[p.1[0], p.1[1], p.1[2], p.1[3]])

/-- **The list of a transcript's chains under `seed`**: the messages `x` whose keyed input
`seed ‖ 0^240 ‖ x` is the message of a chain of the transcript. -/
def chainList (seed : Digest) (T : PermutationTranscript) : List Bytes :=
  ((chainEvaluations T).map (·.1)).filterMap fun y ↦
    if y.take 272 = digestBytes seed ++ List.replicate 240 0 then some (y.drop 272) else none

/-- **The hash answers of the chain reading**: the answers the check was given, then the
evaluations of the transcript's chains. -/
def chainAnswers (ℓ : Log) (T : PermutationTranscript) : Bytes → Option Digest :=
  coreViewHash ℓ (lookupEvaluation (chainEvaluations T))

/-! ## The reading's properties -/

/-- **Other queries hide no chain**: for every seed, the list of a transcript's chains is in the
list of every transcript that holds it as a sublist. -/
def ChainListMonotone : Prop :=
  ∀ (seed : Digest) (T T' : PermutationTranscript), T.Sublist T' →
    ∀ x ∈ chainList seed T, x ∈ chainList seed T'

/-- **The chain reading holds the extractor's**: for every seed and transcript, the list read off
the transcript as leanVM's extractor reads it (`queriedList`) is in the list of its chains. -/
def QueriedListInChainList : Prop :=
  ∀ (seed : Digest) (T : PermutationTranscript) (x : Bytes),
    x ∈ queriedList seed T → x ∈ chainList seed T

/-- **The bound of the readings' agreement** at `Q` calls of `π` and `π⁻¹`: `8Q²·2^-512`. -/
noncomputable def chainAgreementBound (Q : ℝ≥0∞) : ℝ≥0∞ := 8 * Q ^ 2 * 2⁻¹ ^ 512

/-- **The chain reading agrees with the extractor's without preset edges**: for every computation
of at most `Q` calls of `π` and `π⁻¹` against leanVM's lazily sampled permutation from no edge,
its queries recorded (`loggedRandomPermutationOracles`), the list of the transcript's chains and
the list read as leanVM's extractor reads it have the same members under every seed, and the
chains' evaluations and the extractor's answer every message alike, except with probability at
most `8Q²·2^-512`. -/
def ChainReadingAgrees : Prop :=
  ∀ (α : Type) (A : OracleComp Common.RandomPermutationOracles α) (Q : ℕ),
    Common.QueryCostAtMost A Common.permutationCallCost Q →
      Pr{let z ← (simulateQ loggedRandomPermutationOracles A).run ([], [])}[
          ¬ ((∀ seed x, x ∈ chainList seed z.2.2 ↔ x ∈ queriedList seed z.2.2) ∧
            lookupEvaluation (chainEvaluations z.2.2) =
              lookupEvaluation (keccakEvaluationsOfTranscript z.2.2))] ≤
        chainAgreementBound Q

/-! ## Without advice -/

/-- **The bound of awareness at the chain reading** at `e` calls of `π`:
`e·2^-128 + 10e²·2^-256 + 2e²·2^-508`, the bound at the extractor's reading
(`idealAwarenessBound`) and the readings' agreement. -/
noncomputable def chainAwarenessBound (e : ℝ≥0∞) : ℝ≥0∞ :=
  e * proofError + 10 * e ^ 2 * 2⁻¹ ^ 256 + 2 * e ^ 2 * 2⁻¹ ^ 508

/-- **The events of a proof at the chain reading, against an ideal permutation**: for every salted
guest, adversary of at most `Q` calls of `π` and `π⁻¹` on every salt and seed, `w` and salt, the
records have at most `w` evaluations and some proof of their proof records has, at the chain
reading of the adversary's transcript (the answers `chainAnswers`, the list `chainList` under the
seed), an unlisted input, a bad group without an opening, or an unsupported member or residual that
passes a query group (`QueriedEventsWith`), with probability at most
`(Q + w)·2^-128 + 10(Q + w)²·2^-256 + 2(Q + w)²·2^-508`. -/
def SaltedChainEventsRpm : Prop :=
  ∀ (G : SaltedGuest) (B : Salt × Digest → OracleComp Common.RandomPermutationOracles Records)
    (Q : ℕ), (∀ x, Common.QueryCostAtMost (B x) Common.permutationCallCost Q) →
    ∀ (w : ℕ) (salt : Salt),
      Pr{let z ← saltedExperiment G B salt w (proofCheck G salt)}[
        z.1.1.evaluations G ≤ w ∧
          QueriedEventsWith (chainAnswers z.1.2.2 z.2) (lookF z.1.2.2) G salt
            (fun seed ↦ chainList seed z.2) z.1.1.proofs] ≤
        chainAwarenessBound ((Q + w : ℕ) : ℝ≥0∞)

/-- **Awareness at the chain reading, against an ideal permutation**: as `SaltedChainEventsRpm`,
for the two events of awareness (`BreaksAwarenessWith`: an unlisted input, or an unsupported member
or residual that passes the query group of a level whose committed word the list does not hold
completely), with probability at most `(Q + w)·2^-128 + 10(Q + w)²·2^-256 + 2(Q + w)²·2^-508`. -/
def SaltedChainAwarenessRpm : Prop :=
  ∀ (G : SaltedGuest) (B : Salt × Digest → OracleComp Common.RandomPermutationOracles Records)
    (Q : ℕ), (∀ x, Common.QueryCostAtMost (B x) Common.permutationCallCost Q) →
    ∀ (w : ℕ) (salt : Salt),
      Pr{let z ← saltedExperiment G B salt w (proofCheck G salt)}[
        z.1.1.evaluations G ≤ w ∧
          BreaksAwarenessWith (chainAnswers z.1.2.2 z.2) (lookF z.1.2.2) G salt
            (fun seed ↦ chainList seed z.2) z.1.1.proofs] ≤
        chainAwarenessBound ((Q + w : ℕ) : ℝ≥0∞)

/-! ## The adversary's queries recorded -/

/-- **The answers that record the queries**: a coin is asked and not recorded; a query to `π` or
`π⁻¹` is asked and appended, with its answer, to the transcript. -/
def transcriptImpl : QueryImpl Common.RandomPermutationOracles
    (StateT PermutationTranscript (OracleComp Common.RandomPermutationOracles))
  | .inl n => liftM (Common.RandomPermutationOracles.query (.inl n))
  | .inr q => StateT.mk fun T ↦
    (fun a : KeccakState ↦ (a, T ++ [(q, a)])) <$>
      (liftM (Common.RandomPermutationOracles.query (.inr q)) :
        OracleComp Common.RandomPermutationOracles KeccakState)

/-- **A computation with its queries recorded**: its output, and its queries to `π` and `π⁻¹` with
their answers, oldest first. -/
def withTranscript {α : Type} (A : OracleComp Common.RandomPermutationOracles α) :
    OracleComp Common.RandomPermutationOracles (α × PermutationTranscript) :=
  (simulateQ transcriptImpl A).run []

/-! ## From preset edges -/

/-- **The salted experiment from preset edges, with the adversary's queries**: a uniform salt; the
adversary on the salt and its seed against `π` started from the edges `E₀`, its queries to `π` and
`π⁻¹` recorded with their answers; then the check within `w` evaluations of its records, with
Keccak-256 the sponge over `π` and Keccak-f[1600] `π`. The salt, the records with the answers the
check was given, and the adversary's transcript. -/
noncomputable def presetLoggedExperiment (G : SaltedGuest)
    (E₀ : Common.PermutationEdges KeccakState)
    (B : Salt × Digest → OracleComp Common.RandomPermutationOracles Records) (w : ℕ)
    (check : Salt → Records → OracleComp KeccakCalls Unit) :
    ProbComp (Salt × (Records × Unit × Log) × PermutationTranscript) := do
  let salt ← $ᵗ Salt
  let z ← (simulateQ Common.lazyRandomPermutationOracles
    (withTranscript (seededAdversary G B salt))).run E₀
  let v ← (simulateQ keccakCallsOverRandomPermutation
    (checkWithin G w (check salt) z.1.1)).run' z.2
  pure (salt, (z.1.1, v), z.1.2)

/-- **The events of a proof at the chain reading, from preset edges**: for every salted guest,
consistent list `E₀` of at most `P₀` edges, adversary of at most `Q` calls of `π` and `π⁻¹` on every
salt and seed, and `w` with `P₀ + Q + w ≤ 2^590`, with `e = Q + w`, the records have at most `w`
evaluations and some proof of their proof records has an event of `QueriedEventsWith` at the chain
reading of the adversary's transcript, with probability at most
`chainAwarenessBound e + presetBadBound P₀ e`. The transcript holds the adversary's queries at the
list's points with the list's answers. -/
def SaltedChainEventsPreset : Prop :=
  ∀ (G : SaltedGuest) (E₀ : Common.PermutationEdges KeccakState) (P₀ : ℕ),
    Common.IsPartialPerm E₀ → E₀.length ≤ P₀ →
    ∀ (B : Salt × Digest → OracleComp Common.RandomPermutationOracles Records) (Q : ℕ),
      (∀ x, Common.QueryCostAtMost (B x) Common.permutationCallCost Q) →
    ∀ (w : ℕ), P₀ + (Q + w) ≤ 2 ^ 590 →
      Pr{let z ← presetLoggedExperiment G E₀ B w (proofCheck G)}[
          z.2.1.1.evaluations G ≤ w ∧
            QueriedEventsWith (chainAnswers z.2.1.2.2 z.2.2) (lookF z.2.1.2.2) G z.1
              (fun seed ↦ chainList seed z.2.2) z.2.1.1.proofs] ≤
        chainAwarenessBound ((Q + w : ℕ) : ℝ≥0∞) + presetBadBound P₀ ((Q + w : ℕ) : ℝ≥0∞)

/-- **Awareness at the chain reading, from preset edges**: as `SaltedChainEventsPreset`, for the two
events of awareness (`BreaksAwarenessWith`), with probability at most
`chainAwarenessBound e + presetBadBound P₀ e`. -/
def SaltedChainAwarenessPreset : Prop :=
  ∀ (G : SaltedGuest) (E₀ : Common.PermutationEdges KeccakState) (P₀ : ℕ),
    Common.IsPartialPerm E₀ → E₀.length ≤ P₀ →
    ∀ (B : Salt × Digest → OracleComp Common.RandomPermutationOracles Records) (Q : ℕ),
      (∀ x, Common.QueryCostAtMost (B x) Common.permutationCallCost Q) →
    ∀ (w : ℕ), P₀ + (Q + w) ≤ 2 ^ 590 →
      Pr{let z ← presetLoggedExperiment G E₀ B w (proofCheck G)}[
          z.2.1.1.evaluations G ≤ w ∧
            BreaksAwarenessWith (chainAnswers z.2.1.2.2 z.2.2) (lookF z.2.1.2.2) G z.1
              (fun seed ↦ chainList seed z.2.2) z.2.1.1.proofs] ≤
        chainAwarenessBound ((Q + w : ℕ) : ℝ≥0∞) + presetBadBound P₀ ((Q + w : ℕ) : ℝ≥0∞)

/-! ## With advice -/

/-- **The salted experiment with advice, with the second stage's queries**: `π` uniform; a uniform
salt; the second stage on the advice `f π`, the salt and its seed against `π`, its queries to `π`
and `π⁻¹` recorded with their answers; then the check within `w` evaluations of its records, with
Keccak-256 the sponge over `π` and Keccak-f[1600] `π`. The salt, the records with the answers the
check was given, and the second stage's transcript. -/
noncomputable def adviceLoggedExperiment (G : SaltedGuest) {S : ℕ}
    (f : Equiv.Perm KeccakState → BitVec S)
    (A : BitVec S → Salt × Digest → OracleComp Common.RandomPermutationOracles Records) (w : ℕ)
    (check : Salt → Records → OracleComp KeccakCalls Unit) :
    ProbComp (Salt × (Records × Unit × Log) × PermutationTranscript) := do
  let π ← Advice.uniformPermutation KeccakState
  let salt ← $ᵗ Salt
  let z ← simulateQ (Advice.permutationAnswers π) (withTranscript (seededAdversary G (A (f π)) salt))
  let v ← simulateQ (keccakCallsOverPermutation π) (checkWithin G w (check salt) z.1)
  pure (salt, (z.1, v), z.2)

/-- **The bound of awareness with advice** at `S` bits of advice and `e` calls of `π`: the
hypothesis's bound at the proof game, `zeroTestBound proofError S e`, and `6e²·2^-256 + 2e²·2^-508`.
-/
noncomputable def chainAdviceBound (S : ℕ) (e : ℝ≥0∞) : ℝ≥0∞ :=
  zeroTestBound proofError S e + 6 * e ^ 2 * 2⁻¹ ^ 256 + 2 * e ^ 2 * 2⁻¹ ^ 508

/-- **The bound from preset edges, transferred, is within the bound with advice**: for every bit
length `S` and `e` with `(S + 512)·e ≤ 2^990`, at `P₀ = 6(S + 512)e`, twice
`chainAwarenessBound e + presetBadBound P₀ e`, plus `2·2^-256`, is at most `chainAdviceBound S e`:
the transfer of Coretti, Dodis and Guo (`AdviceTransfer`) at `γ = 2^-256` takes the preset bound
to at most the bound with advice. -/
def ChainBoundsWithinAdvice : Prop :=
  ∀ (S e : ℕ), (S + 512) * e ≤ 2 ^ 990 →
    2 * (chainAwarenessBound (e : ℝ≥0∞) +
        presetBadBound ((6 * (S + 512) * e : ℕ) : ℝ≥0∞) (e : ℝ≥0∞)) + 2 * 2⁻¹ ^ 256 ≤
      chainAdviceBound S e

/-- **The events of a proof at the chain reading, with advice**: for every salted guest, number of
bits `S`, first stage `f` (any function of the permutation into `S` bits), second stage `A` of at
most `Q` calls of `π` and `π⁻¹` on every advice, salt and seed, and `w` with
`6(S + 512)e + e ≤ 2^590` for `e = Q + w`, the records have at most `w` evaluations and some proof
of their proof records has an event of `QueriedEventsWith` at the chain reading of the second
stage's transcript, with probability at most `chainAdviceBound S e`. -/
def SaltedChainEventsAdvice : Prop :=
  ∀ (G : SaltedGuest) (S : ℕ) (f : Equiv.Perm KeccakState → BitVec S)
    (A : BitVec S → Salt × Digest → OracleComp Common.RandomPermutationOracles Records) (Q : ℕ),
    (∀ a x, Common.QueryCostAtMost (A a x) Common.permutationCallCost Q) →
    ∀ w : ℕ, 6 * (S + 512) * (Q + w) + (Q + w) ≤ 2 ^ 590 →
      Pr{let z ← adviceLoggedExperiment G f A w (proofCheck G)}[
          z.2.1.1.evaluations G ≤ w ∧
            QueriedEventsWith (chainAnswers z.2.1.2.2 z.2.2) (lookF z.2.1.2.2) G z.1
              (fun seed ↦ chainList seed z.2.2) z.2.1.1.proofs] ≤
        chainAdviceBound S ((Q + w : ℕ) : ℝ≥0∞)

/-- **Awareness at the chain reading, with advice**: as `SaltedChainEventsAdvice`, for the two
events of awareness (`BreaksAwarenessWith`), with probability at most `chainAdviceBound S e`.

So for an ideal permutation, a prover that lists the keyed inputs whose chains of permutation calls
it made after the salt was published is aware except with this probability, whatever `S` bits it
stored about the permutation before. -/
def SaltedChainAwarenessAdvice : Prop :=
  ∀ (G : SaltedGuest) (S : ℕ) (f : Equiv.Perm KeccakState → BitVec S)
    (A : BitVec S → Salt × Digest → OracleComp Common.RandomPermutationOracles Records) (Q : ℕ),
    (∀ a x, Common.QueryCostAtMost (A a x) Common.permutationCallCost Q) →
    ∀ w : ℕ, 6 * (S + 512) * (Q + w) + (Q + w) ≤ 2 ^ 590 →
      Pr{let z ← adviceLoggedExperiment G f A w (proofCheck G)}[
          z.2.1.1.evaluations G ≤ w ∧
            BreaksAwarenessWith (chainAnswers z.2.1.2.2 z.2.2) (lookF z.2.1.2.2) G z.1
              (fun seed ↦ chainList seed z.2.2) z.2.1.1.proofs] ≤
        chainAdviceBound S ((Q + w : ℕ) : ℝ≥0∞)

end
end Recursion.Salted
