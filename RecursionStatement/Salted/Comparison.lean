/-
  RecursionStatement.Salted.Comparison

  Games, the four games of a salted guest, the advantage in a game and the hypothesis on Keccak;
  the four games on a player's whole records and the most an adversary wins each against a
  uniformly random permutation.
-/

module

public import RecursionStatement.Salted.Generic
public import RecursionStatement.Salted.Statement
public import RecursionStatement.Salted.OracleProgram

/-!
# The games against Keccak-f and against a random permutation

**A game** (`Game`) is what a player outputs, read off the result of its run on the machine; when an
output wins against a function `f` of the Keccak state for a salt; and how many evaluations of `f`
checking an output takes. **The four games** of a salted guest `G` are the collision game
(`collisionGameFor G`), the proof-challenge game (`proofChallengeGameFor G`), the batching game
(`batchingGameFor G`) and the membership game (`membershipGameFor G`). Each outputs its own kind of
records and is won by the predicate of `RecursionStatement/Salted/Generic.lean` with Keccak-256 the
sponge over `f` (`spongeAnswers f`) and Keccak-f[1600] `f`; at leanVM's `keccakF1600` these are the
games of `RecursionStatement/Salted/Games.lean` (`SaltedGamesWithAnswersAtKeccak`).

**A program's checked output** for a game (`P.checkedOutputFor G game callPrice f salt time`): the
program run on the salt and its seed under `f`, its result read as an output of the game, if the
run's steps and the evaluations of checking the output, at `callPrice` steps each, are together at
most `time`. **The advantage** (`game.advantageFor G callPrice f time bits`) is the most any program
of at most `bits` bits wins the game with it, over a uniformly random salt. **The hypothesis on
Keccak** for a game (`KeccakAsHardAsRandomFor G callPrice game`): for every time and number of bits,
the advantage against Keccak-f[1600] is at most twice the average advantage over the permutations of
the Keccak state.

**The local games on a player's whole records** (`LocalGame`, `localGame.WonFor G f salt records`)
are the four games with one output, `Records`, which has a part for each. The bounds against a
random permutation are proved for them. **An adversary against a random permutation**
(`IdealAdversary G queries storedBits`) is any function, with its queries counted: it stores
`storedBits` bits computed from the whole permutation before the salt is drawn; after the salt, on
those bits, the salt and its seed, it asks queries to the permutation and its inverse, at most
`calls` of them, and outputs records. Its output counts only if checking the records takes at most
`checking` evaluations of the permutation (`Records.evaluations`, the seed's hash included), with
`calls + checking ≤ queries`. **The ideal advantage** (`localGame.idealAdvantage G queries
storedBits`): over such adversaries, the largest probability, over a uniformly random permutation
`f` and a uniformly random salt, that the adversary's output wins the local game at `f`.

These definitions are for a general salted guest `G`, an argument of each. The end statement's
names, without `For` and without the guest argument, are these definitions at the salted guest
(`RecursionStatement/AggregationSoundness.lean`).
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Cost OracleComp
open scoped ENNReal

@[expose] public section

/-! ## Games -/

/-- **A game**: what a player outputs, when an output wins, and how many evaluations of the
permutation checking an output takes. -/
structure Game where
  /-- What a player outputs. -/
  Output : Type
  /-- How an output is read off the result of the player's run on the machine. -/
  [decoding : MachineDecoding Output]
  /-- The output wins against the function `f` of the Keccak state for the salt. -/
  Wins : Permutation → Salt → Output → Prop
  /-- The evaluations of the permutation that checking the output takes. -/
  evaluations : Output → ℕ

attribute [instance] Game.decoding

/-- **Keccak-256's answers over a function `f`** of the Keccak state: every input answered by the
sponge over `f`. -/
def spongeAnswers (f : KeccakState → KeccakState) : Bytes → Option Digest :=
  fun input ↦ some (Id.run (keccak256With (fun state ↦ pure (f state)) input))

/-- **The answers of a function `f`** of the Keccak state: every state answered by `f`. -/
def stateAnswers (f : KeccakState → KeccakState) : KeccakState → Option KeccakState :=
  fun state ↦ some (f state)

/-! ## The four games -/

/-- **The collision game** of the guest `G`. A player outputs collision records. They win against
`f` for a salt when, among the salt's string and the strings the records name under the seed, two
different strings have one Keccak-256 digest, or one has the zero digest (`WinsCollisionWith`), with
Keccak-256 the sponge over `f`. Checking them takes the seed's evaluations and each record's
(`CollisionRecord.evaluations`). -/
def collisionGameFor (G : SaltedGuest) : Game where
  Output := List CollisionRecord
  Wins f salt records := WinsCollisionWith (spongeAnswers f) (stateAnswers f) G salt records
  evaluations records := seedEvaluations G + (records.map CollisionRecord.evaluations).sum

/-- **The proof-challenge game** of the guest `G`. A player outputs a list of hash inputs and pairs
of a statement and a proof. They win against `f` for a salt when the list has no collision under the
keyed answers, the verifier with a second public digest accepts a proof with the answers the list
explains, and a group of its challenges is bad or an unsupported codeword passes the queries of a
completely listed level (`WinsProofWith`), with Keccak-256 the sponge over `f` and Keccak-f[1600]
`f`. Checking them takes the seed's evaluations, the keyed hash of every listed input, and for each
pair its statement's digest and a verifier run on its proof (`statementEvaluations`,
`proofEvaluations`). -/
def proofChallengeGameFor (G : SaltedGuest) : Game where
  Output := ProofRecords
  Wins f salt records := WinsProofWith (spongeAnswers f) (stateAnswers f) G salt records
  evaluations records := seedEvaluations G +
    (records.list.map fun x ↦ keccakBlocks (272 + x.length)).sum +
    (records.proofs.map fun p ↦ statementEvaluations p.1 + proofEvaluations p.2).sum

/-- **The batching game** of the guest `G`. A player outputs batching records, each children and
batching hints. They win against `f` for a salt when a record has at most `16` children of the
bytecode's shape and hints of `log₂ |bytecode|` rounds, and a batching challenge is bad in the
transcript started at the batching's seed call under the seed (`WinsBatchingWith`), with Keccak-256
the sponge over `f` and Keccak-f[1600] `f`. Checking them takes the seed's evaluations and each
record's (`BatchingRecord.evaluations`). -/
def batchingGameFor (G : SaltedGuest) : Game where
  Output := List BatchingRecord
  Wins f salt records := WinsBatchingWith (spongeAnswers f) (stateAnswers f) G salt records
  evaluations records := seedEvaluations G + (records.map BatchingRecord.evaluations).sum

/-- **The membership game** of the guest `G`. A player outputs matrix records, each a DA root and a
matrix. They win against `f` for a salt when a record's matrix opens the claim derived from its root
under the seed and a row is not a codeword (`WinsMembershipWith`), with Keccak-256 the sponge over
`f` and Keccak-f[1600] `f`. Checking them takes the seed's evaluations and each record's
(`MatrixRecord.evaluations`). -/
def membershipGameFor (G : SaltedGuest) : Game where
  Output := List MatrixRecord
  Wins f salt records := WinsMembershipWith (spongeAnswers f) (stateAnswers f) G salt records
  evaluations records := seedEvaluations G + (records.map MatrixRecord.evaluations).sum

/-! ## The advantage -/

/-- **A program's checked output** in a game on a salt against the permutation `f` within `time`
steps, a call at `callPrice` steps: the program run on the salt and its seed under `f`, its result
read as an output of the game, if the run's steps and the evaluations of checking the output
(`game.evaluations`), at `callPrice` steps each, are together at most `time`. The run's steps are
its rounds' prices on leanVM's cost machine and its calls for the permutation; checking the output
is part of the run, so a program cannot output what it could not check within its time. -/
noncomputable def OracleProgram.checkedOutputFor (P : OracleProgram) (G : SaltedGuest) (game : Game)
    (callPrice : ℕ) (f : Permutation) (salt : Salt) (time : ℕ) : Option game.Output := do
  let input := encodeValue (salt, seedUnder G f salt)
  let (result, steps) ← P.run callPrice f time input
  let output : game.Output ← decodeValue result
  guard (steps + callPrice * game.evaluations output ≤ time)
  pure output

/-- **The advantage in a game** against the permutation `f`, a call at `callPrice` steps: the most
any oracle program of at most `bits` bits wins the game against `f`, over a uniformly random salt,
with its output counted only if its run and the evaluations of checking the output, at `callPrice`
steps each, take at most `time` steps together (`checkedOutputFor`). -/
noncomputable def Game.advantageFor (game : Game) (G : SaltedGuest) (callPrice : ℕ)
    (f : Permutation) (time bits : ℕ) : ℝ≥0∞ :=
  ⨆ P : OracleProgram, ⨆ _ : P.bits ≤ bits,
    Pr[salt | ∃ output ∈ P.checkedOutputFor G game callPrice f salt time, game.Wins f salt output]

/-- **The average over a uniformly random permutation** of the Keccak state of a quantity of a
permutation. -/
noncomputable def permutationAverage (X : Permutation → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ π : Equiv.Perm KeccakState, X π) / Fintype.card (Equiv.Perm KeccakState)

/-- `𝔼[f | X]`: the average of `X` over a uniformly random permutation `f` of the Keccak state. -/
notation3 "𝔼[" (...) " | " r:(scoped X => permutationAverage X) "]" => r

/-- **Keccak-f is at most twice as easy as the average permutation** in a game of the guest `G`,
for programs of the same running time and length, at `c` steps a call. -/
def KeccakAsHardAsRandomFor (G : SaltedGuest) (c : ℕ) (game : Game) : Prop :=
  ∀ time bits : ℕ,
    game.advantageFor G c keccakF time bits ≤ 2 * 𝔼[f | game.advantageFor G c f time bits]

/-! ## The local games on the whole records -/

/-- **The four local games** on a player's whole records (`Records`), one part of the records for
each. -/
inductive LocalGame where
  /-- The collision game, on the collision records. -/
  | collision
  /-- The proof-challenge game, on the proof records. -/
  | badProofChallenge
  /-- The batching game, on the batching records. -/
  | badBatchingChallenge
  /-- The membership game, on the matrix records. -/
  | badMembershipChallenge

/-- **The local game is won** by a player's records for a salt, with Keccak-f[1600] replaced by
`f`: the game's predicate on its part of the records, Keccak-256 the sponge over `f` and
Keccak-f[1600] `f`. -/
def LocalGame.WonFor (game : LocalGame) (G : SaltedGuest) (f : KeccakState → KeccakState)
    (salt : Salt) (records : Records) : Prop :=
  let hash := spongeAnswers f
  let permutation := stateAnswers f
  match game with
  | .collision => WinsCollisionWith hash permutation G salt records.collisions
  | .badProofChallenge => WinsProofWith hash permutation G salt records.proofs
  | .badBatchingChallenge => WinsBatchingWith hash permutation G salt records.batchings
  | .badMembershipChallenge => WinsMembershipWith hash permutation G salt records.matrices

/-! ## The adversary against a random permutation -/

/-- **The answers of a permutation `f`** to queries: `f x` to a forward query at `x`, `f⁻¹ y` to an
inverse query at `y`. -/
def permutationImpl (f : Equiv.Perm KeccakState) :
    QueryImpl (Common.permutationOracleSpec KeccakState) Id
  | .forward x => pure (f x)
  | .inverse y => pure (f.symm y)

/-- **An adversary against a random permutation**, with at most `queries` queries and
`storedBits` stored bits: what it stores about the permutation before the salt is drawn, any
function of it; its computation after the salt, on the stored bits, the salt and its seed, with
forward and inverse queries to the permutation, at most `calls` of them; and the number of
evaluations, `checking`, within which checking its records counts. -/
structure IdealAdversary (G : SaltedGuest) (queries : ℝ≥0∞) (storedBits : ℕ) where
  /-- The bits stored about the permutation before the salt is drawn. -/
  store : Equiv.Perm KeccakState → BitVec storedBits
  /-- The computation after the salt, on the stored bits, the salt and its seed. -/
  compute : BitVec storedBits → Salt × Digest →
    OracleComp (Common.permutationOracleSpec KeccakState) Records
  /-- The most queries the computation asks. -/
  calls : ℕ
  /-- The computation asks at most `calls` queries. -/
  calls_le : ∀ stored input, Common.QueryCostAtMost (compute stored input) (fun _ ↦ 1) calls
  /-- The evaluations within which checking the records counts. -/
  checking : ℕ
  /-- The queries and the checking together are at most `queries`. -/
  queries_le : ((calls + checking : ℕ) : ℝ≥0∞) ≤ queries

variable {G : SaltedGuest} {queries : ℝ≥0∞} {storedBits : ℕ}

/-- **The adversary's output** against the permutation `f` for a salt: the bits it stores about
`f`; the salt's seed, Keccak-256 over `f` of the salt's string; its records, computed on the stored
bits, the salt and the seed with its queries answered by `f`; the records if checking them takes at
most its `checking` evaluations, nothing otherwise. -/
def IdealAdversary.output (adversary : IdealAdversary G queries storedBits)
    (f : Equiv.Perm KeccakState) (salt : Salt) : Option Records :=
  let stored := adversary.store f
  let seed := Id.run (keccak256With (fun state ↦ pure (f state)) (digestBytes salt ++ ivInput G.program))
  let records := Id.run (simulateQ (permutationImpl f) (adversary.compute stored (salt, seed)))
  if records.evaluations G ≤ adversary.checking then some records else none

/-- **The ideal advantage** in a local game: the most any adversary with at most `queries` queries
to a uniformly random permutation `f`, those of checking its output included, and `storedBits` bits
that may depend on `f`, wins the local game at `f`, over `f` and a uniformly random salt. -/
noncomputable def LocalGame.idealAdvantage (game : LocalGame) (G : SaltedGuest) (queries : ℝ≥0∞)
    (storedBits : ℕ) : ℝ≥0∞ :=
  ⨆ adversary : IdealAdversary G queries storedBits,
    Pr[draw : Equiv.Perm KeccakState × Salt |
      let f := draw.1
      let salt := draw.2
      ∃ output ∈ adversary.output f salt, game.WonFor G f salt output]

end
end Recursion.Salted
