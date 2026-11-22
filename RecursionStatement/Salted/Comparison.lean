/-
  RecursionStatement.Salted.Comparison

  The four games as one predicate with the permutation an argument, and the most an adversary wins
  each against a uniformly random permutation.
-/

module

public import RecursionStatement.Salted.Generic
public import RecursionStatement.Salted.Statement
public import RecursionStatement.Salted.OracleProgram

/-!
# The games against Keccak-f and against a random permutation

**The games** (`Game`): a collision, a bad proof challenge, a bad batching challenge and a bad
membership challenge. **`game.WonFor G f salt records`** is the game won by a player's records for a
salt, with Keccak-f[1600] replaced by a function `f` of the Keccak state: Keccak-256 is the sponge
over `f` (`spongeAnswers f`) and Keccak-f[1600] is `f`. At leanVM's `keccakF1600` these are the
games of `RecursionStatement/Salted/Games.lean` (`SaltedGamesWithAnswersAtKeccak`).

**An adversary against a random permutation** (`IdealAdversary G queries storedBits`) is any
function, with its queries counted: it stores `storedBits` bits computed from the whole permutation
before the salt is drawn; after the salt, on those bits, the salt and its seed, it asks queries to
the permutation and its inverse, at most `calls` of them, and outputs records. Its output counts
only if checking the records takes at most `checking` evaluations of the permutation
(`Records.evaluations`, the seed's hash included), with `calls + checking ≤ queries`.

**The ideal advantage** (`game.idealAdvantage G queries storedBits`): over such adversaries, the
largest probability, over a uniformly random permutation `f` and a uniformly random salt, that the
adversary's output wins the game at `f`.

These definitions are for a general salted guest `G`, an argument of each. The end statement's
names, without `For` and without the guest argument, are these definitions at the salted guest
(`RecursionStatement/AggregationSoundness.lean`).
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Cost OracleComp
open scoped ENNReal

@[expose] public section

/-! ## The games -/

/-- The four games. -/
inductive Game where
  /-- Collisions: two different salted hash inputs with one digest. -/
  | collision
  /-- A proof with a group of Fiat–Shamir challenges that is bad for the data committed before it. -/
  | badProofChallenge
  /-- Child claims for which the challenge that combines them is bad. -/
  | badBatchingChallenge
  /-- A data matrix that passes the membership test with a row that is not a codeword. -/
  | badMembershipChallenge

/-- **Keccak-256's answers over a function `f`** of the Keccak state: every input answered by the
sponge over `f`. -/
def spongeAnswers (f : KeccakState → KeccakState) : Bytes → Option Digest :=
  fun input ↦ some (Id.run (keccak256With (fun state ↦ pure (f state)) input))

/-- **The answers of a function `f`** of the Keccak state: every state answered by `f`. -/
def stateAnswers (f : KeccakState → KeccakState) : KeccakState → Option KeccakState :=
  fun state ↦ some (f state)

/-- **The game is won** by a player's records for a salt, with Keccak-f[1600] replaced by `f`:
Keccak-256 the sponge over `f` and Keccak-f[1600] `f` in the game's predicate. -/
def Game.WonFor (game : Game) (G : SaltedGuest) (f : KeccakState → KeccakState) (salt : Salt)
    (records : Records) : Prop :=
  let hash := spongeAnswers f
  let permutation := stateAnswers f
  match game with
  | .collision => WinsCollisionWith hash permutation G salt records.collisions
  | .badProofChallenge => WinsProofWith hash permutation G salt records.proofs
  | .badBatchingChallenge => WinsBatchingWith hash permutation G salt records.batchings
  | .badMembershipChallenge => WinsMembershipWith hash permutation G salt records.matrices

/-! ## The advantage -/

/-- **The advantage in a game** against the permutation `f`: the most any oracle program of at
most `bits` bits wins the game at `f`, over a uniformly random salt, with its records counted only
if its run and the permutation calls of checking them take at most `time` steps together
(`checkedOutputFor`). -/
noncomputable def Game.advantageFor (game : Game) (G : SaltedGuest) (f : Permutation)
    (time bits : ℕ) : ℝ≥0∞ :=
  ⨆ P : OracleProgram, ⨆ _ : P.bits ≤ bits,
    Pr[salt | ∃ records ∈ P.checkedOutputFor G f salt time, game.WonFor G f salt records]

/-- **The average over a uniformly random permutation** of the Keccak state of a quantity of a
permutation. -/
noncomputable def permutationAverage (X : Permutation → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ π : Equiv.Perm KeccakState, X π) / Fintype.card (Equiv.Perm KeccakState)

/-- `𝔼[f | X]`: the average of `X` over a uniformly random permutation `f` of the Keccak state. -/
notation3 "𝔼[" (...) " | " r:(scoped X => permutationAverage X) "]" => r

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

/-- **The ideal advantage** in a game: the most any adversary with at most `queries` queries to a
uniformly random permutation `f`, those of checking its output included, and `storedBits` bits that
may depend on `f`, wins the game at `f`, over `f` and a uniformly random salt. -/
noncomputable def Game.idealAdvantage (game : Game) (G : SaltedGuest) (queries : ℝ≥0∞)
    (storedBits : ℕ) : ℝ≥0∞ :=
  ⨆ adversary : IdealAdversary G queries storedBits,
    Pr[draw : Equiv.Perm KeccakState × Salt |
      let f := draw.1
      let salt := draw.2
      ∃ output ∈ adversary.output f salt, game.WonFor G f salt output]

end
end Recursion.Salted
