/-
  RecursionStatement.AggregationSoundness

  The names of the end statement: the salted guest, a program's output, the games and their
  advantage, and the event.
-/

module

public import RecursionStatement.Salted.Comparison
public import RecursionStatement.Salted.Event
public import LeanVM.SaltedGuest.EndDecoder

/-!
# The names of the end statement

The end statement (`aggregationSoundness`, `Recursion/AggregationSoundness.lean`) is about one
guest: leanVM's aggregation program with the salted hashing, the second public digest and a cap of
`2^20` signature claims on a node, with its compiled decoder (`saltedGuest`, leanVM's
`LeanVM/SaltedGuest/EndDecoder.lean`). The names the statement shows are defined here. Each is the
definition for a general salted guest, whose name ends in `For` and takes the guest as an argument,
at `saltedGuest`:

* `P.output c f salt time`: a program's output against the permutation `f`, a call at `c` steps,
  with the record of its calls (`OracleProgram.outputFor`);
* `collisionGame`, `proofChallengeGame`, `batchingGame`, `membershipGame`: the four games
  (`collisionGameFor`, `proofChallengeGameFor`, `batchingGameFor`, `membershipGameFor`);
* `P.checkedOutput game c f salt time`: a program's output in a game with its check counted
  (`OracleProgram.checkedOutputFor`);
* `game.advantage c f time bits`: the advantage in a game (`Game.advantageFor`);
* `KeccakAsHardAsRandom c game`: the hypothesis on Keccak for a game (`KeccakAsHardAsRandomFor`);
* `RootAccepted salt output`, `Aware salt output`, `proofCount salt output`,
  `WitnessesExtracted salt output`: the event's parts (`RootAcceptedFor`, `AwareFor`,
  `proofCountFor`, `WitnessesExtractedFor`).
-/

namespace Recursion.Salted

open LeanVM LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Cost
open LeanVM.SaltedGuest.End (saltedGuest)
open scoped ENNReal

@[expose] public section

/-- **A program's output** on a salt against the permutation `f` within `time` steps, a call at
`callPrice` steps: the program run on the salt and its seed under `f`, its calls recorded; if the
run takes at most `time` steps, its result parsed as a root statement, a root proof and a DA root,
with the result's size and the record of its calls. The steps that count toward `time` are the
run's: its rounds' prices on leanVM's cost machine and its calls for the permutation at `callPrice`
steps each. It is `OracleProgram.outputFor` at the salted guest. -/
noncomputable def OracleProgram.output (P : OracleProgram) (callPrice : ℕ) (f : Permutation)
    (salt : Salt) (time : ℕ) : Option AdversaryOutput :=
  P.outputFor saltedGuest callPrice f salt time

/-- **The collision game**: two different salted hash inputs with one digest. It is
`collisionGameFor` at the salted guest. -/
noncomputable def collisionGame : Game := collisionGameFor saltedGuest

/-- **The proof-challenge game**: an accepted proof with a group of Fiat–Shamir challenges that is
bad for the data committed before it. It is `proofChallengeGameFor` at the salted guest. -/
noncomputable def proofChallengeGame : Game := proofChallengeGameFor saltedGuest

/-- **The batching game**: child claims for which the challenge that combines them is bad. It is
`batchingGameFor` at the salted guest. -/
noncomputable def batchingGame : Game := batchingGameFor saltedGuest

/-- **The membership game**: a data matrix that passes the membership test at the challenge derived
from its root, with a row that is not a codeword. It is `membershipGameFor` at the salted guest. -/
noncomputable def membershipGame : Game := membershipGameFor saltedGuest

/-- **A program's checked output** in a game on a salt against the permutation `f` within `time`
steps, a call at `callPrice` steps: the program run on the salt and its seed under `f`, its result
read as an output of the game, if the run's steps and the evaluations of checking the output, at
`callPrice` steps each, are together at most `time`. It is `OracleProgram.checkedOutputFor` at the
salted guest. -/
noncomputable def OracleProgram.checkedOutput (P : OracleProgram) (game : Game) (callPrice : ℕ)
    (f : Permutation) (salt : Salt) (time : ℕ) : Option game.Output :=
  P.checkedOutputFor saltedGuest game callPrice f salt time

/-- **The advantage in a game** against the permutation `f`, a call at `callPrice` steps: the most
any oracle program of at most `bits` bits wins the game against `f`, over a uniformly random salt,
with its output counted only if its run and the evaluations of checking the output, at `callPrice`
steps each, take at most `time` steps together (`OracleProgram.checkedOutput`). It is
`Game.advantageFor` at the salted guest. -/
noncomputable def Game.advantage (game : Game) (callPrice : ℕ) (f : Permutation) (time bits : ℕ) :
    ℝ≥0∞ :=
  game.advantageFor saltedGuest callPrice f time bits

/-- Keccak-f is at most twice as easy as the average permutation in `game`, for programs of the
same running time and length, at `c` steps a call. -/
def KeccakAsHardAsRandom (c : ℕ) (game : Game) : Prop :=
  ∀ time bits : ℕ, game.advantage c keccakF time bits ≤ 2 * 𝔼[f | game.advantage c f time bits]

/-- **The root is accepted** for a salt: with `seed` the salt's seed, the verifier with a second
public digest, with the IV `seed` and the keyed hash, accepts the root proof for the root
statement's digest under `seed` and `seed`, the statement's deferred claim holds of the guest's
bytecode, and the statement's DA digest is the one the outer verifier expects under `seed` for the
DA root. It is `RootAcceptedFor` at the salted guest. -/
def RootAccepted (salt : Salt) (output : AdversaryOutput) : Prop :=
  RootAcceptedFor saltedGuest salt output

/-- **The adversary is aware** for a salt: at every node of the tree extracted under the salt's
seed, the list read off the record of its calls explains every run of the verifier with a second
public digest that accepts the node's proof, and holds completely the committed word of every level
at which an unsupported member or residual passes its query group. It is `AwareFor` at the salted
guest. -/
def Aware (salt : Salt) (output : AdversaryOutput) : Prop :=
  AwareFor saltedGuest salt output

/-- **The number of proofs in the tree** extracted under the salt's seed from the adversary's
output: the number of its distinct nodes (level, statement and proof), infinite for an infinite
tree. It is `proofCountFor` at the salted guest. -/
noncomputable def proofCount (salt : Salt) (output : AdversaryOutput) : ℕ∞ :=
  proofCountFor saltedGuest salt output

/-- **The witnesses are extracted** for a salt: the tree extracted under the salt's seed, which
the aggregation extractor outputs, holds the witnesses of the root statement's claims. Every
leanXMSS and every leanSPHINCS claim of the root statement has, at some node, a raw signature that
verifies; and for a DA root, some node's matrix opens the claim the outer verifier derives from the
root under the seed, and its rows are codewords of leanDA's Reed–Solomon code. It is
`WitnessesExtractedFor` at the salted guest. -/
def WitnessesExtracted (salt : Salt) (output : AdversaryOutput) : Prop :=
  WitnessesExtractedFor saltedGuest salt output

end
end Recursion.Salted
