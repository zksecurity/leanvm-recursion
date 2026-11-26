/-
  RecursionStatement.AggregationSoundness

  The names of the end statement: the salted guest, a program's output, the games and their
  advantage, and the event.
-/

module

public import RecursionStatement.Salted.Comparison
public import RecursionStatement.Salted.Halves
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

* `P.output c f salt time`: a program's output against the permutation `f`, a call at `c` steps
  (`OracleProgram.outputFor`);
* `collisionGame`, `batchingGame`, `membershipGame`: three of the four games (`collisionGameFor`,
  `batchingGameFor`, `membershipGameFor`);
* `P.checkedOutput game c f salt time`: a program's output in a game with its check counted
  (`OracleProgram.checkedOutputFor`);
* `game.advantage c f time bits`: the advantage in a game (`Game.advantageFor`);
* `KeccakAsHardAsRandom c game`: the hypothesis on Keccak for a game (`KeccakAsHardAsRandomFor`);
* `proofGame`: the fourth game, over a pair of permutations `T` (`proofGameFor`, a `PairGame`);
* `game.advantage c T time bits` for a game over a pair: its advantage against `T`, whose programs
  may ask for each half (`PairGame.advantageFor`);
* `KeccakHalvesAsHardAsRandom c game`: the hypothesis on Keccak-f's halves for a game over a pair
  (`KeccakHalvesAsHardAsRandomFor`);
* `RootAccepted salt output`, `Aware salt output`, `WitnessesExtracted salt output`: the event's
  parts (`RootAcceptedFor`, `AwareFor`, `WitnessesExtractedFor`); the event's bound on the number of
  proofs is on the root's node count, `output.nodeCount`, which the root is accepted for.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Cost Recursion.Split
open LeanVM.SaltedGuest.End (saltedGuest)
open scoped ENNReal

@[expose] public section

/-- **A program's output** on a salt against the permutation `f` within `time` steps, a call at
`callPrice` steps: the program run on the salt and its seed under `f`, its result if the run takes
at most `time` steps, parsed. The steps that count toward `time` are the run's: its rounds' prices
on leanVM's cost machine and its calls for the permutation at `callPrice` steps each. It is
`OracleProgram.outputFor` at the salted guest. -/
noncomputable def OracleProgram.output {α : Type} [MachineDecoding α] (P : OracleProgram)
    (callPrice : ℕ) (f : Permutation) (salt : Salt) (time : ℕ) : Option α :=
  P.outputFor saltedGuest callPrice f salt time

/-- **The collision game**: two different salted hash inputs with one digest. It is
`collisionGameFor` at the salted guest. -/
noncomputable def collisionGame : Game := collisionGameFor saltedGuest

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

/-- Keccak-f is at most twice as easy as the average permutation in `game`, up to `2^-200`, for
programs of the same running time and length of at most `2^64` bits, at `c` steps a call. -/
def KeccakAsHardAsRandom (c : ℕ) (game : Game) : Prop :=
  ∀ time bits : ℕ, bits ≤ 2 ^ 64 →
    game.advantage c keccakF time bits ≤ 2 * 𝔼[f | game.advantage c f time bits] + 2⁻¹ ^ 200

/-- **The proof-challenge game**, a game over a pair `T = (U, V)` of permutations: an accepted
proof with a group of Fiat–Shamir challenges that is bad, for the doom at the two halves, for the
data committed before it, Keccak-256 the sponge over `V ∘ U`. It is `proofGameFor` at the salted
guest. -/
noncomputable def proofGame : PairGame := proofGameFor saltedGuest

/-- **The advantage in a game over a pair** against the pair `T`, a call of `V ∘ U` at `callPrice`
steps and a half query at `(callPrice + 1) / 2`: the most any oracle program of at most `bits` bits
wins the game against `T`, over a uniformly random salt, with its output counted only if its run
and the evaluations of checking the output, at `callPrice` steps each, take at most `time` steps
together (`OracleProgram.pairOutputFor`). It is `PairGame.advantageFor` at the salted guest. -/
noncomputable def PairGame.advantage (game : PairGame) (callPrice : ℕ) (T : PermutationPair)
    (time bits : ℕ) : ℝ≥0∞ :=
  game.advantageFor saltedGuest callPrice T time bits

/-- Keccak-f's halves are at most twice as easy as the average pair of permutations in `game`, a
game over a pair, up to `2^-200`, for programs of the same running time and length of at most
`2^64` bits, at `c` steps a call. -/
def KeccakHalvesAsHardAsRandom (c : ℕ) (game : PairGame) : Prop :=
  ∀ time bits : ℕ, bits ≤ 2 ^ 64 →
    game.advantage c keccakHalves time bits ≤ 2 * 𝔼[T | game.advantage c T time bits] + 2⁻¹ ^ 200

/-- **The root is accepted** for a salt: with `seed` the salt's seed, the root's node count is
positive, the verifier with a second public digest, with the IV `seed` and the keyed hash, accepts
the root proof for the digest under `seed` of the root statement with its node count, and `seed`,
the statement's deferred claim holds of the guest's bytecode, and the statement's DA digest is the
one the outer verifier expects under `seed` for the DA root. It is `RootAcceptedFor` at the salted
guest. -/
def RootAccepted (salt : Salt) (output : AdversaryOutput) : Prop :=
  RootAcceptedFor saltedGuest salt output

/-- **The adversary is aware** for a salt: at every node of the tree extracted under the salt's
seed, the list explains every run of the verifier with a second public digest that accepts the
node's proof, and holds completely the committed word of every level at which an unsupported member
or residual passes its query group. It is `AwareFor` at the salted guest. -/
def Aware (salt : Salt) (output : AdversaryOutput) : Prop :=
  AwareFor saltedGuest salt output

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
