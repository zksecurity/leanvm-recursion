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

* `P.output f salt time`: a program's output against the permutation `f`
  (`OracleProgram.outputFor`);
* `P.checkedOutput f salt time`: a program's output with its check counted
  (`OracleProgram.checkedOutputFor`);
* `game.Won f salt records`: the game won by a player's records (`Game.WonFor`);
* `game.advantage f time bits`: the advantage in a game (`Game.advantageFor`);
* `RootAccepted salt output`, `Aware salt output`, `proofCount salt output`,
  `WitnessesExtracted salt output`: the event's parts (`RootAcceptedFor`, `AwareFor`,
  `proofCountFor`, `WitnessesExtractedFor`).
-/

namespace Recursion.Salted

open LeanVM LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Cost
open LeanVM.SaltedGuest.End (saltedGuest)
open scoped ENNReal

@[expose] public section

/-- **A program's output** on a salt against the permutation `f` within `time` steps: the program
run on the salt and its seed under `f`, its result if the run takes at most `time` steps, parsed.
The steps that count toward `time` are the run's: its rounds' prices on leanVM's cost machine and
its calls for the permutation. It is `OracleProgram.outputFor` at the salted guest. -/
noncomputable def OracleProgram.output {α : Type} [MachineDecoding α] (P : OracleProgram)
    (f : Permutation) (salt : Salt) (time : ℕ) : Option α :=
  P.outputFor saltedGuest f salt time

/-- **A program's checked output** on a salt against the permutation `f` within `time` steps: the
program run on the salt and its seed under `f`, its result parsed as records, if the run's steps
and the permutation calls of checking the records are together at most `time`. It is
`OracleProgram.checkedOutputFor` at the salted guest. -/
noncomputable def OracleProgram.checkedOutput (P : OracleProgram) (f : Permutation) (salt : Salt)
    (time : ℕ) : Option Records :=
  P.checkedOutputFor saltedGuest f salt time

/-- **The game is won** by a player's records for a salt, with Keccak-f[1600] replaced by `f`:
Keccak-256 the sponge over `f` and Keccak-f[1600] `f` in the game's predicate. It is `Game.WonFor`
at the salted guest. -/
def Game.Won (game : Game) (f : KeccakState → KeccakState) (salt : Salt) (records : Records) :
    Prop :=
  game.WonFor saltedGuest f salt records

/-- **The advantage in a game** against the permutation `f`: the most any oracle program of at
most `bits` bits wins the game at `f` (`Game.Won`), over a uniformly random salt, with its records
counted only if its run and the permutation calls of checking them take at most `time` steps
together (`OracleProgram.checkedOutput`). It is `Game.advantageFor` at the salted guest. -/
noncomputable def Game.advantage (game : Game) (f : Permutation) (time bits : ℕ) : ℝ≥0∞ :=
  game.advantageFor saltedGuest f time bits

/-- **The root is accepted** for a salt: with `seed` the salt's seed, the verifier with a second
public digest, with the IV `seed` and the keyed hash, accepts the root proof for the root
statement's digest under `seed` and `seed`, the statement's deferred claim holds of the guest's
bytecode, and the statement's DA digest is the one the outer verifier expects under `seed` for the
DA root. It is `RootAcceptedFor` at the salted guest. -/
def RootAccepted (salt : Salt) (output : AdversaryOutput) : Prop :=
  RootAcceptedFor saltedGuest salt output

/-- **The adversary is aware** for a salt: at every node of the tree extracted under the salt's
seed, the list explains every run of the verifier with a second public digest that accepts the
node's proof, and holds completely the committed word of every level at which an unsupported member
or residual passes its query group. It is `AwareFor` at the salted guest. -/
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
