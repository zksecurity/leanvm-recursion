/-
  Recursion.AggregationSoundness

  The end statement: soundness of recursive aggregation for the salted leanVM, under four hypotheses
  on Keccak, one a game each.
-/

import Recursion.Bounded.Soundness
import Recursion.GuestCorrect
import RecursionStatement.AggregationSoundness

/-!
# Soundness of aggregation

**The model.** Programs are oracle programs (`OracleProgram`): programs of leanVM's cost machine
that may ask for a permutation of the Keccak state, forward or backward, at `c` steps a call, the
price of a call. Nothing is assumed about what computing Keccak-f[1600] on the machine costs; a
reader who takes the theorems at a call price `c` as statements about all computations assumes that
Keccak-f[1600] is not computed on the machine in fewer than `c` steps.

**The theorem** (`aggregationSoundness`). The guest is the salted aggregation program
(`saltedGuest`), which is correct (`saltedGuest_correct`); the names of the statement are the
definitions for a general guest at it (`RecursionStatement/AggregationSoundness.lean`). Assume that
in each of three games (`collisionGame`, `batchingGame`, `membershipGame`) Keccak-f[1600] is at
most twice as easy as the average permutation (`KeccakAsHardAsRandom c`): for every running time
and every number of bits up to `2^64`, the advantage against Keccak-f[1600] (`game.advantage c
keccakF`: the most a program of at most that many bits wins the game within that time, its
output's check included) is at most twice the average advantage against a uniformly random
permutation, and `2^-200`. Assume the same of Keccak-f's two twelve-round halves `U` and `V` in the
proof-challenge game, a game over a pair of permutations (`proofGame`,
`KeccakHalvesAsHardAsRandom c`): there Keccak-256 is the sponge over `V ∘ U`, a challenge group is
bad for the doom at the two halves, and a program may ask for `V ∘ U` at `c` steps a call and for
each half at `(c + 1) / 2` steps (`proofGame.advantage c T`); at Keccak's halves (`keccakHalves`)
the advantage is at most twice the average over the pairs of permutations, and `2^-200`. The cap of `2^64` bits keeps out programs
that hold tables large enough to compute Keccak-f[1600] in fewer steps; the `2^-200` covers times
so short that a game is won only by luck of the permutations.

Then at every call price `c ≥ 32`, for every adversary `A` of at most `2^63` bits, running time,
number of proofs and size, under a range hypothesis on them, the probability over the salt that
`A`'s output (`AdversaryOutput`: a root statement with its node count, a root proof, a list and a
DA root) has a root accepted for its statement and node count (`RootAccepted`), that `A` is aware
(`Aware`), that the root's node count is at most `proofs`, that the output has size at most
`size`, and that the extracted witnesses are not valid (`WitnessesExtracted`) is at most
`((time + 2^51 · proofs + 2^12 · size) / c + 2^25 · proofs + 2 · size) · 2^-125`: the adversary's
time and the extractor's steps divided by `c`, the evaluations of checking the records and the
preparation's calls for the permutation, at most a `12`th of the size and `7`, counted in full.
The range hypothesis bounds that expression by `2^88`, which keeps `proofs` below `2^64 - 2`: the
count enters the statement's digest as a power of a generator of order `2^64 - 1`. The salted
guest's seed takes at most `2^21` evaluations (`seedEvaluations_saltedGuest`), which the term in
`proofs` absorbs.

**The exact bound** (`aggregationSoundnessExact`): at every call price `c ≥ 1`, under the same
hypotheses on Keccak, for an adversary of at most `2^63` bits and a work of at most `2^88`, the
probability is at most
`4 · work · (2^-128 + 2^-177) + 320 · birthday work +
2^48 · storedData (A.bits + extractorBits) work`,
with `work = aggregationWork c time proofs size`, the reduction's time divided by `c`. The
reduction has at most `A.bits + extractorBits + 439` bits, below `2^64`, and the four `2^-200` of
the hypotheses fit in the gap below `4 · work · 2^-177` (`bounds_sum_le`). The proof-challenge
game's part is the bound against stored data about a pair of halves (`SaltedSplitStoredBound`):
its trials at the forward completions, at most half of the `2 · work` half queries, give the main
term, and its preset edges, `6 (bits + 512) (4k + 2^23 · queries)` with `k` the salt string's
blocks, give the stored-data term. The end theorem is its rounding.

**The figures** (`aggregationFigures`): at `c = 2^12`, an adversary of at most `2^63` bits that
affords `2^60` calls, `2^12 · 2^60` steps, passes the event with at most `2^-65` for `40` proofs
and outputs of size at most `2^45`, for `273` and `2^48`, and for `1,300` and `2^50`. They are
evaluations of the exact bound.

These are the theorems for a general correct guest (`Recursion/Bounded/Soundness.lean`) at the
salted guest.

**The definitions it names here.**

* `aggregationExtractor`: the program that extracts the tree, the salted tree extractor
  (`treeProgramOf`) at the node extractor of the salted guest (`nodeExtractorOf`).
* `extractorBits`: the bits the reduction adds to the adversary's program, at the preparation's
  program and that extractor (`oracleReductionBits`), at most `2^47` (`extractorBits_le`).
* `aggregationWork`: the work behind the exact bound (`aggregationWorkFor`).
-/

namespace Recursion

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash Recursion.Salted Recursion.NodeExtractor Recursion.ErasureTree
open Recursion.Bounded
open LeanVM.SaltedGuest.End (saltedGuest)
open scoped ENNReal

/-- **The aggregation extractor**: the salted tree extractor's program (`treeProgramOf`) at the
node extractor of the salted guest (`nodeExtractorOf saltedGuest acceptedProofSize`, the program
`nodeProgramOf saltedGuest.program`). On the seed, a number of nodes and the prepared output
(`preparedOutput`), it outputs that many first nodes of the tree extracted under the seed. It is
`aggregationExtractorFor` at the salted guest. -/
noncomputable def aggregationExtractor : MachineProgram := aggregationExtractorFor saltedGuest

/-- **The bits the reduction adds to the adversary's program**: the bits of the preparation's, the
aggregation extractor's, the records writer's and the records checker's programs, of the
reduction's entry, resumption, finish and its rest, and of the index at which the adversary's
program is placed (`oracleReductionBits`). It is `extractorBitsFor` at the salted guest. -/
noncomputable def extractorBits : ℕ := extractorBitsFor saltedGuest

/-- **The reduction adds at most `2^47` bits**: at most the salted decoder's `2^26` bits and
`2^46`. -/
theorem extractorBits_le : extractorBits ≤ 2 ^ 47 :=
  extractorBitsFor_le saltedGuest saltedGuest_correct

/-- **The work behind the exact bound** at `c` steps a call: the reduction's time divided by `c`,
the most calls it makes and evaluations of checking its records together. It is
`aggregationWorkFor` at the salted guest. -/
noncomputable def aggregationWork (c time proofs size : ℕ) : ℕ :=
  aggregationWorkFor saltedGuest c time proofs size

/-- **The salted guest's seed takes at most `2^21` evaluations**: its bytecode has `2^19` rows. -/
theorem seedEvaluations_saltedGuest : seedEvaluations saltedGuest ≤ 2 ^ 21 :=
  seedEvaluations_le_of_logSize saltedGuest (Nat.le_of_eq rfl)

/-- **Soundness of aggregation, the exact bound.** At a call price `c ≥ 1`, under the hypotheses
on Keccak of `aggregationSoundness`, for every adversary `A` of at most `2^63` bits and every
running time, number of proofs and size whose work (`aggregationWork`, the reduction's time divided
by `c`) is at most `2^88`, the event of `aggregationSoundness` has probability at
most `4 · work · (2^-128 + 2^-177) + 320 · birthday work +
2^48 · storedData (A.bits + extractorBits) work`.

The proof leaves slack that a sharper argument could recover: the reduction's `17` steps a call to
forward the adversary's calls, which make the adversary's time count `(c + 18) / (c + 1)` times in
the reduction's, and the rounding of a node's extraction to `2^51` steps. -/
theorem aggregationSoundnessExact (c : ℕ) (hc : 1 ≤ c)
    (hCollision : KeccakAsHardAsRandom c collisionGame)
    (hProof : KeccakHalvesAsHardAsRandom c proofGame)
    (hBatching : KeccakAsHardAsRandom c batchingGame)
    (hMembership : KeccakAsHardAsRandom c membershipGame)
    (A : OracleProgram) (time proofs size : ℕ)
    (hWork : aggregationWork c time proofs size ≤ 2 ^ 88) (hBits : A.bits ≤ 2 ^ 63) :
    Pr[salt | ∃ output ∈ A.output c keccakF salt time,
        RootAccepted salt output ∧ Aware salt output ∧
        output.nodeCount ≤ proofs ∧ output.size ≤ size ∧
        ¬ WitnessesExtracted salt output] ≤
      4 * (aggregationWork c time proofs size : ℝ≥0∞) * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) +
        320 * birthday (aggregationWork c time proofs size) +
        2 ^ 48 * storedData (A.bits + extractorBits) (aggregationWork c time proofs size) :=
  aggregationSoundnessExact_of_correct saltedGuest saltedGuest_correct seedEvaluations_saltedGuest
    c hc hCollision hProof hBatching hMembership A time proofs size hWork hBits

/-- **Soundness of aggregation.** At a call price `c ≥ 32`: if in each of the collision, batching
and membership games, for every running time and number of bits up to `2^64`, Keccak-f[1600] is at
most twice as easy as the average permutation up to `2^-200`, and in the proof-challenge game
Keccak-f's halves are at most twice as easy as the average pair of permutations up to `2^-200`,
then for every adversary `A` of at most `2^63` bits, running
time, number of proofs and size within the range hypothesis, the root of `A`'s output is
accepted for its statement and node count, `A` is aware, the root's node count is at most `proofs`,
the output has size at most `size` and the extracted witnesses are not valid with probability at
most `((time + 2^51 · proofs + 2^12 · size) / c + 2^25 · proofs + 2 · size) · 2^-125`. -/
theorem aggregationSoundness (c : ℕ) (hc : 32 ≤ c)
    -- Keccak-f is at most twice as easy as the average permutation in three games, and its halves
    -- as the average pair of permutations in the proof-challenge game, up to `2^-200`, for
    -- programs of the same running time and length of at most `2^64` bits, at `c` steps a call.
    (hCollision : KeccakAsHardAsRandom c collisionGame)
    (hProof : KeccakHalvesAsHardAsRandom c proofGame)
    (hBatching : KeccakAsHardAsRandom c batchingGame)
    (hMembership : KeccakAsHardAsRandom c membershipGame)
    (A : OracleProgram) (time proofs size : ℕ)
    (hWork : (time + 2 ^ 51 * proofs + 2 ^ 12 * size) / c + 2 ^ 25 * proofs + 2 * size ≤ 2 ^ 88)
    (hBits : A.bits ≤ 2 ^ 63) :
    Pr[salt | ∃ output ∈ A.output c keccakF salt time,
        RootAccepted salt output ∧ Aware salt output ∧
        output.nodeCount ≤ proofs ∧ output.size ≤ size ∧
        ¬ WitnessesExtracted salt output] ≤
      ((time + 2 ^ 51 * proofs + 2 ^ 12 * size) / c + 2 ^ 25 * proofs + 2 * size) * 2⁻¹ ^ 125 :=
  aggregationSoundness_of_correct saltedGuest saltedGuest_correct seedEvaluations_saltedGuest c hc
    hCollision hProof hBatching hMembership A time proofs size hWork hBits

/-- **The figures**: under the hypotheses on Keccak at the call price `2^12`, an adversary of at
most `2^63` bits that affords `2^60` calls, running `2^12 · 2^60` steps, passes the event with a
root node count of at most `40` and an output of size at most `2^45` with probability at most
`2^-65`, and likewise with `273` proofs and `2^48`, and with `1,300` proofs and `2^50`. -/
theorem aggregationFigures
    (hCollision : KeccakAsHardAsRandom (2 ^ 12) collisionGame)
    (hProof : KeccakHalvesAsHardAsRandom (2 ^ 12) proofGame)
    (hBatching : KeccakAsHardAsRandom (2 ^ 12) batchingGame)
    (hMembership : KeccakAsHardAsRandom (2 ^ 12) membershipGame)
    (A : OracleProgram) (hBits : A.bits ≤ 2 ^ 63) :
    Pr[salt | ∃ output ∈ A.output (2 ^ 12) keccakF salt (2 ^ 12 * 2 ^ 60),
        RootAccepted salt output ∧ Aware salt output ∧
        output.nodeCount ≤ 40 ∧ output.size ≤ 2 ^ 45 ∧
        ¬ WitnessesExtracted salt output] ≤ 2⁻¹ ^ 65 ∧
    Pr[salt | ∃ output ∈ A.output (2 ^ 12) keccakF salt (2 ^ 12 * 2 ^ 60),
        RootAccepted salt output ∧ Aware salt output ∧
        output.nodeCount ≤ 273 ∧ output.size ≤ 2 ^ 48 ∧
        ¬ WitnessesExtracted salt output] ≤ 2⁻¹ ^ 65 ∧
    Pr[salt | ∃ output ∈ A.output (2 ^ 12) keccakF salt (2 ^ 12 * 2 ^ 60),
        RootAccepted salt output ∧ Aware salt output ∧
        output.nodeCount ≤ 1300 ∧ output.size ≤ 2 ^ 50 ∧
        ¬ WitnessesExtracted salt output] ≤ 2⁻¹ ^ 65 :=
  aggregationFigures_of_correct saltedGuest saltedGuest_correct seedEvaluations_saltedGuest
    hCollision hProof hBatching hMembership A hBits

end Recursion
