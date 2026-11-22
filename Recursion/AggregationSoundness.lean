/-
  Recursion.AggregationSoundness

  The end statement: soundness of recursive aggregation for the salted leanVM, under one hypothesis
  on Keccak, for a correct salted guest.
-/

module

public import Recursion.NodeExtractor.Accepted
public import Recursion.NodeExtractor.Extractor
public import Recursion.ErasureTree.Top
public import RecursionStatement.Salted.Statement
public import RecursionStatement.Salted.TreeProgram

/-!
# Soundness of aggregation

**The statement** (`AggregationSoundness`). Take a salted guest `G` that is correct
(`SaltedGuest.Correct`), and a number `keccakCost` of steps of leanVM's cost machine that one
evaluation of Keccak-f[1600] costs. Assume, for every program `P` and budget, with `evaluations`
the Keccak-f evaluations in play for `P` (`keccakEvaluations`: its budget over `keccakCost` and
those of checking its output), that `P`, run on a uniformly random salt and its seed, wins each of
four games on what it outputs with probability at most

* a collision (`HasCollision`): `birthday evaluations + storedData P.bits evaluations`;
* a bad proof challenge (`HasBadProofChallenge`), a bad batching challenge
  (`HasBadBatchingChallenge`), a bad membership challenge (`HasBadMembershipChallenge`):
  `2 · evaluations` times the game's error (`proofChallengeError G`, `batchingError`,
  `membershipError`), plus the same two terms.

Then for every adversary program `A`, budget, number of proofs and size, the probability over the
salt that `A`'s output (`AdversaryOutput`) has an accepted root (`RootAccepted`) whose claims the
extracted tree does not hold (`ClaimsHeld`), that `A` is aware (`Aware`), that the tree has at most
`proofs` proofs (`proofCount`) and that the output has size at most `size` is at most

  `2 · evaluations · (2^-128 + 2^-177) + 4 · birthday evaluations +
    4 · storedData (A.bits + extractorBits G) evaluations`,

with `evaluations = (budget + extractionTime G proofs size) / keccakCost + checkingWork G proofs
size`.

**The definitions it names here.**

* `aggregationExtractor G`: the program that extracts the tree, the salted tree extractor
  (`treeProgramOf`) at the node extractor of the guest (`nodeExtractorOf G acceptedProofSize`).
* `extractorBits G`: the bits the reduction adds to the adversary's program, at that extractor
  (`boundedReductionBits`).
* `recordsBound G proofs size`: a bound on the weight of the records of an output within the two
  bounds, the reduction's bound on what it writes.
* `extractionTime G proofs size`: the reduction's budget besides the adversary's: the tree
  extractor's budget at depth `proofs` (a tree of at most `proofs` distinct nodes has fewer than
  `proofs` levels), the records writer's, the records checker's, and the entry's.
* `checkingWork G proofs size`: a bound on the evaluations of checking the reduction's records.
-/

namespace Recursion

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash Recursion.Salted Recursion.NodeExtractor Recursion.ErasureTree
open scoped ENNReal

@[expose] public section

/-- **The aggregation extractor** of the guest `G`: the salted tree extractor's program
(`treeProgramOf`) at the node extractor of `G` (`nodeExtractorOf G acceptedProofSize`, the program
`nodeProgramOf G.program`). On the seed, a depth and the adversary's output, it outputs the
distinct nodes of the tree extracted under the seed to that depth. -/
def aggregationExtractor (G : SaltedGuest) : MachineProgram :=
  treeProgramOf G (nodeExtractorOf G acceptedProofSize)

/-- **The bits the reduction adds to the adversary's program**: the bits of the aggregation
extractor's, the records writer's and the records checker's programs, of the reduction's entry,
and of the index at which the adversary's program is placed (`boundedReductionBits`). -/
def extractorBits (G : SaltedGuest) : ℕ := boundedReductionBits (aggregationExtractor G)

/-- **The bound on the records' weight** for an output of size at most `size` whose tree has at most
`proofs` distinct nodes: `8` for each unit of the output's size, for its list of inputs, which the
records name twice, and its root statement and proof; `2^14 · (D + 3)` for each node, for the
records of its statement, its proof and its decoding, each of size at most the guest's decoding
size bound `D`; and `2^14`. The reduction writes its records only if their weight
(`Records.weight`) is at most this bound. -/
def recordsBound (G : SaltedGuest) (proofs size : ℕ) : ℕ :=
  8 * size + 2 ^ 14 * proofs * (G.decodingSizeBound + 3) + 2 ^ 14

/-- **The extraction time**: the reduction's budget besides the adversary's, for an output of size
at most `size` whose tree has at most `proofs` distinct nodes. The salted tree extractor's budget
at depth `proofs` for `proofs` nodes (`saltedTreeBudget`, at the node extractor of the guest and
the guest's bounds on its decoder), the records writer's at `proofs` nodes (`writerBudget`), the
records checker's at the bound on the records' weight (`checkerBudget`), and `64` for the
reduction's entry. -/
def extractionTime (G : SaltedGuest) (proofs size : ℕ) : ℕ :=
  let extraction := saltedTreeBudget G (nodeExtractorOf G acceptedProofSize) G.decoderBudgetBound
    G.childClaimsBound proofs proofs size
  let writing := writerBudget proofs
  let checking := checkerBudget (recordsBound G proofs size)
  extraction + writing + checking + 64

/-- **The checking work**: a bound on the evaluations of Keccak-f[1600] that checking the
reduction's records takes, for any salt. The records' weight is at most the reduction's bound
(`recordsBound`), and the seed's hash and the IV input's hash take at most three evaluations for
each byte of the IV input and `16`. -/
def checkingWork (G : SaltedGuest) (proofs size : ℕ) : ℕ :=
  let records := recordsBound G proofs size
  let seedAndIv := 3 * (ivInput G.program).length + 16
  records + seedAndIv

/-- **Soundness of aggregation.** For a correct salted guest `G` and a number `keccakCost` of steps
that one evaluation of Keccak-f[1600] costs: if every program, on a uniformly random salt, wins each
of the four games on its output with probability at most its bound at the Keccak-f evaluations in
play for it, then for every adversary program `A`, budget, number of proofs and size, the root of
`A`'s output is accepted, a claim of the root is not held by the extracted tree, `A` is aware, the
tree has at most `proofs` proofs and the output has size at most `size` with probability at most
`2 · evaluations · (2^-128 + 2^-177) + 4 · birthday evaluations +
4 · storedData (A.bits + extractorBits G) evaluations`, where `evaluations` is the budget and the
extraction time over `keccakCost`, and the checking work. -/
def AggregationSoundness : Prop :=
  ∀ G : SaltedGuest, G.Correct → ∀ keccakCost : ℕ,
    (∀ (P : MachineProgram) (budget : ℕ),
      let evaluations := P.keccakEvaluations G keccakCost budget
      -- Collisions: two different salted hash inputs with one digest.
      Pr[salt | ∃ output ∈ P.output G salt budget, HasCollision G salt output] ≤
        birthday evaluations + storedData P.bits evaluations ∧
      -- A proof in which a group of Fiat–Shamir challenges is bad for the data committed before it.
      Pr[salt | ∃ output ∈ P.output G salt budget, HasBadProofChallenge G salt output] ≤
        2 * evaluations * proofChallengeError G + birthday evaluations +
          storedData P.bits evaluations ∧
      -- Child claims for which the challenge that combines them is bad.
      Pr[salt | ∃ output ∈ P.output G salt budget, HasBadBatchingChallenge G salt output] ≤
        2 * evaluations * batchingError + birthday evaluations + storedData P.bits evaluations ∧
      -- A data matrix that passes the membership test at its root's challenge
      -- with a row that is not a codeword.
      Pr[salt | ∃ output ∈ P.output G salt budget, HasBadMembershipChallenge G salt output] ≤
        2 * evaluations * membershipError + birthday evaluations +
          storedData P.bits evaluations) →
    ∀ (A : MachineProgram) (budget proofs size : ℕ),
      let evaluations : ℝ≥0∞ :=
        (budget + extractionTime G proofs size) / keccakCost + checkingWork G proofs size
      Pr[salt | ∃ output ∈ A.output G salt budget,
          RootAccepted G salt output ∧ ¬ ClaimsHeld G salt output ∧ Aware G salt output ∧
          proofCount G salt output ≤ proofs ∧ output.size ≤ size] ≤
        2 * evaluations * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) + 4 * birthday evaluations +
          4 * storedData (A.bits + extractorBits G) evaluations

end

end Recursion
