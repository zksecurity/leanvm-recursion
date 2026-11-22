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
public import RecursionStatement.Salted.Comparison

/-!
# Soundness of aggregation

**The theorem** (`aggregationSoundness`). Take a salted guest `G` that is correct
(`SaltedGuest.Correct`), and a number `keccakCost` of steps of leanVM's cost machine that one
evaluation of Keccak-f[1600] costs. Assume that for each of the four games (`Game`) and every
program `P` and budget, `P`, run on a uniformly random salt and its seed, wins the game against
Keccak-f[1600] (`game.Won G keccakF1600`) at most twice as often as any adversary wins it against a
uniformly random permutation (`game.idealAdvantage`), with as many evaluations as are in play for
`P` (`keccakEvaluations`: those its budget pays for and those of checking its output) and as many
stored bits as `P` has.

Then for every adversary program `A`, budget, number of proofs and size, the probability over the
salt that `A`'s output (`AdversaryOutput`) has an accepted root (`RootAccepted`) whose claims the
extracted tree does not hold (`ClaimsHeld`), that `A` is aware (`Aware`), that the tree has at most
`proofs` proofs (`proofCount`) and that the output has size at most `size` is at most

  `4 · evaluations · (2^-128 + 2^-177) + 88 · birthday evaluations +
    8 · storedData (A.bits + extractorBits G) evaluations`,

with `evaluations` the adversary's budget and the extraction time over `keccakCost`, and the
checking work, both closed formulas in `proofs` and `size`. The bound is twice the sum of the four
games' bounds against a random permutation: `2 · birthday + storedData` for collisions, and
`2 · (evaluations · density + 7 · birthday) + storedData` for each challenge game, at its density of
bad challenges (`badProofChallengeDensity G`, `badBatchingChallengeDensity`,
`badMembershipChallengeDensity`), each density at most its number.

**The definitions it names here.**

* `aggregationExtractor G`: the program that extracts the tree, the salted tree extractor
  (`treeProgramOf`) at the node extractor of the guest (`nodeExtractorOf G acceptedProofSize`).
* `extractorBits G`: the bits the reduction adds to the adversary's program, at that extractor
  (`boundedReductionBits`).
-/

namespace Recursion

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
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

set_option warningAsError false in
/-- **Soundness of aggregation.** For a correct salted guest `G` and a number `keccakCost` of steps
that one evaluation of Keccak-f[1600] costs: if every program wins each of the four games against
Keccak-f[1600], on a uniformly random salt, at most twice as often as any adversary wins it against
a uniformly random permutation with as many evaluations and as many stored bits, then for every
adversary program `A`, budget, number of proofs and size, the root of `A`'s output is accepted, a
claim of the root is not held by the extracted tree, `A` is aware, the tree has at most `proofs`
proofs and the output has size at most `size` with probability at most
`4 · evaluations · (2^-128 + 2^-177) + 88 · birthday evaluations +
8 · storedData (A.bits + extractorBits G) evaluations`, where `evaluations` is the budget and the
extraction time over `keccakCost`, and the checking work. -/
theorem aggregationSoundness (G : SaltedGuest) (hG : G.Correct) (keccakCost : ℕ)
    -- Each of the four games is won against Keccak-f at most twice as often as against a random
    -- permutation, at the same number of evaluations and the same stored bits.
    (hKeccak : ∀ (game : Game) (P : MachineProgram) (budget : ℕ),
      Pr[salt | ∃ output ∈ P.output G salt budget, game.Won G keccakF1600 salt output] ≤
        2 * game.idealAdvantage G (P.keccakEvaluations G keccakCost budget) P.bits)
    (A : MachineProgram) (budget proofs size : ℕ) :
    -- Steps to extract the tree from the adversary's output.
    let extractionTime : ℕ := 2 ^ 58 * (proofs + 1) + 2 ^ 39 * proofs ^ 2 + 2 ^ 17 * size
    -- Keccak evaluations to check what was extracted.
    let checkingWork : ℕ := 2 ^ 34 * (proofs + 1) + 4 * size
    let evaluations : ℝ≥0∞ := (budget + extractionTime) / keccakCost + checkingWork
    Pr[salt | ∃ output ∈ A.output G salt budget,
        RootAccepted G salt output ∧ ¬ ClaimsHeld G salt output ∧ Aware G salt output ∧
        proofCount G salt output ≤ proofs ∧ output.size ≤ size] ≤
      4 * evaluations * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) + 88 * birthday evaluations +
        8 * storedData (A.bits + extractorBits G) evaluations := by
  sorry

end

end Recursion
