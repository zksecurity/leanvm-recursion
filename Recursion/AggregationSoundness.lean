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

**The theorem** (`aggregationSoundness`). Take a salted guest `G` that is correct
(`SaltedGuest.Correct`), and a number `keccakCost` of steps of leanVM's cost machine that one
evaluation of Keccak-f[1600] costs. Assume, for every program `P` and budget, with `evaluations`
the Keccak-f evaluations in play for `P` (`keccakEvaluations`: those its budget pays for and those
of checking its output), that `P`, run on a uniformly random salt and its seed, wins each of four
games on what it outputs with probability at most:

* a collision (`HasCollision`): `2 · birthday evaluations + storedData P.bits evaluations`;
* a bad proof challenge (`HasBadProofChallenge`), a bad batching challenge
  (`HasBadBatchingChallenge`), a bad membership challenge (`HasBadMembershipChallenge`):
  `2 · (evaluations · density + 7 · birthday evaluations) + storedData P.bits evaluations`, at the
  game's density of bad challenges (`badProofChallengeDensity G`, `badBatchingChallengeDensity`,
  `badMembershipChallengeDensity`).

The bracket is the bound for an ideal permutation without stored data, and the factor `2` that of
the transfer from values of the permutation fixed in advance to stored data.

Then for every adversary program `A`, budget, number of proofs and size, the probability over the
salt that `A`'s output (`AdversaryOutput`) has an accepted root (`RootAccepted`) whose claims the
extracted tree does not hold (`ClaimsHeld`), that `A` is aware (`Aware`), that the tree has at most
`proofs` proofs (`proofCount`) and that the output has size at most `size` is at most

  `2 · evaluations · (2^-128 + 2^-177) + 44 · birthday evaluations +
    4 · storedData (A.bits + extractorBits G) evaluations`,

with `evaluations` the adversary's budget and the extraction time over `keccakCost`, and the
checking work, both closed formulas in `proofs` and `size`.

**The definitions it names here.**

* `aggregationExtractor G`: the program that extracts the tree, the salted tree extractor
  (`treeProgramOf`) at the node extractor of the guest (`nodeExtractorOf G acceptedProofSize`).
* `extractorBits G`: the bits the reduction adds to the adversary's program, at that extractor
  (`boundedReductionBits`).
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

set_option warningAsError false in
/-- **Soundness of aggregation.** For a correct salted guest `G` and a number `keccakCost` of steps
that one evaluation of Keccak-f[1600] costs: if every program, on a uniformly random salt, wins each
of the four games on its output with probability at most its bound at the Keccak-f evaluations in
play for it, then for every adversary program `A`, budget, number of proofs and size, the root of
`A`'s output is accepted, a claim of the root is not held by the extracted tree, `A` is aware, the
tree has at most `proofs` proofs and the output has size at most `size` with probability at most
`2 · evaluations · (2^-128 + 2^-177) + 44 · birthday evaluations +
4 · storedData (A.bits + extractorBits G) evaluations`, where `evaluations` is the budget and the
extraction time over `keccakCost`, and the checking work. -/
theorem aggregationSoundness (G : SaltedGuest) (hG : G.Correct) (keccakCost : ℕ)
    (hKeccak : ∀ (P : MachineProgram) (budget : ℕ),
      let evaluations := P.keccakEvaluations G keccakCost budget
      -- Collisions: two different salted hash inputs with one digest.
      Pr[salt | ∃ output ∈ P.output G salt budget, HasCollision G salt output] ≤
        2 * birthday evaluations + storedData P.bits evaluations ∧
      -- A proof with a group of Fiat–Shamir challenges that is bad for the data committed before it.
      Pr[salt | ∃ output ∈ P.output G salt budget, HasBadProofChallenge G salt output] ≤
        2 * (evaluations * badProofChallengeDensity G + 7 * birthday evaluations) +
          storedData P.bits evaluations ∧
      -- Child claims for which the challenge that combines them is bad.
      Pr[salt | ∃ output ∈ P.output G salt budget, HasBadBatchingChallenge G salt output] ≤
        2 * (evaluations * badBatchingChallengeDensity + 7 * birthday evaluations) +
          storedData P.bits evaluations ∧
      -- A data matrix that passes the membership test with a row that is not a codeword.
      Pr[salt | ∃ output ∈ P.output G salt budget, HasBadMembershipChallenge G salt output] ≤
        2 * (evaluations * badMembershipChallengeDensity + 7 * birthday evaluations) +
          storedData P.bits evaluations)
    (A : MachineProgram) (budget proofs size : ℕ) :
    -- Steps to extract the tree from the adversary's output.
    let extractionTime : ℕ := 2 ^ 58 * (proofs + 1) + 2 ^ 39 * proofs ^ 2 + 2 ^ 17 * size
    -- Keccak evaluations to check what was extracted.
    let checkingWork : ℕ := 2 ^ 24 * (proofs + 1) + 4 * size
    let evaluations : ℝ≥0∞ := (budget + extractionTime) / keccakCost + checkingWork
    Pr[salt | ∃ output ∈ A.output G salt budget,
        RootAccepted G salt output ∧ ¬ ClaimsHeld G salt output ∧ Aware G salt output ∧
        proofCount G salt output ≤ proofs ∧ output.size ≤ size] ≤
      2 * evaluations * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) + 44 * birthday evaluations +
        4 * storedData (A.bits + extractorBits G) evaluations := by
  sorry

end

end Recursion
