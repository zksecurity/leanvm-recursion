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
(`SaltedGuest.Correct`). Programs are oracle programs (`OracleProgram`): programs of leanVM's cost
machine that may ask for a permutation of the Keccak state, forward or backward, at one step a
call. Assume that in each of the four games (`Game`), for every running time and every number of
bits, the advantage against Keccak-f[1600] (`Game.advantage G keccakF`: the most a program of at
most that many bits wins the game within that time, its records' check included) is at most twice
the average advantage against a uniformly random permutation (`𝔼[f | game.advantage G f time bits]`).

Then for every adversary `A`, running time, number of proofs and size, under two range hypotheses
on them, the probability over the salt that `A`'s output (`AdversaryOutput`) has an accepted root
(`RootAccepted`), that `A` is aware (`Aware`), that the tree extracted from it has at most `proofs`
proofs (`proofCount`), that the output has size at most `size`, and that the extracted witnesses are
not valid (`WitnessesExtracted`) is at most the total work, the adversary's time and the extractor's,
times `2^-122`. The range hypotheses bound the total work and the adversary's bits by `2^100` and
the number of proofs by `2^15`.

**The definitions it names here.**

* `aggregationExtractor G`: the program that extracts the tree, the salted tree extractor
  (`treeProgramOf`) at the node extractor of the guest (`nodeExtractorOf G acceptedProofSize`).
* `extractorBits G`: the bits the reduction adds to the adversary's program, at that extractor
  (`oracleReductionBits`).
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
resumption and finish, and of the index at which the adversary's program is placed
(`oracleReductionBits`). -/
def extractorBits (G : SaltedGuest) : ℕ := oracleReductionBits (aggregationExtractor G)

set_option warningAsError false in
/-- **Soundness of aggregation.** For a correct salted guest `G`: if in each of the four games,
for every running time and number of bits, Keccak-f[1600] is at most twice as easy as the average
permutation, then for every adversary `A`, running time, number of proofs and size within the range
hypotheses, the root of `A`'s output is accepted, `A` is aware, the extracted tree has at most
`proofs` proofs, the output has size at most `size` and the extracted witnesses are not valid with
probability at most `(time + 2^52 · proofs + 2^14 · size) · 2^-122`. The bound `2^15` on `proofs`
goes with the coefficient `2^52`; a larger bound goes with a larger coefficient (`2^55` at
`2^19`). -/
theorem aggregationSoundness (G : SaltedGuest) (hG : G.Correct)
    -- Keccak-f is at most twice as easy as the average permutation, in each of the four games,
    -- for programs of the same running time and length.
    (hKeccak : ∀ (game : Game) (time bits : ℕ),
      game.advantage G keccakF time bits ≤ 2 * 𝔼[f | game.advantage G f time bits])
    (A : OracleProgram) (time proofs size : ℕ)
    (hWork : time + 2 ^ 52 * proofs + 2 ^ 14 * size ≤ 2 ^ 100) (hBits : A.bits ≤ 2 ^ 100)
    (hProofs : proofs ≤ 2 ^ 15) :
    Pr[salt | ∃ output ∈ A.output G keccakF salt time,
        RootAccepted G salt output ∧ Aware G salt output ∧
        proofCount G salt output ≤ proofs ∧ output.size ≤ size ∧
        ¬ WitnessesExtracted G salt output] ≤
      (time + 2 ^ 52 * proofs + 2 ^ 14 * size) * 2⁻¹ ^ 122 := by
  sorry

end

end Recursion
