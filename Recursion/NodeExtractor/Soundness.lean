/-
  Recursion.NodeExtractor.Soundness

  Soundness of salted aggregation with the salted tree extractor program and the node extractor
  program, at a bound on the size of the proofs the deferring verifier accepts, and at the proved
  bound.
-/

module

public import Recursion.NodeExtractor.Accepted
public import Recursion.ErasureTree.Soundness

/-!
# The end statement

**`saltedAggregationSoundnessOfAcceptedSize`**: `SaltedAggregationSoundnessOfNodeExtractor` at the
node extractor `nodeExtractorOf G S`, so without a hypothesis on a program: for a knowledge-sound
salted guest whose decoder decodes within `B` and `C`, and a bound `S` on the size of the proofs
the deferring verifier with a second public digest accepts under a seed (`AcceptedWithin`), there
is a program of the cost machine at which, under the hypothesis on Keccak, the bad event's
probability is at most the bound, at the reduction's budget with the salted tree extractor's
budget formula at that node extractor.

**`saltedAggregationSoundnessOfNodeProgram`**: the same at `nodeExtractorOf G acceptedProofSize`,
the bound on the accepted proofs' size proved (`acceptedWithin`), so with no hypothesis on a program
besides the guest's: for a knowledge-sound salted guest whose decoder decodes within `B` and `C`
there is a program of the cost machine at which, under the hypothesis on Keccak, the bad event's
probability is at most the bound, at the reduction's budget with the salted tree extractor's budget
formula at the node extractor of the guest.
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Cost LeanVM.Extraction
open Recursion.Salted
open scoped ENNReal

@[expose] public section

/-- **Soundness of salted aggregation at a bound on the accepted proofs' size**: the bound of
`SaltedAggregationSoundnessOfNodeExtractor` at the node extractor `nodeExtractorOf G S`, for a
bound `S` on the size of the proofs the deferring verifier accepts. -/
def SaltedAggregationSoundnessOfAcceptedSize : Prop :=
  ∀ G : SaltedGuest, G.KnowledgeSound → ∀ B C : ℕ, G.DecodesWithin B C →
    ∀ S : ℕ, AcceptedWithin G S → ∃ extractor : MachineProgram,
    ∀ keccakCost : ℕ,
    (∀ (P : MachineProgram) (budget : ℕ),
      let S := P.bitLength
      let e := (budget : ℝ≥0∞) / keccakCost + checkEvaluations G P budget
      Pr[salt | ∃ r ∈ P.recordsOutput G budget salt, WinsCollision G salt r.collisions] ≤
          collisionBound S e ∧
        Pr[salt | ∃ r ∈ P.recordsOutput G budget salt, WinsProof G salt r.proofs] ≤
          zeroTestBound proofError S e ∧
        Pr[salt | ∃ r ∈ P.recordsOutput G budget salt, WinsBatching G salt r.batchings] ≤
          zeroTestBound batchingError S e ∧
        Pr[salt | ∃ r ∈ P.recordsOutput G budget salt, WinsMembership G salt r.matrices] ≤
          zeroTestBound membershipError S e) →
    ∀ (A : MachineProgram) (depth nodes budget : ℕ),
      let P := reductionProgram A extractor depth
      let budget' := saltedReductionBudget G (nodeExtractorOf G S) B C A depth nodes budget
      let S := A.bitLength + reductionBits extractor depth
      let e := (budget' : ℝ≥0∞) / keccakCost + checkEvaluations G P budget'
      Pr[salt | ∃ o ∈ A.treeOutput budget (saltInput G salt), SaltedRootAccepted G salt o ∧
          ¬ ClaimsHeldAt G salt depth o ∧ ¬ BreaksAwarenessAt G salt depth o ∧
          AtMostDistinctNodes nodes (saltedTree G (seedOfSalt G.program salt) depth o)] ≤
        2 * e * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) + 44 * e ^ 2 * 2⁻¹ ^ 256 + 8 * e ^ 2 * 2⁻¹ ^ 508 +
          4 * adviceBound S e

theorem saltedAggregationSoundnessOfAcceptedSize : SaltedAggregationSoundnessOfAcceptedSize :=
  fun G hG B C hD S hS ↦ ErasureTree.saltedAggregationSoundnessOfNodeExtractor G hG B C hD
    (nodeExtractorOf G S) (nodeExtractorOf_extracts G S hS)

/-- **Soundness of salted aggregation with the node extractor program**: the bound of
`SaltedAggregationSoundnessOfNodeExtractor` at the node extractor `nodeExtractorOf G
acceptedProofSize`, at which the proofs the deferring verifier accepts have their proved size. -/
def SaltedAggregationSoundnessOfNodeProgram : Prop :=
  ∀ G : SaltedGuest, G.KnowledgeSound → ∀ B C : ℕ, G.DecodesWithin B C →
    ∃ extractor : MachineProgram,
    ∀ keccakCost : ℕ,
    (∀ (P : MachineProgram) (budget : ℕ),
      let S := P.bitLength
      let e := (budget : ℝ≥0∞) / keccakCost + checkEvaluations G P budget
      Pr[salt | ∃ r ∈ P.recordsOutput G budget salt, WinsCollision G salt r.collisions] ≤
          collisionBound S e ∧
        Pr[salt | ∃ r ∈ P.recordsOutput G budget salt, WinsProof G salt r.proofs] ≤
          zeroTestBound proofError S e ∧
        Pr[salt | ∃ r ∈ P.recordsOutput G budget salt, WinsBatching G salt r.batchings] ≤
          zeroTestBound batchingError S e ∧
        Pr[salt | ∃ r ∈ P.recordsOutput G budget salt, WinsMembership G salt r.matrices] ≤
          zeroTestBound membershipError S e) →
    ∀ (A : MachineProgram) (depth nodes budget : ℕ),
      let P := reductionProgram A extractor depth
      let budget' :=
        saltedReductionBudget G (nodeExtractorOf G acceptedProofSize) B C A depth nodes budget
      let S := A.bitLength + reductionBits extractor depth
      let e := (budget' : ℝ≥0∞) / keccakCost + checkEvaluations G P budget'
      Pr[salt | ∃ o ∈ A.treeOutput budget (saltInput G salt), SaltedRootAccepted G salt o ∧
          ¬ ClaimsHeldAt G salt depth o ∧ ¬ BreaksAwarenessAt G salt depth o ∧
          AtMostDistinctNodes nodes (saltedTree G (seedOfSalt G.program salt) depth o)] ≤
        2 * e * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) + 44 * e ^ 2 * 2⁻¹ ^ 256 + 8 * e ^ 2 * 2⁻¹ ^ 508 +
          4 * adviceBound S e

theorem saltedAggregationSoundnessOfNodeProgram : SaltedAggregationSoundnessOfNodeProgram :=
  fun G hG B C hD ↦ saltedAggregationSoundnessOfAcceptedSize G hG B C hD _ (acceptedWithin G)

end

end Recursion.NodeExtractor
