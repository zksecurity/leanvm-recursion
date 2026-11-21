/-
  RecursionStatement.Salted.Figures

  The salted tree extractor's budget and the resulting bound at leanVM's largest shape.
-/

module

public import RecursionStatement.Salted.TreeProgram

/-!
# The figures at leanVM's largest shape

The trees of the figures have `40`, `273` and `1,300` distinct nodes, each a proof of leanVM's
largest shape (a stack of `2^30` rows), on lists on which extraction can succeed: a list that
holds every committed word completely has `2^30` inputs a node, about `2^9` of encoding size an
input (a node's `64` bytes and a leaf's `384` or `512`), so the adversary's outputs have size at
most `2^45`, `2^48` and `2^50`.

**The bounds the figures take** (`FiguresBounds X B C`): the guest decoder's budget at most `2^57`
(leanVM's guest decoder's budget at `2^35` steps is about `2^56.35`), at most `2^20` signature
claims in a child's statement, and a node extractor within `2^54` at the indices and proofs of the
figures and on an accepted proof, whose accepted proofs have size at most `2^20`.

* **`SaltedTreeBudgetFigures`**: the salted tree extractor's budget is at most `9·2^60`, `2^66`
  and `9·2^65` at the three trees, for a depth below `2^64`;
* **`SaltedFigures`**: at `keccakCost = 1`, an adversary of budget at most `2^60` whose outputs
  have the figures' sizes, the reduction's bits at most `2^64` and the evaluations of checking the
  reduction program's records at most `2^60`, the bad event of `SaltedAggregationSoundness` with
  the salted tree extractor program has probability at most `2^-63`, `2^-60` and `2^-58`.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Cost
open scoped ENNReal

@[expose] public section

/-- **The bounds the figures take**: the guest decoder's budget at most `2^57`, at most `2^20`
claims in a child's statement, and the node extractor within `2^54` at indices of at most `51`
levels and proofs of size at most `2^50` and on an accepted proof, whose accepted proofs have size
at most `2^20`. -/
def FiguresBounds (X : NodeExtractor) (B C : ℕ) : Prop :=
  B ≤ 2 ^ 57 ∧ C ≤ 2 ^ 20 ∧ (∀ D s, D ≤ 51 → s ≤ 2 ^ 50 → X.price D s ≤ 2 ^ 54) ∧
    (∀ D, D ≤ 51 → X.acceptedPrice D ≤ 2 ^ 54) ∧ X.acceptedSize ≤ 2 ^ 20

/-- **The salted tree extractor's budget at the figures**: at most `9·2^60`, `2^66` and `9·2^65`
for trees of `40`, `273` and `1,300` distinct nodes on outputs of size at most `2^45`, `2^48` and
`2^50`, at a depth below `2^64`. -/
def SaltedTreeBudgetFigures : Prop :=
  ∀ (G : SaltedGuest) (X : NodeExtractor) (B C depth : ℕ), FiguresBounds X B C → depth < 2 ^ 64 →
    (∀ size, size ≤ 2 ^ 45 → saltedTreeBudget G X B C depth 40 size ≤ 9 * 2 ^ 60) ∧
    (∀ size, size ≤ 2 ^ 48 → saltedTreeBudget G X B C depth 273 size ≤ 2 ^ 66) ∧
    (∀ size, size ≤ 2 ^ 50 → saltedTreeBudget G X B C depth 1300 size ≤ 9 * 2 ^ 65)

/-- **Soundness of salted aggregation at a figure**: for a knowledge-sound salted guest whose
decoder decodes within `B` and `C` and a node extractor that extracts for it, within the figures'
bounds, there is a program of the cost machine such that, under the hypothesis on Keccak at
`keccakCost = 1`, for every adversary program of budget at most `2^60` whose outputs have size at
most `2^sizeLog`, at a depth below `2^64`, the reduction's bits at most `2^64` and the evaluations
of checking the reduction program's records at most `2^60`, the root is accepted, a claim is not
held, awareness is not broken and the tree has at most `nodes` distinct nodes with probability at
most `2^-boundLog`. -/
def SaltedFiguresAt (nodes sizeLog boundLog : ℕ) : Prop :=
  ∀ G : SaltedGuest, G.KnowledgeSound → ∀ B C : ℕ, G.DecodesWithin B C →
    ∀ X : NodeExtractor, X.Extracts G → FiguresBounds X B C → ∃ extractor : MachineProgram,
    (∀ (P : MachineProgram) (budget : ℕ),
      let S := P.bitLength
      let e := (budget : ℝ≥0∞) / (1 : ℕ) + checkEvaluations G P budget
      Pr[salt | ∃ r ∈ P.recordsOutput G budget salt, WinsCollision G salt r.collisions] ≤
          collisionBound S e ∧
        Pr[salt | ∃ r ∈ P.recordsOutput G budget salt, WinsProof G salt r.proofs] ≤
          zeroTestBound proofError S e ∧
        Pr[salt | ∃ r ∈ P.recordsOutput G budget salt, WinsBatching G salt r.batchings] ≤
          zeroTestBound batchingError S e ∧
        Pr[salt | ∃ r ∈ P.recordsOutput G budget salt, WinsMembership G salt r.matrices] ≤
          zeroTestBound membershipError S e) →
    ∀ (A : MachineProgram) (depth budget : ℕ), depth < 2 ^ 64 → budget ≤ 2 ^ 60 →
      (∀ salt output, A.outputWithinBudget budget (encodeValue (saltInput G salt)) = some output →
        output.size ≤ 2 ^ sizeLog) →
      A.bitLength + reductionBits extractor depth ≤ 2 ^ 64 →
      checkEvaluations G (reductionProgram A extractor depth)
          (saltedReductionBudget G X B C A depth nodes budget) ≤ 2 ^ 60 →
      Pr[salt | ∃ o ∈ A.treeOutput budget (saltInput G salt), SaltedRootAccepted G salt o ∧
          ¬ ClaimsHeldAt G salt depth o ∧ ¬ BreaksAwarenessAt G salt depth o ∧
          AtMostDistinctNodes nodes (saltedTree G (seedOfSalt G.program salt) depth o)] ≤
        2⁻¹ ^ boundLog

/-- **The figures**: at most `2^-63` for trees of `40` distinct nodes on outputs of size at most
`2^45`, `2^-60` for `273` on `2^48`, `2^-58` for `1,300` on `2^50`. -/
def SaltedFigures : Prop :=
  SaltedFiguresAt 40 45 63 ∧ SaltedFiguresAt 273 48 60 ∧ SaltedFiguresAt 1300 50 58

end
end Recursion.Salted
