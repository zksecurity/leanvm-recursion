/-
  RecursionStatement.Cost

  The end statement on the tree extractor's running time, in leanVM's cost model.
-/

module

public import RecursionStatement.Tree
public import LeanVM.Cost.EvaluationsProgram

/-!
# The tree extractor's running time

leanVM's formalization prices programs of a cost machine in 64-bit word operations
(`Cost.outputWithin program sizeBound budget input`: the output of a program of at most `sizeBound`
instructions whose run stays within `budget`). The tree extractor (`extractTree`,
`RecursionStatement/Tree.lean`) runs two programs of it at each node:

* **an extractor program `E`**, on the node's statement digest, its proof, and the Keccak-256
  evaluations at the listed inputs of at most `512` bytes (`listedEvaluations`), within the size
  bound of leanVM's knowledge extractor and the budget `nodeExtractorBudget`, which is leanVM's
  extractor budget (`Cost.leanVmKnowledgeExtractorBudget`) at the largest stack leanVM's verifier
  admits (`2^30` rows) and at the list's length. Its output, parsed, is the node's execution
  (`nodeExtractionRun`);
* **the decoder program `D`** on that execution, within its budget (`nodeDecoding`), at most
  `nodeDecoderBudget` on every execution the extractor returns: leanVM's decoder budget
  (`guestWitnessDecoderBudget`) at `2^35` steps and a memory of `2^30` words.

**`ExtractorRunningTime E D`**: the extractor program computes every node's execution
(`nodeExtractionRun = nodeExecution`); a tree of depth `d` has at most `maxTreeNodes d =
(16^(d+1) − 1)/15` nodes; and the budgets of the runs behind the tree (`treeRunsBudget`) sum to at
most `maxTreeNodes d · (nodeExtractorBudget L + nodeDecoderBudget)`. The end file proves it at
leanVM's compiled extractor on evaluations and compiled decoder.

**The node count** comes from leanVM's guest soundness: every execution leanVM's extractor returns
is valid, and on a valid execution guest soundness gives a decoding with at most `16` children.
So every node whose extraction succeeds is covered; a node whose extraction fails has no children.
For a decoder without guest soundness nothing bounds the number of a node's children but the
length of its decoded output, itself at most the decoder's budget.

**What is not counted** is the work between the runs, at each node: the Keccak-256 evaluations at
the listed inputs of at most `512` bytes (at most four Keccak-f[1600] calls each, linear in the
list's length), the node's statement digest (linear in the statement's encoding), the encoding of
each run's input (linear in the proof's and the list's size, and in the execution's memory, at
most `2^30` words), and the parsing of each run's output (linear in its size, at most the run's
budget).
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Node

@[expose] public section

/-- **The evaluations a node's extraction reads**: Keccak-256 at the listed inputs of at most
`512` bytes. -/
def listedEvaluations (L : List Bytes) : List (Bytes × Digest) :=
  Extraction.Fast.shortEvaluations (listedAnswers keccakAnswers L) L

/-- **The extractor program's budget at a node**: leanVM's extractor budget at a stack of `2^30`
rows, the largest its verifier admits, and at the list's length. -/
def nodeExtractorBudget (L : List Bytes) : ℕ :=
  Cost.leanVmKnowledgeExtractorBudget 30 L.length

/-- **A node's extraction as a run**: the extractor program `E` on the node's statement digest,
the listed evaluations and the proof, within the size bound of leanVM's knowledge extractor and
`nodeExtractorBudget`, its output parsed as an execution. -/
def nodeExtractionRun (E : Cost.MachineProgram) (L : List Bytes) (s : NodeStatement) (π : Proof) :
    Option (Execution Guest.guestProgram) :=
  (Cost.outputWithin E leanVmKnowledgeExtractorSizeBound (nodeExtractorBudget L)
      (Cost.encodeEvaluationsExtractorInput Guest.guestProgram (nodeInput s) (listedEvaluations L)
        π)).bind (Cost.decodeExecution Guest.guestProgram)

/-- **The decoder program's budget at a node**: leanVM's decoder budget
(`guestWitnessDecoderBudget`) at `2^35` steps and a memory of `2^30` words, with
`log2 (2^35 + 1) = 35`. -/
def nodeDecoderBudget : ℕ :=
  (2 ^ 35 + 1) * (2 ^ 21 + 2 ^ 13 * 35) + (70 * 30 + 374 + 2 ^ 23 + 2 ^ 14 * 35) * 2 ^ 30 +
    2 ^ 37 * (35 + 16)

/-- **The budgets of the runs behind the tree**: at each node, the extractor run's and, where it
returns an execution, the decoder run's on it. -/
def treeRunsBudget (D : Cost.MachineProgram) (L : List Bytes) (d : ℕ) (s : NodeStatement)
    (π : Proof) : ℕ :=
  ((extractTree D L d s π).map fun n ↦ nodeExtractorBudget L +
    (nodeExecution L n.statement n.proof).elim 0 guestWitnessDecoderBudget).sum

/-- The number of nodes of a tree of depth `d` with at most `16` children per node. -/
def maxTreeNodes (d : ℕ) : ℕ := (16 ^ (d + 1) - 1) / 15

/-- **The tree extractor's running time**: the extractor program `E` computes every node's
execution within `nodeExtractorBudget`; a tree of depth `d` has at most `maxTreeNodes d` nodes;
and the budgets of the extractor and decoder runs behind it sum to at most `maxTreeNodes d` times
`nodeExtractorBudget L + nodeDecoderBudget`. Not counted: the work between the runs (the module
docstring). -/
def ExtractorRunningTime (E D : Cost.MachineProgram) : Prop :=
  (∀ L s π, nodeExtractionRun E L s π = nodeExecution L s π) ∧
    ∀ L d s π, (extractTree D L d s π).length ≤ maxTreeNodes d ∧
      treeRunsBudget D L d s π ≤ maxTreeNodes d * (nodeExtractorBudget L + nodeDecoderBudget)

end
end Recursion
