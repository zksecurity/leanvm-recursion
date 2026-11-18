/-
  RecursionStatement.Cost

  The end statement on the tree extractor's running time, in leanVM's cost model.
-/

module

public import RecursionStatement.Tree
public import LeanVM.Cost.EvaluationsProgram
public import LeanVM.Cost.DecoderSpec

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

**The tree extractor as one program** (`TreeExtractorRunningTime T`): a program `T` of the same
machine, of size at most `treeExtractorSizeBound` (leanVM's two size bounds together), run on the
guest program, the list `L`, the depth `d`, the root statement `s` and its proof
(`encodeTreeExtractorInput`) within `treeExtractorBudget L d s`, has an output that, parsed by
`decodeTree`, is `extractTree compiledGuestWitnessDecoder L d s π`. The budget counts the work
between the runs as well: the guest's seed (Keccak-256 of the version tag and the guest's bytecode)
and the Keccak-256
evaluations at the listed inputs of at most `512` bytes once (`seedBudget`,
`listedEvaluationsBudget`); the root statement's digest at its size (`statementDigestBudget`, each
Keccak-256 call priced by blocks of `136` bytes, `keccakBlockBudget` each); and at each of at most
`maxTreeNodes d` nodes (`nodeBudget`) the two runs' budgets above, the digest of a statement a
decoded witness can hold (at most `2^30` claims and `24` deferred cells), the copy of the
execution's memory (at most `2^30` words) into the decoder's input, and the calls and list cells
that build the tree, whose depth and level counters have at most `limbCount d` limbs.
The root statement's size enters because the program hashes it; every other statement is read off
a decoded witness. The end file proves it for a program holding leanVM's compiled extractor on
evaluations and its compiled guest decoder.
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
`nodeExtractorBudget L + nodeDecoderBudget`. The work between the runs is counted by
`TreeExtractorRunningTime`. -/
def ExtractorRunningTime (E D : Cost.MachineProgram) : Prop :=
  (∀ L s π, nodeExtractionRun E L s π = nodeExecution L s π) ∧
    ∀ L d s π, (extractTree D L d s π).length ≤ maxTreeNodes d ∧
      treeRunsBudget D L d s π ≤ maxTreeNodes d * (nodeExtractorBudget L + nodeDecoderBudget)

/-! ## The tree extractor as one program -/

/-- A tree node's encoding: its level, statement, proof and decoding. -/
instance : Cost.MachineEncoding TreeNode :=
  ⟨fun n ↦ .constructor 0 [Cost.encodeValue n.level, Cost.encodeValue n.statement, Cost.encodeValue n.proof,
    Cost.encodeValue n.decoding]⟩

/-- A tree node from its encoding. -/
instance : Cost.MachineDecoding TreeNode where
  decodeValue
    | .constructor 0 [l, s, p, d] => do
      pure ⟨← Cost.decodeValue l, ← Cost.decodeValue s, ← Cost.decodeValue p, ← Cost.decodeValue d⟩
    | _ => none

/-- **A tree from its encoding**: its nodes, in order; `none` on anything else. -/
def decodeTree : Cost.MachineValue → Option (List TreeNode) := Cost.decodeValue

/-- **The tree extractor's input**: the guest program, the list, the depth, the root statement and
its proof. -/
def encodeTreeExtractorInput (L : List Bytes) (d : ℕ) (s : NodeStatement) (π : Proof) :
    Cost.MachineValue :=
  .constructor 0 [Cost.encodeValue Guest.guestProgram, Cost.encodeValue L, Cost.encodeValue d,
    Cost.encodeValue s, Cost.encodeValue π]

/-- **The tree extractor program's size bound**: leanVM's two, its knowledge extractor's and its
guest decoder's (`14640 + 463560`), the program holding both compiled programs once. -/
def treeExtractorSizeBound : ℕ := leanVmKnowledgeExtractorSizeBound + guestWitnessDecoderSizeBound

/-- **A block's absorption in Keccak-256**: Keccak-f[1600] (leanVM's compiled permutation, at most
`335259`), the block's `17` lanes read off its bytes and XORed into the state, the block cut off
the input and the test of what remains. -/
def keccakBlockBudget : ℕ := 774000

/-- **A node's public input** for a statement of at most `claims` signature claims and `cells`
deferred cells: Keccak-256 of the two claim lists (`64` bytes a claim) and of the statement's
preimage (`152` bytes and `24` a cell), `⌊n/136⌋ + 1` blocks for `n` bytes, the claims' and cells'
bytes, and the digest's four lanes. -/
def statementDigestBudget (claims cells : ℕ) : ℕ :=
  (64 * claims / 136 + (24 * cells + 152) / 136 + 3) * keccakBlockBudget + 3201 * claims +
    1856 * cells + 12449

/-- **The listed evaluations**: per listed input, the test of its length and, at most `512` bytes,
its Keccak-256 digest (four blocks). -/
def listedEvaluationsBudget (L : List Bytes) : ℕ := L.length * (4 * keccakBlockBudget + 8286) + 3

/-- **The guest's seed**: its bytecode's `2^23` words (leanVM's `bytecodeWordsPrice 19`), their
bytes, and Keccak-256 of them after the version tag, `2^26 + 9` bytes. -/
def seedBudget : ℕ :=
  ((2 ^ 26 + 9) / 136 + 1) * keccakBlockBudget + 435 * 2 ^ 23 + (5712 * 2 ^ 19 + 947) + 216

/-- **A node's budget** in a tree of depth `d`: the extractor's and the decoder's budgets, the
public input of a child's statement (at most `2^30` claims, the slots of a memory of `2^30` words,
and `24` deferred cells), the copy of the execution's memory (at most `2^30` words) into the
decoder's input, and the tree's bookkeeping, at most `16` children of a depth and a level of
`limbCount d` limbs each. -/
def nodeBudget (L : List Bytes) (d : ℕ) : ℕ :=
  nodeExtractorBudget L + nodeDecoderBudget + statementDigestBudget (2 ^ 30) 24 + 24 * 2 ^ 30 +
    18 * Cost.limbCount d + 600

/-- **The tree extractor's budget**: the guest's seed and the listed evaluations once, the root
statement's public input at its size, and `maxTreeNodes d` nodes. -/
def treeExtractorBudget (L : List Bytes) (d : ℕ) (s : NodeStatement) : ℕ :=
  seedBudget + listedEvaluationsBudget L +
    statementDigestBudget (s.claims.xmss.length + s.claims.sphincs.length)
      s.deferredClaim.cells.length +
    maxTreeNodes d * nodeBudget L d + 28

/-- **The tree extractor's running time, as one program**: the program `T`, of size at most
`treeExtractorSizeBound`, run on the guest program, the list, the depth, the root statement and
proof (`encodeTreeExtractorInput`) within `treeExtractorBudget`, outputs the tree: its output,
parsed, is `extractTree compiledGuestWitnessDecoder L d s π`. -/
def TreeExtractorRunningTime (T : Cost.MachineProgram) : Prop :=
  ∀ L d s π, (Cost.outputWithin T treeExtractorSizeBound (treeExtractorBudget L d s)
      (encodeTreeExtractorInput L d s π)).bind decodeTree =
    some (extractTree Cost.compiledGuestWitnessDecoder L d s π)

end
end Recursion
