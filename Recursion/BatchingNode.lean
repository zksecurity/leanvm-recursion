/-
  Recursion.BatchingNode

  At a node of the tree, the batching's bad case is the bounded batching's event at the deployed
  Keccak, for `17` children.
-/

module

public import RecursionStatement.Ideal
public import Recursion.Tree
public import Recursion.Total
public import LeanVM.Guest.Batch.Children
public import LeanVM.Guest.Batch.Prog

/-!
# The tree's batching event and the bounded program's

The tree charges `BatchBadAt` at a node whose witness holds its statement (`NodeRelation`) and
whose deferred claim holds, where leanVM's `children_sound` does not make every child's claims true.
There the node's batching accepts (`nodeRel_iff`: `batch` defers the node's claim), its children
have the bytecode's shapes (`ChildrenProven`, `verifyDeferred_shaped`), and its rounds the
bytecode's size (`batch_point_length`). leanVM's `runProof_batchAny` then says that the bounded
batching program, with Keccak-256 and Keccak-f[1600], accepts the node's stream if the node has
fewer than `M` children: `boundedBatchFalse_of_node`, the node's situation is
`BoundedBatchFalse keccakAnswers keccakPermAnswers M` on the node's batching stream, the event that
`Recursion.Rom.batching_rom` bounds. Bad challenges (`BatchBad`) are not needed for it: the false
child claim and the accepting batching are.

**`batchingAtNodes`**: at every node of the extracted tree, leanVM's guest soundness at its compiled
decoder (`compiledGuestKnowledgeSoundness`) gives the decoding `NodeRelation` and at most `16`
children (`ExplainsPublicInput`, `explains_of_nodeDecoding`), so the node is the bounded batching's
record for `M = 17`. -/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Guest.Batch
open LeanVM.Protocol.Compile.Rom

@[expose] public section

/-- **At a node where the batching accepts, the node's claim holds and some child claim is
false, with fewer than `M` children, the bounded batching program accepts the node's stream at
the deployed Keccak with a false child claim.** -/
theorem boundedBatchFalse_of_node {M : ℕ} (hM : M ≤ 2 ^ 64 - 1) {bytecode : List K}
    {seed : Digest} {s : NodeStatement} {w : NodeWitness}
    (hN : NodeRelation bytecode seed s w) (hs : s.deferredClaim.HoldsWithShape bytecode)
    (hne : w.children ≠ []) (hn : (childClaimsOf seed w).length < M)
    (hfalse : ¬ ∀ c ∈ childClaimsOf seed w,
      c.freshClaim.Holds bytecode ∧ c.carriedClaim.HoldsWithShape bytecode) :
    BoundedBatchFalse keccakAnswers keccakPermAnswers M bytecode
      ⟨batchingStream (childClaimsOf seed w) w.batchingHints, []⟩ := by
  obtain ⟨-, hch, -, -, hbat⟩ := nodeRel_iff.mp hN
  simp only [hne, ↓reduceIte] at hbat
  have hshape : ∀ c ∈ childClaimsOf seed w, ChildHasBytecodeShape bytecode c := by
    intro c hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    exact ⟨verifyDeferred_shaped (hch c' hc').2, (hch c' hc').1⟩
  have hr : w.batchingHints.sumcheckMessages.length = Nat.log2 bytecode.length := by
    rw [← batch_point_length hbat]
    exact hs.1
  have hacc := (runProof_batchAny hM hn hshape hr).mpr ⟨_, hbat, hs⟩
  refine ⟨?_, childClaimsOf seed w, hn, hshape, ?_, hfalse⟩
  · rw [show keccakAnswers = fun x ↦ some (keccak256 x) from rfl,
      show keccakPermAnswers = fun t ↦ some (keccakF1600 t) from rfl, verify_total]
    rw [← hacc]
    rfl
  · simp [batchingStream, cellsBeforeChallenge]

/-- **Every node of the tree is the bounded batching's record for `17` children.** -/
theorem batchingAtNodes (L : List Bytes) (depth : ℕ) (s : NodeStatement) (π : Proof)
    (n : TreeNode) (hn : n ∈ extractTree L depth s π) (dec : SeedStatementAndWitness)
    (hdec : n.decoding = some dec)
    (hs : dec.statement.deferredClaim.HoldsWithShape guestBytecode)
    (hfalse : ¬ ∀ c ∈ childClaimsOf dec.seed dec.witness,
      c.freshClaim.Holds guestBytecode ∧ c.carriedClaim.HoldsWithShape guestBytecode) :
    BoundedBatchFalse keccakAnswers keccakPermAnswers 17 guestBytecode
      ⟨batchingStream (childClaimsOf dec.seed dec.witness) dec.witness.batchingHints, []⟩ := by
  rw [decoding_of_mem_treeNodes hn] at hdec
  obtain ⟨-, hrel, hkids⟩ := explains_of_nodeDecoding hdec
  have hne : dec.witness.children ≠ [] := by
    intro h
    apply hfalse
    simp only [childClaimsOf, h, List.map_nil, List.not_mem_nil, false_implies, implies_true]
  have hn : (childClaimsOf dec.seed dec.witness).length < 17 := by
    rw [childClaimsOf, List.length_map]
    omega
  exact boundedBatchFalse_of_node (by norm_num) hrel hs hne hn hfalse

end
end Recursion
