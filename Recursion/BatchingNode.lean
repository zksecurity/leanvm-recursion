/-
  Recursion.BatchingNode

  At a node of the tree, the batching's bad case is the bounded batching's event at the deployed
  Keccak, for a node of fewer than `M` children.
-/

module

public import RecursionStatement.Generic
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
fewer than `M` children: **`boundedBatchFalse_of_node`**, the node's situation is
`BoundedBatchFalse keccakAnswers keccakPermAnswers M` on the node's batching stream, the event that
`Recursion.Rom.batching_rom` bounds. Bad challenges (`BatchBad`) are not needed for it: the false
child claim and the accepting batching are.

The child count is a condition, not a consequence: `NodeRelation` admits any number of children,
and `GuestKnowledgeSoundness` leaves the decoder a parameter, so nothing in leanVM's end statements
bounds a decoded witness's children. leanVM's guest proof does (`B1.Main.MainFacts.kids`,
`lg σ 6 ≤ 16`, the exponent of `main`'s `n_children_g`), but `ExplainsPublicInput` does not export
it.
-/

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

end
end Recursion
