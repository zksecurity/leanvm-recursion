/-
  Recursion.Salted.Node

  One node of the salted tree: the decoding explains the node's input, the statement digest binds
  at one seed, a node is explained or has an event, and its children are sound or its batching is
  bad.
-/

module

public import Recursion.Salted.Batch
public import Recursion.Salted.ProofInputs
public import LeanVM.Guest.Binding
public import Recursion.Extractor.TheoremE
public import Recursion.SecondDigest.Facts

/-!
# A node of the salted tree

Fix a knowledge-sound salted guest `G` and a seed `σ`.

* `nodeDecodingAt_of_execution`: an execution that is valid for the node's two digests gives a
  decoding that explains them: its seed is `σ`, the second digest.
* `saltedDigest_binds`: two statements of the bytecode's shape with node counts below `2^64 - 1`
  and one digest under `σ` are equal with equal counts, or two different strings among their
  preimages under `σ` and their keyed claim lists have one Keccak-256 digest (`CollidesAmong`).
* `node_soundAt`: at a node of node count below `2^64 - 1` whose proof is accepted with the answers
  under `σ` and whose deferred claim has the bytecode's shape, the node is explained under `σ`
  (`ExplainedAt`: its decoding is of its statement with its count), or an event of
  its proof or its decoding holds: an unlisted input, an unsupported member or residual passing the
  query group of a level whose word the list does not hold completely, a collision among the listed
  inputs, acceptance with the answers the list explains together with a bad group without an
  opening or an unsupported member or residual passing the query group of a level whose word the
  list holds completely, or a collision of the two statements' strings. The first five are the
  statement about one proof for the erasure-decoding extractor of the verifier with a second
  public digest at the answers under `σ` (`erasureCore`, `proofEvent_of_core`), the query event
  split by the completeness of the level's word.
* `children_soundAt`: an explained node's children, each with the node count the decoding gives it,
  are accepted with the answers under `σ` and their deferred claims hold, or its batching, of
  `log₂ |bytecode|` rounds over children of the bytecode's shape, is bad.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node

@[expose] public section

variable {G : SaltedGuest}

/-! ## The decoding -/

/-- **A valid execution gives a decoding that explains the input.** -/
theorem nodeDecodingAt_of_execution (hG : G.KnowledgeSound) {σ : Digest} {L : List Bytes}
    {s : NodeStatement} {n : ℕ} {π : Proof} {t : Execution G.program}
    (hx : nodeExecutionAt G σ L s n π = some t)
    (hv : SecondDigest.ValidExecution₂ G.program (nodeInputAt σ s n) t) :
    ∃ dec, nodeDecodingAt G σ L s n π = some dec ∧ ExplainsUnderSeed G (nodeInputAt σ s n) dec := by
  obtain ⟨dec, hout, hexp⟩ := hG _ t hv
  refine ⟨dec, ?_, hexp⟩
  simp only [nodeDecodingAt, hx, Option.bind_some, hout, Cost.decodeValue_encodeValue]

/-! ## Binding at one seed -/

/-- **Two different strings among `strings` have one Keccak-256 digest.** -/
def CollidesAmong (strings : List Bytes) : Prop :=
  ∃ x ∈ strings, ∃ y ∈ strings, x ≠ y ∧ keccak256 x = keccak256 y

/-- The keyed input is injective in the message. -/
theorem keyedInput_inj {σ : Digest} {x y : Bytes} (h : keyedInput σ x = keyedInput σ y) : x = y :=
  List.append_cancel_left h

/-- The salted preimage determines the keyed claim-list digests, the DA digest and, at a fixed point
length, the deferred claim and the node count's bytes. -/
theorem saltedPreimage_inj {σ : Digest} {s s' : NodeStatement} {n n' : ℕ}
    (hb : s.deferredClaim.bytecodePoint.length = s'.deferredClaim.bytecodePoint.length)
    (h : saltedStatementPreimage σ s n = saltedStatementPreimage σ s' n') :
    keyedHash σ (claimListPreimage xmssPublicKeyBytes s.claims.xmss) =
        keyedHash σ (claimListPreimage xmssPublicKeyBytes s'.claims.xmss) ∧
      keyedHash σ (claimListPreimage Sphincs.PublicKey.toBytes s.claims.sphincs) =
        keyedHash σ (claimListPreimage Sphincs.PublicKey.toBytes s'.claims.sphincs) ∧
      s.claims.daDigest = s'.claims.daDigest ∧ s.deferredClaim = s'.deferredClaim ∧
      nodeCountBytes n = nodeCountBytes n' := by
  have hc : s.deferredClaim.cells.length = s'.deferredClaim.cells.length := by
    simp [DeferredClaim.cells, hb]
  unfold saltedStatementPreimage statementPreimageFrom at h
  dsimp only at h
  obtain ⟨h12345, h6⟩ := List.append_inj h (by
    simp [digestBytes_length, paddedDeferredClaimCells, hc, List.length_flatMap,
      Guest.Binding.length_eBytes])
  obtain ⟨h1234, h5⟩ := List.append_inj h12345 (by simp [digestBytes_length])
  obtain ⟨h123, h4⟩ := List.append_inj h1234 (by simp [digestBytes_length])
  obtain ⟨h12, h3⟩ := List.append_inj h123 (by simp [digestBytes_length])
  obtain ⟨-, h2⟩ := List.append_inj h12 (by simp [digestBytes_length])
  have hp := Guest.Binding.flatMap_inj (n := 24) (by decide) Guest.Binding.length_eBytes
    (fun _ _ ↦ Guest.Binding.eBytes_inj) h5
  unfold paddedDeferredClaimCells at hp
  obtain ⟨hcells, -⟩ := List.append_inj hp hc
  exact ⟨digestBytes_injective h2, digestBytes_injective h3, digestBytes_injective h4,
    Guest.Binding.cells_inj hb hcells, h6⟩

/-- **The salted statement digest binds at one seed**: two statements whose deferred points have
one length, with node counts below `2^64 - 1`, whose digests under `σ` are equal are equal with
equal counts, or two different strings among their collision strings under `σ` have one Keccak-256
digest. -/
theorem saltedDigest_binds {σ : Digest} {s s' : NodeStatement} {n n' : ℕ}
    (hb : s.deferredClaim.bytecodePoint.length = s'.deferredClaim.bytecodePoint.length)
    (hn : n < 2 ^ 64 - 1) (hn' : n' < 2 ^ 64 - 1)
    (h : saltedStatementDigest σ s n = saltedStatementDigest σ s' n') :
    (s = s' ∧ n = n') ∨ CollidesAmong ((CollisionRecord.statement s n).strings σ ++
      (CollisionRecord.statement s' n').strings σ) := by
  by_cases h0 : saltedStatementPreimage σ s n = saltedStatementPreimage σ s' n'
  swap
  · exact Or.inr ⟨_, by simp [CollisionRecord.strings], _, by simp [CollisionRecord.strings], h0, h⟩
  obtain ⟨hx, hp, hda, hdef, hcount⟩ := saltedPreimage_inj hb h0
  have hnn := nodeCountBytes_inj hn hn' hcount
  by_cases h2 : claimListPreimage xmssPublicKeyBytes s.claims.xmss =
      claimListPreimage xmssPublicKeyBytes s'.claims.xmss
  swap
  · refine Or.inr ⟨_, by simp [CollisionRecord.strings], _, by simp [CollisionRecord.strings],
      fun he ↦ h2 (keyedInput_inj he), hx⟩
  by_cases h3 : claimListPreimage Sphincs.PublicKey.toBytes s.claims.sphincs =
      claimListPreimage Sphincs.PublicKey.toBytes s'.claims.sphincs
  swap
  · refine Or.inr ⟨_, by simp [CollisionRecord.strings], _, by simp [CollisionRecord.strings],
      fun he ↦ h3 (keyedInput_inj he), hp⟩
  left
  have e1 := Guest.Binding.xmssPreimage_inj h2
  have e2 := Guest.Binding.sphincsPreimage_inj h3
  refine ⟨?_, hnn⟩
  obtain ⟨⟨x, p, d⟩, c⟩ := s
  obtain ⟨⟨x', p', d'⟩, c'⟩ := s'
  dsimp only at e1 e2 hda hdef
  subst e1 e2 hda hdef
  rfl

/-! ## A node -/

/-- **A node is explained under `σ`**: its decoding is `σ`, the node's statement and node count,
and a witness and children's counts that satisfy the salted node relation under `σ`, with at most
`16` children. -/
def ExplainedAt (G : SaltedGuest) (σ : Digest) (n : TreeNode) : Prop :=
  ∃ dec, n.decoding = some dec ∧ dec.seed = σ ∧ dec.statement = n.statement ∧
    dec.nodeCount = n.nodeCount ∧
    SaltedNodeRelation G.bytecode σ n.statement n.nodeCount dec.witness dec.childCounts ∧
    dec.witness.children.length ≤ 16

/-- **An event of a node's proof or decoding** under `σ`, on the list `L` extended with the node's
proof's opening inputs. -/
def ProofEventAt (G : SaltedGuest) (σ : Digest) (L : List Bytes) (n : TreeNode) : Prop :=
  let answers := keyedAnswers G.program σ
  let list := L ++ proofInputs σ n.proof
  let V := SecondDigest.seededSecondDigest G.program (nodeInputAt σ n.statement n.nodeCount)
  QueryPassIncomplete V answers keccakPermAnswers list n.proof ∨
    Collision G.program answers list ∨
    (Accepted V (listedTable G.program answers list) keccakPermAnswers n.proof ∧
      (BadGroup V answers keccakPermAnswers list n.proof ∨
        QueryPassComplete V answers keccakPermAnswers list n.proof)) ∨
    ∃ dec, n.decoding = some dec ∧
      CollidesAmong ((CollisionRecord.statement n.statement n.nodeCount).strings σ ++
        (CollisionRecord.statement dec.statement dec.nodeCount).strings σ)

/-- **A bad batching at a node** under `σ`: its decoding has at most `16` children, of the
bytecode's shape under `σ`, hints of `log₂ |bytecode|` rounds, and a bad batching challenge from the
batching's seed call under `σ`. -/
def BatchEventAt (G : SaltedGuest) (σ : Digest) (n : TreeNode) : Prop :=
  ∃ dec, n.decoding = some dec ∧
    let children := saltedChildClaims σ dec.witness.children dec.childCounts
    dec.witness.children.length ≤ 16 ∧
      (∀ c ∈ children, Guest.Batch.ChildHasBytecodeShape G.bytecode c) ∧
      dec.witness.batchingHints.sumcheckMessages.length = Nat.log2 G.bytecode.length ∧
      BatchBadFrom (batchingSeed σ) G.bytecode children dec.witness.batchingHints

/-- **The events of the statement about one proof**, at a node whose extractor returns no execution
that is valid for the two digests. -/
theorem proofEvent_of_core {σ : Digest} {L : List Bytes} {s : NodeStatement} {n : ℕ} {π : Proof}
    (level : ℕ) (dec : Option SaltedDecoding)
    (hacc : Accepted (SecondDigest.seededSecondDigest G.program (nodeInputAt σ s n))
      (keyedAnswers G.program σ) keccakPermAnswers π)
    (hnot : ¬ ∃ t, nodeExecutionAt G σ L s n π = some t ∧
      SecondDigest.ValidExecution₂ G.program (nodeInputAt σ s n) t) :
    ProofEventAt G σ L ⟨level, s, n, π, dec⟩ := by
  set V := SecondDigest.seededSecondDigest G.program (nodeInputAt σ s n)
  set list := L ++ proofInputs σ π
  have hcore := erasureCore V (keyedAnswers G.program σ) keccakPermAnswers list π hacc hnot
  have hnu := not_unlisted_append_proofInputs G.program (nodeInputAt σ s n) σ L π
  have hl : Accepted V (listedTable G.program (keyedAnswers G.program σ) list)
      keccakPermAnswers π :=
    accepted_listed_append_proofInputs G.program (nodeInputAt σ s n) σ L π hacc
  rcases hcore with h | h | h | ⟨i, h⟩
  · exact absurd h hnu
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨hl, Or.inl h⟩))
  · by_cases hw : WordComplete V (keyedAnswers G.program σ) keccakPermAnswers list π i
    · exact Or.inr (Or.inr (Or.inl ⟨hl, Or.inr ⟨i, h, hw⟩⟩))
    · exact Or.inl ⟨i, h, hw⟩

/-- **A node is explained, or an event of its proof or decoding holds**: at a node of node count
below `2^64 - 1` whose proof is accepted with the answers under `σ` and whose deferred claim has the
bytecode's shape. -/
theorem node_soundAt (hG : G.KnowledgeSound) {σ : Digest} {L : List Bytes} {s : NodeStatement}
    {n : ℕ} {π : Proof} (level : ℕ) (hn : n < 2 ^ 64 - 1)
    (hacc : Accepted (SecondDigest.seededSecondDigest G.program (nodeInputAt σ s n))
      (keyedAnswers G.program σ) keccakPermAnswers π)
    (hs : s.deferredClaim.HasBytecodeShape G.bytecode) :
    ExplainedAt G σ ⟨level, s, n, π, nodeDecodingAt G σ L s n π⟩ ∨
      ProofEventAt G σ L ⟨level, s, n, π, nodeDecodingAt G σ L s n π⟩ := by
  by_cases hv : ∃ t, nodeExecutionAt G σ L s n π = some t ∧
      SecondDigest.ValidExecution₂ G.program (nodeInputAt σ s n) t
  swap
  · exact Or.inr (proofEvent_of_core level _ hacc hv)
  obtain ⟨t, hx, hvt⟩ := hv
  obtain ⟨dec, hdec, hseed, hexp, hrel, h16⟩ := nodeDecodingAt_of_execution hG hx hvt
  have hseed' : dec.seed = σ := by rw [hseed, nodeInputAt, publicInputDigest_ofDigest]
  have hd : saltedStatementDigest σ dec.statement dec.nodeCount = saltedStatementDigest σ s n := by
    rw [← hseed', hexp, hseed', nodeInputAt, publicInputDigest_ofDigest]
  rw [hseed'] at hrel
  have hshape := saltedBatched_shape hrel.2.2.2.1
  have hlt := hrel.2.2.2.2.lt_order h16
  rcases saltedDigest_binds (hs.trans hshape.symm) hn hlt hd.symm with ⟨he, hc⟩ | hc
  · refine Or.inl ⟨dec, hdec, hseed', he.symm, hc.symm, ?_, h16⟩
    show SaltedNodeRelation G.bytecode σ s n dec.witness dec.childCounts
    rw [he, hc]
    exact hrel
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨dec, hdec, hc⟩)))

/-- **An explained node's children are sound**, under `σ` with the node's deferred claim true:
every child, with the node count the witness's counts give it, has its proof accepted with the
answers under `σ` and its deferred claim true, or the batching, of `log₂ |bytecode|` rounds over
children of the bytecode's shape, has a bad challenge. -/
theorem children_soundAt {σ : Digest} {s : NodeStatement} {n : ℕ} {w : NodeWitness}
    {counts : List ℕ} (hN : SaltedNodeRelation G.bytecode σ s n w counts)
    (hs : s.deferredClaim.HoldsWithShape G.bytecode) :
    (∀ c k, (c, k) ∈ w.children.zip counts →
        Accepted (SecondDigest.seededSecondDigest G.program (nodeInputAt σ c.statement k))
          (keyedAnswers G.program σ) keccakPermAnswers c.proof ∧
          c.statement.deferredClaim.HoldsWithShape G.bytecode) ∨
      ((∀ c ∈ saltedChildClaims σ w.children counts,
          Guest.Batch.ChildHasBytecodeShape G.bytecode c) ∧
        w.batchingHints.sumcheckMessages.length = Nat.log2 G.bytecode.length ∧
        BatchBadFrom (batchingSeed σ) G.bytecode (saltedChildClaims σ w.children counts)
          w.batchingHints) := by
  obtain ⟨-, -, hch, hbat, -⟩ := hN
  by_cases hw : w.children = []
  · exact Or.inl fun c k hc ↦ absurd hc (by simp [hw])
  unfold SaltedDeferredClaimBatched at hbat
  simp only [hw, ↓reduceIte] at hbat
  have hf : ∀ c ∈ saltedChildClaims σ w.children counts,
      c.freshClaim.bytecodePoint.length = Nat.log2 G.bytecode.length := by
    intro c hc
    obtain ⟨⟨c', k⟩, hc', rfl⟩ := List.mem_map.mp hc
    exact verifyDeferredWithHash_shaped (hch c' k hc').2
  have hc : ∀ c ∈ saltedChildClaims σ w.children counts,
      c.carriedClaim.HasBytecodeShape G.bytecode := by
    intro c hc
    obtain ⟨⟨c', k⟩, hc', rfl⟩ := List.mem_map.mp hc
    exact (hch c' k hc').1
  rcases batchFrom_sound hbat hs hf hc with hok | hbad
  · refine Or.inl fun c k hcm ↦ ?_
    obtain ⟨hfr, hcar⟩ := hok _ (List.mem_map.mpr ⟨(c, k), hcm, rfl⟩)
    exact ⟨accepted_of_verifyDeferred hfr (hch c k hcm).2, hcar⟩
  · exact Or.inr ⟨fun c hcm ↦ ⟨hf c hcm, hc c hcm⟩, rounds_length_of_acceptsFrom hbat, hbad⟩

end
end Recursion.Salted
