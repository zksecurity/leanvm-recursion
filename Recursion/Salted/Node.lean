/-
  Recursion.Salted.Node

  One node of the salted tree: the decoding explains the node's input, the statement digest binds
  at one seed, a node is explained or has an event, and its children are sound or its batching is
  bad.
-/

module

public import Recursion.Salted.Batch
public import LeanVM.Guest.Binding
public import Recursion.Extractor.TheoremE
public import Recursion.Extractor.Valid

/-!
# A node of the salted tree

Fix a knowledge-sound salted guest `G` and a seed `σ`.

* `nodeDecodingAt_explains`: a node's decoding explains its public input under the decoded seed,
  and an execution gives a decoding.
* `saltedDigest_binds`: two statements of the bytecode's shape with one digest under `σ` are equal,
  or two different strings among their preimages under `σ` and their keyed claim lists have one
  Keccak-256 digest (`CollidesAmong`).
* `node_soundAt`: at a node whose proof is accepted with the answers under `σ` and whose deferred
  claim has the bytecode's shape, the node is explained under `σ` (`ExplainedAt`), or an event of
  its proof or its decoding holds: an unlisted input, an unsupported member or residual passing the
  query group of a level whose word the list does not hold completely, a collision among the listed
  inputs, acceptance with the answers the list explains together with a bad group without an
  opening or an unsupported member or residual passing the query group of a level whose word the
  list holds completely, a decoded seed other than `σ` with the node's digest, the two statements
  of the bytecode's shape (a seed link), or a
  collision of the two statements' strings. The first five are the statement about one proof for
  the erasure-decoding extractor at the answers under `σ` (`erasureCore`), the query event split by
  the completeness of the level's word; the decoded seed is linked to `σ` only through the digest,
  as the guest reads its seed as a hint.
* `children_soundAt`: an explained node's children are accepted with the answers under `σ` and
  their deferred claims hold, or its batching, of `log₂ |bytecode|` rounds over children of the
  bytecode's shape, is bad.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node

@[expose] public section

variable {G : SaltedGuest}

/-! ## The decoding -/

/-- **An execution gives a decoding that explains the input.** -/
theorem nodeDecodingAt_of_execution (hG : G.KnowledgeSound) {σ : Digest} {L : List Bytes}
    {s : NodeStatement} {π : Proof} {t : Execution G.program}
    (hx : nodeExecutionAt G σ L s π = some t) :
    ∃ dec, nodeDecodingAt G σ L s π = some dec ∧ ExplainsUnderSeed G (nodeInputAt σ s) dec := by
  have hv : ValidExecution G.program (nodeInputAt σ s) t := extractE_valid hx
  obtain ⟨dec, hout, hexp⟩ := hG _ t hv
  refine ⟨dec, ?_, hexp⟩
  simp only [nodeDecodingAt, hx, Option.bind_some, hout, Cost.decodeDecoded_enc]

/-- **A node's decoding explains its input.** -/
theorem nodeDecodingAt_explains (hG : G.KnowledgeSound) {σ : Digest} {L : List Bytes}
    {s : NodeStatement} {π : Proof} {dec : SeedStatementAndWitness}
    (h : nodeDecodingAt G σ L s π = some dec) : ExplainsUnderSeed G (nodeInputAt σ s) dec := by
  rcases hx : nodeExecutionAt G σ L s π with _ | t
  · simp only [nodeDecodingAt, hx, Option.bind_none, reduceCtorEq] at h
  · obtain ⟨dec', h', hexp⟩ := nodeDecodingAt_of_execution hG hx
    rw [h'] at h
    cases h
    exact hexp

/-! ## Binding at one seed -/

/-- **Two different strings among `strings` have one Keccak-256 digest.** -/
def CollidesAmong (strings : List Bytes) : Prop :=
  ∃ x ∈ strings, ∃ y ∈ strings, x ≠ y ∧ keccak256 x = keccak256 y

/-- The keyed input is injective in the message. -/
theorem keyedInput_inj {σ : Digest} {x y : Bytes} (h : keyedInput σ x = keyedInput σ y) : x = y :=
  List.append_cancel_left h

/-- The salted preimage determines the keyed claim-list digests, the DA digest and, at a fixed point
length, the deferred claim. -/
theorem saltedPreimage_inj {σ : Digest} {s s' : NodeStatement}
    (hb : s.deferredClaim.bytecodePoint.length = s'.deferredClaim.bytecodePoint.length)
    (h : saltedStatementPreimage σ s = saltedStatementPreimage σ s') :
    keyedHash σ (claimListPreimage xmssPublicKeyBytes s.claims.xmss) =
        keyedHash σ (claimListPreimage xmssPublicKeyBytes s'.claims.xmss) ∧
      keyedHash σ (claimListPreimage Sphincs.PublicKey.toBytes s.claims.sphincs) =
        keyedHash σ (claimListPreimage Sphincs.PublicKey.toBytes s'.claims.sphincs) ∧
      s.claims.daDigest = s'.claims.daDigest ∧ s.deferredClaim = s'.deferredClaim := by
  have hc : s.deferredClaim.cells.length = s'.deferredClaim.cells.length := by
    simp [DeferredClaim.cells, hb]
  unfold saltedStatementPreimage at h
  dsimp only at h
  obtain ⟨h1234, h5⟩ := List.append_inj h (by simp [digestBytes_length])
  obtain ⟨h123, h4⟩ := List.append_inj h1234 (by simp [digestBytes_length])
  obtain ⟨h12, h3⟩ := List.append_inj h123 (by simp [digestBytes_length])
  obtain ⟨-, h2⟩ := List.append_inj h12 (by simp [digestBytes_length])
  have hp := Guest.Binding.flatMap_inj (n := 24) (by decide) Guest.Binding.length_eBytes
    (fun _ _ ↦ Guest.Binding.eBytes_inj) h5
  unfold paddedDeferredClaimCells at hp
  obtain ⟨hcells, -⟩ := List.append_inj hp hc
  exact ⟨digestBytes_injective h2, digestBytes_injective h3, digestBytes_injective h4,
    Guest.Binding.cells_inj hb hcells⟩

/-- **The salted statement digest binds at one seed**: two statements whose deferred points have
one length and whose digests under `σ` are equal are equal, or two different strings among their
collision strings under `σ` have one Keccak-256 digest. -/
theorem saltedDigest_binds {σ : Digest} {s s' : NodeStatement}
    (hb : s.deferredClaim.bytecodePoint.length = s'.deferredClaim.bytecodePoint.length)
    (h : saltedStatementDigest σ s = saltedStatementDigest σ s') :
    s = s' ∨ CollidesAmong ((CollisionRecord.statement s).strings σ ++
      (CollisionRecord.statement s').strings σ) := by
  by_cases h0 : saltedStatementPreimage σ s = saltedStatementPreimage σ s'
  swap
  · exact Or.inr ⟨_, by simp [CollisionRecord.strings], _, by simp [CollisionRecord.strings], h0, h⟩
  obtain ⟨hx, hp, hda, hdef⟩ := saltedPreimage_inj hb h0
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
  obtain ⟨⟨x, p, d⟩, c⟩ := s
  obtain ⟨⟨x', p', d'⟩, c'⟩ := s'
  dsimp only at e1 e2 hda hdef
  subst e1 e2 hda hdef
  rfl

/-! ## A node -/

/-- **A node is explained under `σ`**: its decoding is `σ`, the node's statement and a witness that
satisfies the salted node relation under `σ`. -/
def ExplainedAt (G : SaltedGuest) (σ : Digest) (n : TreeNode) : Prop :=
  ∃ dec, n.decoding = some dec ∧ dec.seed = σ ∧ dec.statement = n.statement ∧
    SaltedNodeRelation G.bytecode σ n.statement dec.witness

/-- **An event of a node's proof or decoding** under `σ`, on the list `L`. -/
def ProofEventAt (G : SaltedGuest) (σ : Digest) (L : List Bytes) (n : TreeNode) : Prop :=
  let answers := keyedAnswers G.program σ
  let input := nodeInputAt σ n.statement
  (Unlisted (seededLeanVm G.program input) answers keccakPermAnswers L n.proof ∨
      QueryPassIncomplete (seededLeanVm G.program input) answers keccakPermAnswers L n.proof) ∨
    Collision G.program answers L ∨
    (Accepted (seededLeanVm G.program input) (listedTable G.program answers L) keccakPermAnswers n.proof ∧
      (BadGroup (seededLeanVm G.program input) answers keccakPermAnswers L n.proof ∨
        QueryPassComplete (seededLeanVm G.program input) answers keccakPermAnswers L n.proof)) ∨
    (∃ dec, n.decoding = some dec ∧ n.statement.deferredClaim.HasBytecodeShape G.bytecode ∧
      dec.statement.deferredClaim.HasBytecodeShape G.bytecode ∧ dec.seed ≠ σ ∧
      saltedStatementDigest σ n.statement = saltedStatementDigest dec.seed dec.statement) ∨
    ∃ dec, n.decoding = some dec ∧ CollidesAmong ((CollisionRecord.statement n.statement).strings σ ++
      (CollisionRecord.statement dec.statement).strings σ)

/-- **A bad batching at a node** under `σ`: its decoding has at most `16` children, of the
bytecode's shape under `σ`, hints of `log₂ |bytecode|` rounds, and a bad batching challenge from the
batching's seed call under `σ`. -/
def BatchEventAt (G : SaltedGuest) (σ : Digest) (n : TreeNode) : Prop :=
  ∃ dec, n.decoding = some dec ∧
    let children := saltedChildClaims σ dec.witness.children
    dec.witness.children.length ≤ 16 ∧
      (∀ c ∈ children, Guest.Batch.ChildHasBytecodeShape G.bytecode c) ∧
      dec.witness.batchingHints.sumcheckMessages.length = Nat.log2 G.bytecode.length ∧
      BatchBadFrom (batchingSeed σ) G.bytecode children dec.witness.batchingHints

/-- **A node is explained, or an event of its proof or decoding holds**: at a node whose proof is
accepted with the answers under `σ` and whose deferred claim has the bytecode's shape. -/
theorem node_soundAt (hG : G.KnowledgeSound) {σ : Digest} {L : List Bytes} {s : NodeStatement}
    {π : Proof} (level : ℕ)
    (hacc : Accepted (seededLeanVm G.program (nodeInputAt σ s)) (keyedAnswers G.program σ) keccakPermAnswers π)
    (hs : s.deferredClaim.HasBytecodeShape G.bytecode) :
    ExplainedAt G σ ⟨level, s, π, nodeDecodingAt G σ L s π⟩ ∨
      ProofEventAt G σ L ⟨level, s, π, nodeDecodingAt G σ L s π⟩ := by
  rcases hx : nodeExecutionAt G σ L s π with _ | t
  · have hcore := erasureCore (seededLeanVm G.program (nodeInputAt σ s)) (keyedAnswers G.program σ)
      keccakPermAnswers L π hacc (by
        rintro ⟨t, ht, -⟩
        have ht' : nodeExecutionAt G σ L s π = some t := ht
        rw [hx] at ht'
        cases ht')
    by_cases hu : Unlisted (seededLeanVm G.program (nodeInputAt σ s)) (keyedAnswers G.program σ)
      keccakPermAnswers L π
    · exact Or.inr (Or.inl (Or.inl hu))
    have hl : Accepted (seededLeanVm G.program (nodeInputAt σ s))
        (listedTable G.program (keyedAnswers G.program σ) L) keccakPermAnswers π :=
      not_not.mp fun h ↦ hu ⟨hacc, h⟩
    rcases hcore with h | h | h | ⟨i, h⟩
    · exact absurd h hu
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hl, Or.inl h⟩)))
    · by_cases hw : WordComplete (seededLeanVm G.program (nodeInputAt σ s)) (keyedAnswers G.program σ)
          keccakPermAnswers L π i
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hl, Or.inr ⟨i, h, hw⟩⟩)))
      · exact Or.inr (Or.inl (Or.inr ⟨i, h, hw⟩))
  · obtain ⟨dec, hdec, hexp⟩ := nodeDecodingAt_of_execution hG hx
    have hd : saltedStatementDigest dec.seed dec.statement = saltedStatementDigest σ s := by
      rw [hexp.1, nodeInputAt, publicInputDigest_ofDigest]
    by_cases hseed : dec.seed = σ
    · have hrel := hexp.2.1
      rw [hseed] at hrel hd
      have hshape := saltedBatched_shape hrel.2.2.2
      rcases saltedDigest_binds (hs.trans hshape.symm) hd.symm with he | hc
      · refine Or.inl ⟨dec, hdec, hseed, he.symm, ?_⟩
        rw [← he] at hrel
        exact hrel
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨dec, hdec, hc⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨dec, hdec, hs,
        saltedBatched_shape hexp.2.1.2.2.2, hseed, hd.symm⟩))))

/-- **An explained node's children are sound**, under `σ` with the node's deferred claim true:
every child's proof is accepted with the answers under `σ` and its deferred claim holds, or the
batching, of `log₂ |bytecode|` rounds over children of the bytecode's shape, has a bad
challenge. -/
theorem children_soundAt {σ : Digest} {s : NodeStatement} {w : NodeWitness}
    (hN : SaltedNodeRelation G.bytecode σ s w) (hs : s.deferredClaim.HoldsWithShape G.bytecode) :
    (∀ c ∈ w.children,
        Accepted (seededLeanVm G.program (nodeInputAt σ c.statement)) (keyedAnswers G.program σ)
          keccakPermAnswers c.proof ∧ c.statement.deferredClaim.HoldsWithShape G.bytecode) ∨
      ((∀ c ∈ saltedChildClaims σ w.children, Guest.Batch.ChildHasBytecodeShape G.bytecode c) ∧
        w.batchingHints.sumcheckMessages.length = Nat.log2 G.bytecode.length ∧
        BatchBadFrom (batchingSeed σ) G.bytecode (saltedChildClaims σ w.children)
          w.batchingHints) := by
  obtain ⟨-, -, hch, hbat⟩ := hN
  by_cases hw : w.children = []
  · exact Or.inl fun c hc ↦ absurd hc (by simp [hw])
  unfold SaltedDeferredClaimBatched at hbat
  simp only [hw, ↓reduceIte] at hbat
  have hf : ∀ c ∈ saltedChildClaims σ w.children,
      c.freshClaim.bytecodePoint.length = Nat.log2 G.bytecode.length := by
    intro c hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    exact verifyDeferredWithHash_shaped (hch c' hc').2
  have hc : ∀ c ∈ saltedChildClaims σ w.children, c.carriedClaim.HasBytecodeShape G.bytecode := by
    intro c hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    exact (hch c' hc').1
  rcases batchFrom_sound hbat hs hf hc with hok | hbad
  · refine Or.inl fun c hcm ↦ ?_
    obtain ⟨hfr, hcar⟩ := hok _ (List.mem_map.mpr ⟨c, hcm, rfl⟩)
    exact ⟨accepted_of_verifyDeferred hfr (hch c hcm).2, hcar⟩
  · exact Or.inr ⟨fun c hcm ↦ ⟨hf c hcm, hc c hcm⟩, rounds_length_of_acceptsFrom hbat, hbad⟩

end
end Recursion.Salted
