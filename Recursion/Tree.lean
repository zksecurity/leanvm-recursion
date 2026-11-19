/-
  Recursion.Tree

  Knowledge soundness of the recursion, the main lemma: the pointwise tree and application lemmas,
  and the bound by the four games' advantages.
-/

module

public import RecursionStatement.Games
public import Recursion.Core
public import LeanVM.Guest.Binding
public import LeanDa.Security

/-!
# Knowledge soundness of the recursion

Truth propagates from the root down. At a node whose proof leanVM's verifier accepts and
whose deferred claim holds (`node_sound`):

1. the single-proof core (`singleProofCore`) gives the node's execution from the list, or
   one of its four events;
2. `GuestKnowledgeSoundness` decodes the execution into a seed, a statement of the node's digest
   and a witness holding it, and leanVM's parse reads the decoder's output back
   (`Cost.decodeDecoded_enc`);
3. leanVM's `Guest.Binding.decoded_binds` makes the decoded seed the deployed one and the decoded
   statement the node's, or gives a Keccak-256 collision among the candidates.

Then leanVM's `Guest.Batch.children_sound`, from `batch_sound` and `verify_of_verifyDeferred`, makes
every child's proof one leanVM's verifier accepts and its deferred claim true, or a batching
challenge of the node bad (`tree_sound`, by induction on the depth). The application follows from
a good tree by the same induction (`xmss_held`, `sphincs_held`, `da_held`).

**The main lemma**, `recursionKnowledgeSoundness`: for any decoder program with leanVM's guest
soundness, the probability that the root is accepted and the extracted tree is not good is at most
the sum of the four games' advantages. A node event is a break of one game (`le_advantages`, a union
bound), and the headline `aggregationSoundness_of` follows from the application lemma the same
way, with the membership game and the DA claims' collision as the fifth advantage and a part of
the collision advantage (`le_advantages_da`). A held DA matrix is LeanDA's encoding of a message
(`daMatrix_encodes`).
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open scoped ENNReal

@[expose] public section

/-! ## leanVM's verifier on a node -/

/-- The public input of a digest has that digest. -/
theorem publicInputDigest_ofDigest (d : Digest) :
    publicInputDigest (PublicInput.ofDigest d) = d := by
  apply Vector.ext
  intro i hi
  interval_cases i <;> rfl

/-- leanVM's verifier over Keccak-f[1600] is `Verifier.verify`, the Lean model of leanVM's verifier
with its hash fixed. -/
theorem leanVmVerifier_eq_verify (prog : LeanIsaProgram) (input : PublicInput) (π : Proof) :
    Id.run (leanVmVerifier keccakF1600 prog input π) =
      Verifier.verify (bytecodeWords prog) (publicInputDigest input) π := by
  rw [verifier_eq_withHash, keccak256With_keccakF1600]
  rfl

/-- `Verifier.verify`'s acceptance on a node's digest is acceptance on its public input. -/
theorem accepts_of_verify {s : NodeStatement} {π : Proof}
    (h : Verifier.verify guestBytecode (statementDigest guestSeed s) π = true) :
    Id.run (leanVmVerifier keccakF1600 Guest.guestProgram (nodeInput s) π) = true := by
  rw [leanVmVerifier_eq_verify, nodeInput, publicInputDigest_ofDigest]
  exact h

/-! ## A node -/

/-- **A named event at a node**: a break of one of the four games there. -/
def NodeEvent (L : List Bytes) (n : TreeNode) : Prop :=
  Unaware L n ∨ ListCollision L ∨ EscapeAt L n ∨ BatchBadAt n ∨ DigestCollisionAt n

variable {D : Cost.MachineProgram}

/-- **The events of a node's own proof and decoding**: everything but its batching. -/
def ProofEvent (L : List Bytes) (n : TreeNode) : Prop :=
  Unaware L n ∨ ListCollision L ∨ EscapeAt L n ∨ DigestCollisionAt n

theorem nodeEvent_of_proofEvent {L : List Bytes} {n : TreeNode} (h : ProofEvent L n) :
    NodeEvent L n := by
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- **A node is explained, or an event of its proof or decoding holds**: at a node whose proof
leanVM's verifier accepts and whose deferred claim holds. -/
theorem node_sound (hG : GuestKnowledgeSoundness D) {L : List Bytes} {s : NodeStatement}
    {π : Proof} (level : ℕ)
    (hacc : Verifier.verify guestBytecode (statementDigest guestSeed s) π = true)
    (hs : s.deferredClaim.HoldsWithShape guestBytecode) :
    Explained ⟨level, s, π, nodeDecoding D L s π⟩ ∨
      ProofEvent L ⟨level, s, π, nodeDecoding D L s π⟩ := by
  rcases hx : nodeExecution L s π with _ | t
  · have hcore := singleProofCore Guest.guestProgram (nodeInput s) π L (accepts_of_verify hacc)
      (by
        rintro ⟨t, ht, -⟩
        have ht' : nodeExecution L s π = some t := ht
        rw [hx] at ht'
        cases ht')
    rcases hcore with h | h | h | h
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · have hv : ValidExecution Guest.guestProgram (nodeInput s) t :=
      Extraction.ExtractProofs.extract_valid hx
    obtain ⟨dec, hout, hexp⟩ := hG _ t hv
    have hdec : nodeDecoding D L s π = some dec := by
      simp only [nodeDecoding, hx, Option.bind_some, hout, Cost.decodeDecoded_enc]
    rcases Guest.Binding.decoded_binds (input := nodeInput s) (iv := guestSeed) hs.1
        hexp.2.1.hasBytecodeShape (publicInputDigest_ofDigest _) hexp.1 with ⟨h1, h2⟩ | hc
    · refine Or.inl ⟨dec, hdec, h1, h2, ?_⟩
      have hrel := hexp.2.1
      rw [h1, h2] at hrel
      exact hrel
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨dec, hdec, hc⟩)))

/-- **A node's decoding explains its input**: the decoder program's output on a valid execution
is the one `GuestKnowledgeSoundness` names. -/
theorem explains_of_nodeDecoding (hG : GuestKnowledgeSoundness D) {L : List Bytes}
    {s : NodeStatement} {π : Proof} {dec : SeedStatementAndWitness}
    (h : nodeDecoding D L s π = some dec) :
    ExplainsPublicInput Guest.guestProgram (nodeInput s) dec := by
  rcases hx : nodeExecution L s π with _ | t
  · simp only [nodeDecoding, hx, Option.bind_none, reduceCtorEq] at h
  · obtain ⟨dec', hout, hexp⟩ := hG _ t (Extraction.ExtractProofs.extract_valid hx)
    have h' : nodeDecoding D L s π = some dec' := by
      simp only [nodeDecoding, hx, Option.bind_some, hout, Cost.decodeDecoded_enc]
    rw [h'] at h
    cases h
    exact hexp

/-! ## The tree -/

/-- A node of the tree carries its own decoding. -/
theorem decoding_of_mem_treeNodes {L : List Bytes} {n : TreeNode} :
    ∀ {level depth : ℕ} {s : NodeStatement} {π : Proof}, n ∈ treeNodes D L level depth s π →
      n.decoding = nodeDecoding D L n.statement n.proof
  | level, 0, s, π, hn => by
    simp only [treeNodes, List.mem_singleton] at hn
    subst hn
    rfl
  | level, depth + 1, s, π, hn => by
    simp only [treeNodes, List.mem_cons] at hn
    rcases hn with rfl | hn
    · rfl
    · cases hd : nodeDecoding D L s π with
      | none => simp only [hd, List.not_mem_nil] at hn
      | some dec =>
        simp only [hd, List.mem_flatMap] at hn
        obtain ⟨c, -, hn⟩ := hn
        exact decoding_of_mem_treeNodes hn


/-- The nodes under a child of a decoded node are nodes of the tree. -/
theorem mem_treeNodes_child {L : List Bytes} {level depth : ℕ} {s : NodeStatement} {π : Proof}
    {dec : SeedStatementAndWitness} (hdec : nodeDecoding D L s π = some dec) {c : Child}
    (hc : c ∈ dec.witness.children) {n : TreeNode}
    (hn : n ∈ treeNodes D L (level + 1) depth c.statement c.proof) :
    n ∈ treeNodes D L level (depth + 1) s π := by
  simp only [treeNodes, hdec, List.mem_cons, List.mem_flatMap]
  exact Or.inr ⟨c, hc, hn⟩

/-- The root is a node of the tree. -/
theorem root_mem_treeNodes (L : List Bytes) (level depth : ℕ) (s : NodeStatement) (π : Proof) :
    (⟨level, s, π, nodeDecoding D L s π⟩ : TreeNode) ∈ treeNodes D L level depth s π := by
  cases depth <;> simp [treeNodes]

/-- **The tree from an accepted node**: good, or an event at one of its nodes. -/
theorem tree_sound (hG : GuestKnowledgeSoundness D) (L : List Bytes) :
    ∀ (depth level : ℕ) (s : NodeStatement) (π : Proof),
      Verifier.verify guestBytecode (statementDigest guestSeed s) π = true →
      s.deferredClaim.HoldsWithShape guestBytecode →
      TreeGood (treeNodes D L level depth s π) ∨
        ∃ n ∈ treeNodes D L level depth s π, NodeEvent L n
  | 0, level, s, π, hacc, hs => by
    rcases node_sound hG (L := L) level hacc hs with h | h
    · refine Or.inl fun n hn ↦ ?_
      simp only [treeNodes, List.mem_singleton] at hn
      subst hn
      exact h
    · exact Or.inr ⟨_, root_mem_treeNodes L level 0 s π, nodeEvent_of_proofEvent h⟩
  | depth + 1, level, s, π, hacc, hs => by
    rcases node_sound hG (L := L) level hacc hs with ⟨dec, hdec, hseed, hst, hrel⟩ | h
    · have hdec : nodeDecoding D L s π = some dec := hdec
      rcases Guest.Batch.children_sound (bytecode := guestBytecode) hrel hs with hch | hbad
      · by_cases hev : ∃ c ∈ dec.witness.children,
            ∃ n ∈ treeNodes D L (level + 1) depth c.statement c.proof, NodeEvent L n
        · obtain ⟨c, hc, n, hn, he⟩ := hev
          exact Or.inr ⟨n, mem_treeNodes_child hdec hc hn, he⟩
        · refine Or.inl fun n hn ↦ ?_
          simp only [treeNodes, hdec, List.mem_cons, List.mem_flatMap] at hn
          rcases hn with rfl | ⟨c, hc, hn⟩
          · exact ⟨dec, rfl, hseed, hst, hrel⟩
          · rcases tree_sound hG L depth (level + 1) c.statement c.proof (hch c hc).1
                (hch c hc).2 with hg | ⟨m, hm, he⟩
            · exact hg n hn
            · exact absurd ⟨c, hc, m, hm, he⟩ hev
      · exact Or.inr ⟨_, root_mem_treeNodes L level (depth + 1) s π,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨dec, hdec, hbad⟩)))⟩
    · exact Or.inr ⟨_, root_mem_treeNodes L level (depth + 1) s π, nodeEvent_of_proofEvent h⟩

/-- The outer verifier's acceptance is leanVM's verifier's on the root's digest. -/
theorem verify_of_rootAccepted {s : NodeStatement} {π : Proof} {daRoot : Option Digest}
    (h : RootAccepted s π daRoot) :
    Verifier.verify guestBytecode (statementDigest guestSeed s) π = true := by
  have h1 := h.1
  rw [leanVmVerifier_eq_verify, nodeInput, publicInputDigest_ofDigest] at h1
  exact h1

/-- **Soundness across recursion levels.** -/
theorem treeSoundness (D : Cost.MachineProgram) (hG : GuestKnowledgeSoundness D) (L : List Bytes)
    (d : ℕ) (s : NodeStatement) (π : Proof) {daRoot : Option Digest} (h : RootAccepted s π daRoot) :
    TreeGood (extractTree D L d s π) ∨ ∃ n ∈ extractTree D L d s π, NodeEvent L n :=
  tree_sound hG L d 0 s π (verify_of_rootAccepted h) h.2.1

/-! ## The application -/

/-- A good tree's subtree under a child is good. -/
theorem treeGood_child {L : List Bytes} {level depth : ℕ} {s : NodeStatement} {π : Proof}
    {dec : SeedStatementAndWitness} (hdec : nodeDecoding D L s π = some dec) {c : Child}
    (hc : c ∈ dec.witness.children) (hg : TreeGood (treeNodes D L level (depth + 1) s π)) :
    TreeGood (treeNodes D L (level + 1) depth c.statement c.proof) :=
  fun _ hn ↦ hg _ (mem_treeNodes_child hdec hc hn)

/-- **A good tree holds the root's leanXMSS claims**: by a raw signature or at the frontier. -/
theorem xmss_held (L : List Bytes) :
    ∀ (depth level : ℕ) (s : NodeStatement) (π : Proof),
      TreeGood (treeNodes D L level depth s π) → ∀ claim ∈ s.claims.xmss,
        XmssBacked (treeNodes D L level depth s π) claim ∨
          ∃ n ∈ treeNodes D L level depth s π, n.level = level + depth ∧
            claim ∈ n.statement.claims.xmss
  | 0, level, s, π, _, _, hc => Or.inr ⟨_, root_mem_treeNodes L level 0 s π, rfl, hc⟩
  | depth + 1, level, s, π, hg, claim, hc => by
    obtain ⟨dec, hdec, -, -, hrel⟩ := hg _ (root_mem_treeNodes L level (depth + 1) s π)
    obtain ⟨hx, -, hxc, -⟩ := hrel.1
    rcases hxc claim hc with hraw | ⟨c, hcm, hcl⟩
    · obtain ⟨raw, hmem, rfl⟩ := List.mem_map.mp hraw
      exact Or.inl ⟨_, root_mem_treeNodes L level (depth + 1) s π, dec, hdec, raw.2, hmem,
        hx raw hmem⟩
    · rcases xmss_held L depth (level + 1) c.statement c.proof (treeGood_child hdec hcm hg) claim
          hcl with ⟨n, hn, h⟩ | ⟨n, hn, hl, h⟩
      · exact Or.inl ⟨n, mem_treeNodes_child hdec hcm hn, h⟩
      · exact Or.inr ⟨n, mem_treeNodes_child hdec hcm hn, by rw [hl]; omega, h⟩

/-- **A good tree holds the root's leanSPHINCS claims**: by a raw signature or at the frontier. -/
theorem sphincs_held (L : List Bytes) :
    ∀ (depth level : ℕ) (s : NodeStatement) (π : Proof),
      TreeGood (treeNodes D L level depth s π) → ∀ claim ∈ s.claims.sphincs,
        SphincsBacked (treeNodes D L level depth s π) claim ∨
          ∃ n ∈ treeNodes D L level depth s π, n.level = level + depth ∧
            claim ∈ n.statement.claims.sphincs
  | 0, level, s, π, _, _, hc => Or.inr ⟨_, root_mem_treeNodes L level 0 s π, rfl, hc⟩
  | depth + 1, level, s, π, hg, claim, hc => by
    obtain ⟨dec, hdec, -, -, hrel⟩ := hg _ (root_mem_treeNodes L level (depth + 1) s π)
    obtain ⟨-, hx, -, hxc⟩ := hrel.1
    rcases hxc claim hc with hraw | ⟨c, hcm, hcl⟩
    · obtain ⟨raw, hmem, rfl⟩ := List.mem_map.mp hraw
      exact Or.inl ⟨_, root_mem_treeNodes L level (depth + 1) s π, dec, hdec, raw.2, hmem,
        hx raw hmem⟩
    · rcases sphincs_held L depth (level + 1) c.statement c.proof (treeGood_child hdec hcm hg)
          claim hcl with ⟨n, hn, h⟩ | ⟨n, hn, hl, h⟩
      · exact Or.inl ⟨n, mem_treeNodes_child hdec hcm hn, h⟩
      · exact Or.inr ⟨n, mem_treeNodes_child hdec hcm hn, by rw [hl]; omega, h⟩

/-- **A good tree holds the root's DA digest**: zero, a node's matrix's DA claim, or a frontier
node's digest. -/
theorem da_held (L : List Bytes) :
    ∀ (depth level : ℕ) (s : NodeStatement) (π : Proof),
      TreeGood (treeNodes D L level depth s π) →
        s.claims.daDigest = zeroDigest ∨
          (∃ n ∈ treeNodes D L level depth s π, ∃ dec, n.decoding = some dec ∧ ∃ c matrix,
            dec.witness.daMatrix = some (c, matrix) ∧ s.claims.daDigest = daClaimDigest c ∧
            Da.MatrixWitness.Opens c.daRoot c.membershipChallenge matrix) ∨
          ∃ n ∈ treeNodes D L level depth s π, n.level = level + depth ∧
            n.statement.claims.daDigest = s.claims.daDigest
  | 0, level, s, π, _ => Or.inr (Or.inr ⟨_, root_mem_treeNodes L level 0 s π, rfl, rfl⟩)
  | depth + 1, level, s, π, hg => by
    obtain ⟨dec, hdec, -, -, hrel⟩ := hg _ (root_mem_treeNodes L level (depth + 1) s π)
    have hda := hrel.2.1
    unfold DaDigestHeld at hda
    rcases hm : dec.witness.daMatrix with _ | ⟨c, matrix⟩
    · rw [hm] at hda
      rcases hda with hz | ⟨child, hcm, hcd⟩
      · exact Or.inl hz
      · rcases da_held L depth (level + 1) child.statement child.proof
            (treeGood_child hdec hcm hg) with hz | ⟨n, hn, d', hd', c', m', hm', he, ho⟩ |
            ⟨n, hn, hl, he⟩
        · exact Or.inl (hcd ▸ hz)
        · exact Or.inr (Or.inl ⟨n, mem_treeNodes_child hdec hcm hn, d', hd', c', m', hm',
            hcd ▸ he, ho⟩)
        · exact Or.inr (Or.inr ⟨n, mem_treeNodes_child hdec hcm hn, by rw [hl]; omega,
            he.trans hcd⟩)
    · rw [hm] at hda
      exact Or.inr (Or.inl ⟨_, root_mem_treeNodes L level (depth + 1) s π, dec, hdec, c, matrix,
        hm, hda.1, hda.2⟩)

/-- **The signature conclusions of a good tree.** -/
theorem signaturesHeld_of_good {L : List Bytes} {d : ℕ} {s : NodeStatement} {π : Proof}
    (hg : TreeGood (extractTree D L d s π)) : SignaturesHeld d s (extractTree D L d s π) := by
  have hx := xmss_held (D := D) L d 0 s π hg
  have hp := sphincs_held (D := D) L d 0 s π hg
  simp only [Nat.zero_add] at hx hp
  refine ⟨hx, hp, fun hf ↦ ⟨fun claim hc ↦ ?_, fun claim hc ↦ ?_⟩⟩
  · rcases hx claim hc with h | ⟨n, hn, hl, hcl⟩
    · exact h
    · obtain ⟨dec, hdec, hraw, -⟩ := hf n hn hl
      obtain ⟨dec', hdec', -, -, hrel⟩ := hg n hn
      rw [hdec] at hdec'
      cases hdec'
      obtain ⟨raw, hmem, rfl⟩ := List.mem_map.mp (hraw claim hcl)
      exact ⟨n, hn, dec, hdec, raw.2, hmem, hrel.1.1 raw hmem⟩
  · rcases hp claim hc with h | ⟨n, hn, hl, hcl⟩
    · exact h
    · obtain ⟨dec, hdec, -, hraw⟩ := hf n hn hl
      obtain ⟨dec', hdec', -, -, hrel⟩ := hg n hn
      rw [hdec] at hdec'
      cases hdec'
      obtain ⟨raw, hmem, rfl⟩ := List.mem_map.mp (hraw claim hcl)
      exact ⟨n, hn, dec, hdec, raw.2, hmem, hrel.1.2.1 raw hmem⟩

/-- Two DA claims whose digests hash the same bytes are the same claim. -/
theorem daClaimPreimage_injective {c c' : DaClaim} (h : daClaimPreimage c = daClaimPreimage c') :
    c = c' := by
  unfold daClaimPreimage at h
  obtain ⟨h12, -⟩ := List.append_inj h (by simp [digestBytes_length, Guest.Binding.length_eBytes])
  obtain ⟨h1, h2⟩ := List.append_inj h12 (by simp [digestBytes_length])
  cases c; cases c'
  simp only [DaClaim.mk.injEq]
  exact ⟨digestBytes_injective h1, Guest.Binding.eBytes_inj h2⟩

/-- **The DA conclusion of a good tree** whose root's digest is the one the outer verifier derives
from the DA root: the DA root is held, or a node's DA claim collides with the derived one, or a
node's membership challenge is bad. -/
theorem daHeld_of_good {L : List Bytes} {d : ℕ} {s : NodeStatement} {π : Proof}
    {daRoot : Option Digest} (hg : TreeGood (extractTree D L d s π))
    (hda : s.claims.daDigest = daDigestOf daRoot) :
    DaHeld d daRoot s (extractTree D L d s π) ∨
      DaClaimCollisionIn daRoot (extractTree D L d s π) ∨
      ∃ n ∈ extractTree D L d s π, MembershipBadAt n := by
  rcases daRoot with _ | R
  · exact Or.inl fun R h ↦ absurd h (by simp)
  rcases da_held (D := D) L d 0 s π hg with hz | ⟨n, hn, dec, hdec, c, m, hm, he, ho⟩ |
      ⟨n, hn, hl, he⟩
  · exact Or.inl fun R' hR ↦ by
      cases hR
      exact Or.inr (Or.inr (hda ▸ hz))
  · by_cases hpre : daClaimPreimage c = daClaimPreimage (daClaimOf R)
    · obtain rfl := daClaimPreimage_injective hpre
      by_cases hcw : RowsAreCodewords m
      · exact Or.inl fun R' hR ↦ by
          cases hR
          exact Or.inl ⟨n, hn, dec, hdec, m, hm, ho, hcw⟩
      · exact Or.inr (Or.inr ⟨n, hn, dec, hdec, _, m, hm, rfl, ho, hcw⟩)
    · refine Or.inr (Or.inl ⟨R, rfl, n, hn, dec, hdec, c, m, hm, hpre, ?_⟩)
      exact he.symm.trans hda
  · exact Or.inl fun R' hR ↦ by
      cases hR
      exact Or.inr (Or.inl ⟨n, hn, by rw [hl, Nat.zero_add], he⟩)

/-- **A matrix of codewords is LeanDA's encoding of a message**: the cells of a matrix whose rows
are codewords form a codeword of LeanDA's erasure code, the encoding of one payload per row. -/
theorem daMatrix_encodes {m : Da.MatrixWitness} (hc : RowsAreCodewords m) :
    LeanDa.cellsOfRows m.rows ∈ (LeanDa.leanDaErasureCode m.rows.length).code := by
  rw [LeanDa.mem_code_iff]
  intro i
  have hrow : LeanDa.matrixRow (LeanDa.cellsOfRows m.rows) i =
      fun b : Fin (2 ^ 15) ↦ (m.rows[i]).getD b 0 := by
    funext b
    have hb := b.isLt
    have h1 : (128 * (i : ℕ) + (b : ℕ) / 256) / 128 = i := by omega
    have h2 : (128 * (i : ℕ) + (b : ℕ) / 256) % 128 = (b : ℕ) / 256 := by omega
    have h3 : 256 * ((b : ℕ) / 256) + (b : ℕ) % 256 = b := by omega
    simp only [LeanDa.matrixRow, LeanDa.cellsOfRows, LeanDa.cellPosition, h1, h2, h3,
      List.getD_eq_getElem _ _ i.isLt]
    rfl
  rw [hrow]
  exact hc _ (List.getElem_mem _)

/-- **The application statement**: an accepted root's tree holds its signature and DA claims, or
an event holds at one of its nodes, or a node's DA claim collides with the one the outer verifier
derives, or a node's membership challenge is bad. -/
theorem applicationSoundness (D : Cost.MachineProgram) (hG : GuestKnowledgeSoundness D)
    (L : List Bytes) (d : ℕ) (s : NodeStatement) (π : Proof) {daRoot : Option Digest}
    (h : RootAccepted s π daRoot) :
    (SignaturesHeld d s (extractTree D L d s π) ∧ DaHeld d daRoot s (extractTree D L d s π)) ∨
      (∃ n ∈ extractTree D L d s π, NodeEvent L n) ∨
      DaClaimCollisionIn daRoot (extractTree D L d s π) ∨
      ∃ n ∈ extractTree D L d s π, MembershipBadAt n := by
  rcases treeSoundness D hG L d s π h with hg | he
  · rcases daHeld_of_good hg h.2.2 with hd | hc | hm
    · exact Or.inl ⟨signaturesHeld_of_good hg, hd⟩
    · exact Or.inr (Or.inr (Or.inl hc))
    · exact Or.inr (Or.inr (Or.inr hm))
  · exact Or.inr (Or.inl he)

/-! ## Knowledge soundness -/

/-- **An event of the tree bounds by the five games**: the probability of coins at which some
node of the extracted tree has an event, or the tree has a DA claim collision or a bad membership
challenge, is at most the sum of the five advantages. -/
theorem le_advantages_da {Ω : Type} (μ : PMF Ω) (A : Ω → TreeOutput) (D : Cost.MachineProgram)
    (d : ℕ) (P : Ω → Prop)
    (h : ∀ ω, P ω → (∃ n ∈ (A ω).tree D d, NodeEvent (A ω).list n) ∨
      DaClaimCollision D d (A ω) ∨ BreaksMembershipCI D d (A ω)) :
    μ.toOuterMeasure {ω | P ω} ≤
      Adv.aware μ A D d + Adv.witnessCI μ A D d + Adv.batchCI μ A D d + Adv.membershipCI μ A D d +
        Adv.collision μ A D d := by
  set m := μ.toOuterMeasure
  let S1 := {ω | BreaksAwareness D d (A ω)}
  let S2 := {ω | BreaksWitnessCI D d (A ω)}
  let S3 := {ω | BreaksBatchCI D d (A ω)}
  let S4 := {ω | BreaksMembershipCI D d (A ω)}
  let S5 := {ω | FindsCollision D d (A ω)}
  have hsub : {ω | P ω} ⊆ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 := by
    intro ω hω
    rcases h ω hω with ⟨n, hn, he⟩ | hc | hm
    · rcases he with h | h | h | h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨n, hn, h⟩)))
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨n, hn, h⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨n, hn, h⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨n, hn, h⟩))
    · exact Or.inr (Or.inr (Or.inr hc))
    · exact Or.inl (Or.inr hm)
  calc m {ω | P ω} ≤ m (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5) := MeasureTheory.measure_mono hsub
    _ ≤ m S1 + m S2 + m S3 + m S4 + m S5 := by
      refine (MeasureTheory.measure_union_le _ _).trans ?_
      gcongr
      refine (MeasureTheory.measure_union_le _ _).trans ?_
      gcongr
      refine (MeasureTheory.measure_union_le _ _).trans ?_
      gcongr
      exact MeasureTheory.measure_union_le _ _

/-- **A node event bounds by the games**: the probability of coins at which some node of the
extracted tree has an event is at most the sum of the four advantages. -/
theorem le_advantages {Ω : Type} (μ : PMF Ω) (A : Ω → TreeOutput) (D : Cost.MachineProgram) (d : ℕ)
    (P : Ω → Prop) (h : ∀ ω, P ω → ∃ n ∈ (A ω).tree D d, NodeEvent (A ω).list n) :
    μ.toOuterMeasure {ω | P ω} ≤
      Adv.aware μ A D d + Adv.witnessCI μ A D d + Adv.batchCI μ A D d + Adv.collision μ A D d := by
  set m := μ.toOuterMeasure
  let S1 := {ω | BreaksAwareness D d (A ω)}
  let S2 := {ω | BreaksWitnessCI D d (A ω)}
  let S3 := {ω | BreaksBatchCI D d (A ω)}
  let S4 := {ω | FindsCollision D d (A ω)}
  have hsub : {ω | P ω} ⊆ S1 ∪ S2 ∪ S3 ∪ S4 := by
    intro ω hω
    obtain ⟨n, hn, he⟩ := h ω hω
    rcases he with h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨n, hn, h⟩))
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inl (Or.inr ⟨n, hn, h⟩))
    · exact Or.inl (Or.inr ⟨n, hn, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨n, hn, h⟩))
  calc m {ω | P ω} ≤ m (S1 ∪ S2 ∪ S3 ∪ S4) := MeasureTheory.measure_mono hsub
    _ ≤ m (S1 ∪ S2 ∪ S3) + m S4 := MeasureTheory.measure_union_le _ _
    _ ≤ m (S1 ∪ S2) + m S3 + m S4 := by
      gcongr
      exact MeasureTheory.measure_union_le _ _
    _ ≤ m S1 + m S2 + m S3 + m S4 := by
      gcongr
      exact MeasureTheory.measure_union_le _ _

/-- **Knowledge soundness of the recursion**, the main lemma: for a decoder program with leanVM's
guest soundness, an accepted root whose extracted tree is not good is one of the four breaks. -/
theorem recursionKnowledgeSoundness (D : Cost.MachineProgram) (hG : GuestKnowledgeSoundness D)
    {Ω : Type} (μ : PMF Ω) (A : Ω → TreeOutput) (d : ℕ) :
    μ.toOuterMeasure {ω | RootAccepted (A ω).statement (A ω).proof (A ω).daRoot ∧
        ¬ TreeGood ((A ω).tree D d)} ≤
      Adv.aware μ A D d + Adv.witnessCI μ A D d + Adv.batchCI μ A D d + Adv.collision μ A D d :=
  le_advantages μ A D d _ fun ω ⟨hacc, hng⟩ ↦
    (treeSoundness D hG (A ω).list d (A ω).statement (A ω).proof hacc).resolve_left hng

end
end Recursion
