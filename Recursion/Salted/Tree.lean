/-
  Recursion.Salted.Tree

  The salted tree: good or an event at a node; what a good tree holds; and the records of the
  extracted tree win a local game on every bad event.
-/

module

public import Recursion.Salted.Node

/-!
# The salted tree

* `tree_soundAt`: from a node accepted with the answers under `σ` whose deferred claim holds, every
  node of the tree extracted under `σ` is explained, or some node has an event of its proof or
  decoding, or a bad batching (`node_soundAt`, `children_soundAt`, by induction on the depth).
* `xmss_heldAt`, `sphincs_heldAt`, `da_heldAt`, `signaturesHeld_of_goodAt`, `daHeld_of_goodAt`:
  what a tree of explained nodes holds; the DA root is held, or the derived claim has the zero
  digest, or a node's DA claim collides with the derived one under the keyed hash, or a node's
  matrix opens the derived claim with a row that is not a codeword.
* **`saltedTreeRecordsWin`**: the statement `SaltedTreeRecordsWin`. On a bad event every case
  above but awareness is a win of a local game by the records of the tree (`treeRecords`): a
  collision among the listed inputs, two statements' strings, a DA claim and the derived one, or the
  zero digest, wins the collision game; a decoded seed other than `σ` the seed-link game; a bad
  group without an opening or an unsupported member passing the query group of a level whose word
  is complete, with acceptance through the list and without a collision among the listed inputs,
  the proof game; a bad batching the batching game; a matrix with a row that is not a codeword the
  membership game.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node

@[expose] public section

/-! ## The nodes -/

section Nodes

variable {decode : NodeStatement → Proof → Option SeedStatementAndWitness}

/-- A node carries its own decoding. -/
theorem decoding_of_mem_extractNodes {n : TreeNode} :
    ∀ {level depth : ℕ} {s : NodeStatement} {π : Proof}, n ∈ extractNodes decode level depth s π →
      n.decoding = decode n.statement n.proof
  | level, 0, s, π, hn => by
    simp only [extractNodes, List.mem_singleton] at hn
    subst hn
    rfl
  | level, depth + 1, s, π, hn => by
    simp only [extractNodes, List.mem_cons] at hn
    rcases hn with rfl | hn
    · rfl
    · cases hd : decode s π with
      | none => simp only [hd, List.not_mem_nil] at hn
      | some dec =>
        simp only [hd, List.mem_flatMap] at hn
        obtain ⟨c, -, hn⟩ := hn
        exact decoding_of_mem_extractNodes hn

/-- The nodes under a child of a decoded node are nodes of the tree. -/
theorem mem_extractNodes_child {level depth : ℕ} {s : NodeStatement} {π : Proof}
    {dec : SeedStatementAndWitness} (hdec : decode s π = some dec) {c : Child}
    (hc : c ∈ dec.witness.children) {n : TreeNode}
    (hn : n ∈ extractNodes decode (level + 1) depth c.statement c.proof) :
    n ∈ extractNodes decode level (depth + 1) s π := by
  simp only [extractNodes, hdec, List.mem_cons, List.mem_flatMap]
  exact Or.inr ⟨c, hc, hn⟩

/-- The root is a node of the tree. -/
theorem root_mem_extractNodes (level depth : ℕ) (s : NodeStatement) (π : Proof) :
    (⟨level, s, π, decode s π⟩ : TreeNode) ∈ extractNodes decode level depth s π := by
  cases depth <;> simp [extractNodes]

end Nodes

variable {G : SaltedGuest}

/-! ## The tree -/

/-- **The tree from an accepted node under `σ`**: every node explained, or an event at a node. -/
theorem tree_soundAt (hG : G.KnowledgeSound) (σ : Digest) (L : List Bytes) :
    ∀ (depth level : ℕ) (s : NodeStatement) (π : Proof),
      Accepted (seededLeanVm G.program (nodeInputAt σ s)) (keyedAnswers G.program σ) keccakPermAnswers π →
      s.deferredClaim.HoldsWithShape G.bytecode →
      (∀ n ∈ extractNodes (nodeDecodingAt G σ L) level depth s π, ExplainedAt G σ n) ∨
        ∃ n ∈ extractNodes (nodeDecodingAt G σ L) level depth s π,
          ProofEventAt G σ L n ∨ BatchEventAt G σ n
  | 0, level, s, π, hacc, hs => by
    rcases node_soundAt (L := L) hG level hacc hs.1 with h | h
    · refine Or.inl fun n hn ↦ ?_
      simp only [extractNodes, List.mem_singleton] at hn
      subst hn
      exact h
    · exact Or.inr ⟨_, root_mem_extractNodes level 0 s π, Or.inl h⟩
  | depth + 1, level, s, π, hacc, hs => by
    rcases node_soundAt (L := L) hG level hacc hs.1 with ⟨dec, hdec, hseed, hst, hrel⟩ | h
    · have hdec : nodeDecodingAt G σ L s π = some dec := hdec
      rcases children_soundAt hrel hs with hch | ⟨hshape, hrounds, hbad⟩
      · by_cases hev : ∃ c ∈ dec.witness.children,
            ∃ n ∈ extractNodes (nodeDecodingAt G σ L) (level + 1) depth c.statement c.proof,
              ProofEventAt G σ L n ∨ BatchEventAt G σ n
        · obtain ⟨c, hc, n, hn, he⟩ := hev
          exact Or.inr ⟨n, mem_extractNodes_child hdec hc hn, he⟩
        · refine Or.inl fun n hn ↦ ?_
          simp only [extractNodes, hdec, List.mem_cons, List.mem_flatMap] at hn
          rcases hn with rfl | ⟨c, hc, hn⟩
          · exact ⟨dec, rfl, hseed, hst, hrel⟩
          · rcases tree_soundAt hG σ L depth (level + 1) c.statement c.proof (hch c hc).1
                (hch c hc).2 with hg | ⟨m, hm, he⟩
            · exact hg n hn
            · exact absurd ⟨c, hc, m, hm, he⟩ hev
      · have h16 := (nodeDecodingAt_explains hG hdec).2.2
        exact Or.inr ⟨_, root_mem_extractNodes level (depth + 1) s π,
          Or.inr ⟨dec, hdec, h16, hshape, hrounds, hbad⟩⟩
    · exact Or.inr ⟨_, root_mem_extractNodes level (depth + 1) s π, Or.inl h⟩

/-! ## What a good tree holds -/

section Held

variable {σ : Digest} {L : List Bytes}

/-- A good tree's subtree under a child is good. -/
theorem good_child {level depth : ℕ} {s : NodeStatement} {π : Proof} {dec : SeedStatementAndWitness}
    (hdec : nodeDecodingAt G σ L s π = some dec) {c : Child} (hc : c ∈ dec.witness.children)
    (hg : ∀ n ∈ extractNodes (nodeDecodingAt G σ L) level (depth + 1) s π, ExplainedAt G σ n) :
    ∀ n ∈ extractNodes (nodeDecodingAt G σ L) (level + 1) depth c.statement c.proof,
      ExplainedAt G σ n :=
  fun _ hn ↦ hg _ (mem_extractNodes_child hdec hc hn)

/-- **A good tree holds the root's leanXMSS claims**: by a raw signature or at the frontier. -/
theorem xmss_heldAt :
    ∀ (depth level : ℕ) (s : NodeStatement) (π : Proof),
      (∀ n ∈ extractNodes (nodeDecodingAt G σ L) level depth s π, ExplainedAt G σ n) →
      ∀ claim ∈ s.claims.xmss,
        XmssBacked (extractNodes (nodeDecodingAt G σ L) level depth s π) claim ∨
          ∃ n ∈ extractNodes (nodeDecodingAt G σ L) level depth s π, n.level = level + depth ∧
            claim ∈ n.statement.claims.xmss
  | 0, level, s, π, _, _, hc => Or.inr ⟨_, root_mem_extractNodes level 0 s π, rfl, hc⟩
  | depth + 1, level, s, π, hg, claim, hc => by
    obtain ⟨dec, hdec, -, -, hrel⟩ := hg _ (root_mem_extractNodes level (depth + 1) s π)
    obtain ⟨hx, -, hxc, -⟩ := hrel.1
    rcases hxc claim hc with hraw | ⟨c, hcm, hcl⟩
    · obtain ⟨raw, hmem, rfl⟩ := List.mem_map.mp hraw
      exact Or.inl ⟨_, root_mem_extractNodes level (depth + 1) s π, dec, hdec, raw.2, hmem,
        hx raw hmem⟩
    · rcases xmss_heldAt depth (level + 1) c.statement c.proof (good_child hdec hcm hg) claim
          hcl with ⟨n, hn, h⟩ | ⟨n, hn, hl, h⟩
      · exact Or.inl ⟨n, mem_extractNodes_child hdec hcm hn, h⟩
      · exact Or.inr ⟨n, mem_extractNodes_child hdec hcm hn, by rw [hl]; omega, h⟩

/-- **A good tree holds the root's leanSPHINCS claims**: by a raw signature or at the frontier. -/
theorem sphincs_heldAt :
    ∀ (depth level : ℕ) (s : NodeStatement) (π : Proof),
      (∀ n ∈ extractNodes (nodeDecodingAt G σ L) level depth s π, ExplainedAt G σ n) →
      ∀ claim ∈ s.claims.sphincs,
        SphincsBacked (extractNodes (nodeDecodingAt G σ L) level depth s π) claim ∨
          ∃ n ∈ extractNodes (nodeDecodingAt G σ L) level depth s π, n.level = level + depth ∧
            claim ∈ n.statement.claims.sphincs
  | 0, level, s, π, _, _, hc => Or.inr ⟨_, root_mem_extractNodes level 0 s π, rfl, hc⟩
  | depth + 1, level, s, π, hg, claim, hc => by
    obtain ⟨dec, hdec, -, -, hrel⟩ := hg _ (root_mem_extractNodes level (depth + 1) s π)
    obtain ⟨-, hx, -, hxc⟩ := hrel.1
    rcases hxc claim hc with hraw | ⟨c, hcm, hcl⟩
    · obtain ⟨raw, hmem, rfl⟩ := List.mem_map.mp hraw
      exact Or.inl ⟨_, root_mem_extractNodes level (depth + 1) s π, dec, hdec, raw.2, hmem,
        hx raw hmem⟩
    · rcases sphincs_heldAt depth (level + 1) c.statement c.proof (good_child hdec hcm hg) claim
          hcl with ⟨n, hn, h⟩ | ⟨n, hn, hl, h⟩
      · exact Or.inl ⟨n, mem_extractNodes_child hdec hcm hn, h⟩
      · exact Or.inr ⟨n, mem_extractNodes_child hdec hcm hn, by rw [hl]; omega, h⟩

/-- **A good tree holds the root's DA digest**: zero, a node's matrix's DA claim under `σ`, or a
frontier node's digest. -/
theorem da_heldAt :
    ∀ (depth level : ℕ) (s : NodeStatement) (π : Proof),
      (∀ n ∈ extractNodes (nodeDecodingAt G σ L) level depth s π, ExplainedAt G σ n) →
        s.claims.daDigest = zeroDigest ∨
          (∃ n ∈ extractNodes (nodeDecodingAt G σ L) level depth s π, ∃ dec,
            n.decoding = some dec ∧ ∃ c matrix, dec.witness.daMatrix = some (c, matrix) ∧
            s.claims.daDigest = saltedDaClaimDigest σ c ∧
            OpensUnder σ c.daRoot c.membershipChallenge matrix) ∨
          ∃ n ∈ extractNodes (nodeDecodingAt G σ L) level depth s π, n.level = level + depth ∧
            n.statement.claims.daDigest = s.claims.daDigest
  | 0, level, s, π, _ => Or.inr (Or.inr ⟨_, root_mem_extractNodes level 0 s π, rfl, rfl⟩)
  | depth + 1, level, s, π, hg => by
    obtain ⟨dec, hdec, -, -, hrel⟩ := hg _ (root_mem_extractNodes level (depth + 1) s π)
    have hda := hrel.2.1
    unfold SaltedDaDigestHeld at hda
    rcases hm : dec.witness.daMatrix with _ | ⟨c, matrix⟩
    · rw [hm] at hda
      rcases hda with hz | ⟨child, hcm, hcd⟩
      · exact Or.inl hz
      · rcases da_heldAt depth (level + 1) child.statement child.proof
            (good_child hdec hcm hg) with hz | ⟨n, hn, d', hd', c', m', hm', he, ho⟩ |
            ⟨n, hn, hl, he⟩
        · exact Or.inl (hcd ▸ hz)
        · exact Or.inr (Or.inl ⟨n, mem_extractNodes_child hdec hcm hn, d', hd', c', m', hm',
            hcd ▸ he, ho⟩)
        · exact Or.inr (Or.inr ⟨n, mem_extractNodes_child hdec hcm hn, by rw [hl]; omega,
            he.trans hcd⟩)
    · rw [hm] at hda
      exact Or.inr (Or.inl ⟨_, root_mem_extractNodes level (depth + 1) s π, dec, hdec, c, matrix,
        hm, hda.1, hda.2⟩)

/-- **The signature conclusions of a good tree.** -/
theorem signaturesHeld_of_goodAt {depth : ℕ} {s : NodeStatement} {π : Proof}
    (hg : ∀ n ∈ extractNodes (nodeDecodingAt G σ L) 0 depth s π, ExplainedAt G σ n) :
    SignaturesHeld depth s (extractNodes (nodeDecodingAt G σ L) 0 depth s π) := by
  have hx := xmss_heldAt depth 0 s π hg
  have hp := sphincs_heldAt depth 0 s π hg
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

/-- **An event of the DA root** under `σ` in the nodes: the derived claim has the zero digest, or a
node's DA claim differs from the derived one with the same keyed digest, or a node's matrix opens
the derived claim with a row that is not a codeword. -/
def DaEventAt (σ : Digest) (daRoot : Option Digest) (nodes : List TreeNode) : Prop :=
  ∃ R, daRoot = some R ∧
    let derived := derivedDaClaim σ R
    keyedHash σ (daClaimPreimage derived) = zeroDigest ∨
      (∃ n ∈ nodes, ∃ dec, n.decoding = some dec ∧ ∃ c matrix,
        dec.witness.daMatrix = some (c, matrix) ∧ daClaimPreimage c ≠ daClaimPreimage derived ∧
        keyedHash σ (daClaimPreimage c) = keyedHash σ (daClaimPreimage derived)) ∨
      ∃ n ∈ nodes, ∃ dec, n.decoding = some dec ∧ ∃ matrix,
        dec.witness.daMatrix = some (derived, matrix) ∧
        OpensUnder σ R (membershipChallenge σ R) matrix ∧ ¬ RowsAreCodewords matrix

/-- **The DA conclusion of a good tree** whose root's digest is the one the outer verifier expects
under `σ`: the DA root is held, or an event of the DA root. -/
theorem daHeld_of_goodAt {depth : ℕ} {s : NodeStatement} {π : Proof} {daRoot : Option Digest}
    (hg : ∀ n ∈ extractNodes (nodeDecodingAt G σ L) 0 depth s π, ExplainedAt G σ n)
    (hda : s.claims.daDigest = saltedDaDigestOf σ daRoot) :
    DaHeldAt σ depth daRoot s (extractNodes (nodeDecodingAt G σ L) 0 depth s π) ∨
      DaEventAt σ daRoot (extractNodes (nodeDecodingAt G σ L) 0 depth s π) := by
  rcases daRoot with _ | R
  · exact Or.inl fun R h ↦ absurd h (by simp)
  have hroot : s.claims.daDigest = keyedHash σ (daClaimPreimage (derivedDaClaim σ R)) := hda
  rcases da_heldAt depth 0 s π hg with hz | ⟨n, hn, dec, hdec, c, m, hm, he, ho⟩ |
      ⟨n, hn, hl, he⟩
  · exact Or.inr ⟨R, rfl, Or.inl (hroot ▸ hz)⟩
  · by_cases hpre : daClaimPreimage c = daClaimPreimage (derivedDaClaim σ R)
    · obtain rfl := daClaimPreimage_injective hpre
      by_cases hcw : RowsAreCodewords m
      · exact Or.inl fun R' hR ↦ by
          cases hR
          exact Or.inl ⟨n, hn, dec, hdec, m, hm, ho, hcw⟩
      · exact Or.inr ⟨R, rfl, Or.inr (Or.inr ⟨n, hn, dec, hdec, m, hm, ho, hcw⟩)⟩
    · exact Or.inr ⟨R, rfl, Or.inr (Or.inl ⟨n, hn, dec, hdec, c, m, hm, hpre,
        he.symm.trans hroot⟩)⟩
  · exact Or.inl fun R' hR ↦ by
      cases hR
      exact Or.inr ⟨n, hn, by rw [hl, Nat.zero_add], he⟩

end Held

end
end Recursion.Salted
