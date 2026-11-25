/-
  Recursion.Salted.Tree

  The salted tree: the first nodes of the tree good or an event at one of them; a good tree has at
  most its root's node count of nodes; what a good tree holds.
-/

module

public import Recursion.Salted.Node

/-!
# The salted tree

* `tree_soundAt`: from a node of node count below `2^64 - 1`, accepted with the answers under `σ`,
  whose deferred claim holds, the first `j` nodes of the tree extracted under `σ` are each
  explained, or one of them has an event of its proof or decoding, or a bad batching
  (`node_soundAt`, `children_soundAt`, by induction on the depth; the first nodes of a list of
  subtrees by `take_flatMap_cases`).
* **`length_le_of_explained`**: where the first `j` nodes are explained and the root's node count
  `n` is positive and at most `j`, the tree has at most `n` nodes, counted with repetition. An
  explained node's decoding is of its own count, one more than the sum of its children's, each
  positive (`NodeCountHeld`), and its children's subtrees, met in turn, take at most their counts.
* `level_lt_length`: a node's level is below the tree's length, so a tree of fewer nodes than the
  depth reaches no node at the depth.
* `xmss_heldAt`, `sphincs_heldAt`, `da_heldAt`, `claimsHeld_of_goodAt`: what a tree of explained
  nodes with no node at the depth holds; the DA root is held, or the derived claim has the zero
  digest, or a node's DA claim collides with the derived one under the keyed hash, or a node's
  matrix opens the derived claim with a row that is not a codeword.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node

@[expose] public section

/-! ## The nodes -/

section Nodes

variable {decode : NodeStatement → ℕ → Proof → Option SaltedDecoding}

/-- A node carries its own decoding. -/
theorem decoding_of_mem_extractNodes {m : TreeNode} :
    ∀ {level depth : ℕ} {s : NodeStatement} {n : ℕ} {π : Proof},
      m ∈ extractNodes decode level depth s n π →
      m.decoding = decode m.statement m.nodeCount m.proof
  | level, 0, s, n, π, hm => by
    simp only [extractNodes, List.mem_singleton] at hm
    subst hm
    rfl
  | level, depth + 1, s, n, π, hm => by
    simp only [extractNodes, List.mem_cons] at hm
    rcases hm with rfl | hm
    · rfl
    · cases hd : decode s n π with
      | none => simp only [hd, List.not_mem_nil] at hm
      | some dec =>
        simp only [hd, List.mem_flatMap] at hm
        obtain ⟨c, -, hm⟩ := hm
        exact decoding_of_mem_extractNodes hm

/-- The nodes under a child of a decoded node, with its node count, are nodes of the tree. -/
theorem mem_extractNodes_child {level depth : ℕ} {s : NodeStatement} {n : ℕ} {π : Proof}
    {dec : SaltedDecoding} (hdec : decode s n π = some dec) {c : Child} {k : ℕ}
    (hc : (c, k) ∈ dec.witness.children.zip dec.childCounts) {m : TreeNode}
    (hm : m ∈ extractNodes decode (level + 1) depth c.statement k c.proof) :
    m ∈ extractNodes decode level (depth + 1) s n π := by
  simp only [extractNodes, hdec, List.mem_cons, List.mem_flatMap]
  exact Or.inr ⟨(c, k), hc, hm⟩

/-- The root is a node of the tree. -/
theorem root_mem_extractNodes (level depth : ℕ) (s : NodeStatement) (n : ℕ) (π : Proof) :
    (⟨level, s, n, π, decode s n π⟩ : TreeNode) ∈ extractNodes decode level depth s n π := by
  cases depth <;> simp [extractNodes]

/-- The tree starts with its root. -/
theorem extractNodes_eq_cons (level depth : ℕ) (s : NodeStatement) (n : ℕ) (π : Proof) :
    ∃ rest, extractNodes decode level depth s n π = ⟨level, s, n, π, decode s n π⟩ :: rest := by
  cases depth <;> exact ⟨_, rfl⟩

/-- **A node's level is below the tree's length**, counted from the root's level. -/
theorem level_lt_length : ∀ {depth level : ℕ} {s : NodeStatement} {n : ℕ} {π : Proof}
    {m : TreeNode}, m ∈ extractNodes decode level depth s n π →
      m.level < level + (extractNodes decode level depth s n π).length
  | 0, level, s, n, π, m, hm => by
    simp only [extractNodes, List.mem_singleton] at hm
    subst hm
    simp only [extractNodes, List.length_singleton]
    omega
  | depth + 1, level, s, n, π, m, hm => by
    simp only [extractNodes, List.mem_cons] at hm
    rcases hm with rfl | hm
    · simp only [extractNodes, List.length_cons]
      omega
    · cases hd : decode s n π with
      | none => simp only [hd, List.not_mem_nil] at hm
      | some dec =>
        simp only [hd, List.mem_flatMap] at hm
        obtain ⟨c, hc, hm⟩ := hm
        have h1 := level_lt_length hm
        have h2 := le_sum_of_mem (List.mem_map_of_mem (f := fun c : Child × ℕ ↦
          (extractNodes decode (level + 1) depth c.1.statement c.2 c.1.proof).length) hc)
        simp only [extractNodes, hd, List.length_cons, List.length_flatMap]
        omega

end Nodes

/-! ## The first nodes of a list of subtrees -/

/-- **The first `j` entries of a concatenation** all satisfy `Q`, or one satisfies `R`, where this
holds of the first entries of each part. -/
theorem take_flatMap_cases {α β : Type} (f : β → List α) (Q R : α → Prop) :
    ∀ xs : List β, (∀ x ∈ xs, ∀ j, (∀ m ∈ (f x).take j, Q m) ∨ ∃ m ∈ (f x).take j, R m) →
      ∀ j, (∀ m ∈ (xs.flatMap f).take j, Q m) ∨ ∃ m ∈ (xs.flatMap f).take j, R m
  | [], _, j => Or.inl (by simp)
  | x :: xs, h, j => by
    rw [List.flatMap_cons, List.take_append]
    rcases h x List.mem_cons_self j with h1 | ⟨m, hm, hr⟩
    · rcases take_flatMap_cases f Q R xs (fun y hy ↦ h y (List.mem_cons_of_mem _ hy))
          (j - (f x).length) with h2 | ⟨m, hm, hr⟩
      · exact Or.inl fun m hm ↦ (List.mem_append.mp hm).elim (h1 m) (h2 m)
      · exact Or.inr ⟨m, List.mem_append_right _ hm, hr⟩
    · exact Or.inr ⟨m, List.mem_append_left _ hm, hr⟩

variable {G : SaltedGuest}

/-! ## The tree -/

/-- A child's node count in a decoding whose counts are held is below `2^64 - 1`. -/
theorem childCount_lt {n : ℕ} {w : NodeWitness} {counts : List ℕ}
    (h : NodeCountHeld n w counts) {c : Child} {k : ℕ} (hk : (c, k) ∈ w.children.zip counts) :
    k < 2 ^ 64 - 1 := by
  have := (h.2.1 k (List.of_mem_zip hk).2).2
  unfold childCountBound at this
  omega

/-- **The first nodes of the tree from an accepted node under `σ`**: each explained, or an event at
one of them. -/
theorem tree_soundAt (hG : G.KnowledgeSound) (σ : Digest) (L : List Bytes) :
    ∀ (depth level : ℕ) (s : NodeStatement) (n : ℕ) (π : Proof), n < 2 ^ 64 - 1 →
      Accepted (SecondDigest.seededSecondDigest G.program (nodeInputAt σ s n))
        (keyedAnswers G.program σ) keccakPermAnswers π →
      s.deferredClaim.HoldsWithShape G.bytecode → ∀ j,
      (∀ m ∈ (extractNodes (nodeDecodingAt G σ L) level depth s n π).take j, ExplainedAt G σ m) ∨
        ∃ m ∈ (extractNodes (nodeDecodingAt G σ L) level depth s n π).take j,
          ProofEventAt G σ L m ∨ BatchEventAt G σ m
  | depth, level, s, n, π, hn, hacc, hs, 0 => Or.inl (by simp)
  | 0, level, s, n, π, hn, hacc, hs, j + 1 => by
    simp only [extractNodes, List.take_succ_cons, List.take_nil, List.mem_singleton,
      forall_eq, exists_eq_left]
    rcases node_soundAt (L := L) hG level hn hacc hs.1 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  | depth + 1, level, s, n, π, hn, hacc, hs, j + 1 => by
    rcases node_soundAt (L := L) hG level hn hacc hs.1 with
      ⟨dec, hdec, hseed, hst, hcnt, hrel, h16⟩ | h
    · have hdec : nodeDecodingAt G σ L s n π = some dec := hdec
      have hroot : ExplainedAt G σ ⟨level, s, n, π, some dec⟩ :=
        ⟨dec, rfl, hseed, hst, hcnt, hrel, h16⟩
      rcases children_soundAt hrel hs with hch | ⟨hshape, hrounds, hbad⟩
      · have hsub := take_flatMap_cases
          (fun c : Child × ℕ ↦ extractNodes (nodeDecodingAt G σ L) (level + 1) depth c.1.statement
            c.2 c.1.proof) (ExplainedAt G σ) (fun m ↦ ProofEventAt G σ L m ∨ BatchEventAt G σ m)
          (dec.witness.children.zip dec.childCounts)
          (fun c hc j' ↦ tree_soundAt hG σ L depth (level + 1) c.1.statement c.2 c.1.proof
            (childCount_lt hrel.2.2.2.2 hc) (hch c.1 c.2 hc).1 (hch c.1 c.2 hc).2 j') j
        simp only [extractNodes, hdec, List.take_succ_cons, List.mem_cons, forall_eq_or_imp,
          exists_eq_or_imp]
        rcases hsub with hg | ⟨m, hm, he⟩
        · exact Or.inl ⟨hroot, hg⟩
        · exact Or.inr (Or.inr ⟨m, hm, he⟩)
      · refine Or.inr ⟨⟨level, s, n, π, nodeDecodingAt G σ L s n π⟩, ?_,
          Or.inr ⟨dec, hdec, h16, hshape, hrounds, hbad⟩⟩
        obtain ⟨rest, hr⟩ := extractNodes_eq_cons (decode := nodeDecodingAt G σ L) level (depth + 1)
          s n π
        rw [hr, List.take_succ_cons]
        exact List.mem_cons_self
    · refine Or.inr ⟨⟨level, s, n, π, nodeDecodingAt G σ L s n π⟩, ?_, Or.inl h⟩
      obtain ⟨rest, hr⟩ := extractNodes_eq_cons (decode := nodeDecodingAt G σ L) level (depth + 1)
        s n π
      rw [hr, List.take_succ_cons]
      exact List.mem_cons_self

/-! ## A good tree is within its root's count -/

/-- **A tree whose first `j` nodes are explained has at most its root's node count `n` of nodes**,
where `0 < n ≤ j`. An explained node's count is one more than the sum of its children's, each
positive, and each child's subtree, met with the count left, takes at most the child's count. -/
theorem length_le_of_explained (σ : Digest) (L : List Bytes) :
    ∀ (depth level : ℕ) (s : NodeStatement) (n : ℕ) (π : Proof) (j : ℕ), 0 < n → n ≤ j →
      (∀ m ∈ (extractNodes (nodeDecodingAt G σ L) level depth s n π).take j, ExplainedAt G σ m) →
      (extractNodes (nodeDecodingAt G σ L) level depth s n π).length ≤ n
  | depth, level, s, n, π, 0, h0, hj, _ => absurd hj (by omega)
  | 0, level, s, n, π, j + 1, h0, hj, hg => by
    simp only [extractNodes, List.length_singleton]
    omega
  | depth + 1, level, s, n, π, j + 1, h0, hj, hg => by
    obtain ⟨dec, hdec, -, -, -, hrel, -⟩ :=
      hg ⟨level, s, n, π, nodeDecodingAt G σ L s n π⟩ (by simp [extractNodes])
    have hdec : nodeDecodingAt G σ L s n π = some dec := hdec
    have hheld : NodeCountHeld n dec.witness dec.childCounts := hrel.2.2.2.2
    obtain ⟨hl, hpos, hsum⟩ := hheld
    set sub := fun c : Child × ℕ ↦
      extractNodes (nodeDecodingAt G σ L) (level + 1) depth c.1.statement c.2 c.1.proof
    have hrest : ∀ m ∈ ((dec.witness.children.zip dec.childCounts).flatMap sub).take j,
        ExplainedAt G σ m := fun m hm ↦ hg m (by
      simp only [extractNodes, hdec, List.take_succ_cons, List.mem_cons]
      exact Or.inr hm)
    have aux : ∀ ps : List (Child × ℕ), (∀ p ∈ ps, 0 < p.2) → ∀ i, (ps.map (·.2)).sum ≤ i →
        (∀ m ∈ (ps.flatMap sub).take i, ExplainedAt G σ m) →
        (ps.flatMap sub).length ≤ (ps.map (·.2)).sum := by
      intro ps
      induction ps with
      | nil => intro _ _ _ _; simp
      | cons p ps ih =>
        intro hp i hi hgi
        rw [List.flatMap_cons, List.take_append] at hgi
        simp only [List.map_cons, List.sum_cons] at hi
        have h1 : (sub p).length ≤ p.2 := length_le_of_explained σ L depth (level + 1)
          p.1.statement p.2 p.1.proof i (hp p List.mem_cons_self) (by omega)
          fun m hm ↦ hgi m (List.mem_append_left _ hm)
        have h2 := ih (fun q hq ↦ hp q (List.mem_cons_of_mem _ hq)) (i - (sub p).length)
          (by omega) fun m hm ↦ hgi m (List.mem_append_right _ hm)
        simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
        omega
    have hmap : (dec.witness.children.zip dec.childCounts).map (·.2) = dec.childCounts :=
      List.map_snd_zip (by omega)
    have h := aux _ (fun p hp ↦ (hpos p.2 (List.of_mem_zip hp).2).1) j (by rw [hmap]; omega)
      hrest
    rw [hmap] at h
    have hlen : (extractNodes (nodeDecodingAt G σ L) level (depth + 1) s n π).length =
        ((dec.witness.children.zip dec.childCounts).flatMap sub).length + 1 := by
      simp only [extractNodes, hdec, List.length_cons]
      rfl
    omega

/-! ## What a good tree holds -/

/-- A member of a list has a partner in its zip with a list at least as long. -/
theorem exists_zip_of_mem {α β : Type} {l₁ : List α} {l₂ : List β} (hl : l₁.length ≤ l₂.length)
    {a : α} (ha : a ∈ l₁) : ∃ b, (a, b) ∈ l₁.zip l₂ := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  refine ⟨l₂[i]'(by omega), ?_⟩
  have := List.getElem_mem (l := l₁.zip l₂) (show i < (l₁.zip l₂).length by
    simp only [List.length_zip]; omega)
  simpa only [List.getElem_zip] using this

section Held

variable {σ : Digest} {L : List Bytes}

/-- A good tree's subtree under a child, with its node count, is good. -/
theorem good_child {level depth : ℕ} {s : NodeStatement} {n : ℕ} {π : Proof}
    {dec : SaltedDecoding} (hdec : nodeDecodingAt G σ L s n π = some dec) {c : Child} {k : ℕ}
    (hc : (c, k) ∈ dec.witness.children.zip dec.childCounts)
    (hg : ∀ m ∈ extractNodes (nodeDecodingAt G σ L) level (depth + 1) s n π, ExplainedAt G σ m) :
    ∀ m ∈ extractNodes (nodeDecodingAt G σ L) (level + 1) depth c.statement k c.proof,
      ExplainedAt G σ m :=
  fun _ hm ↦ hg _ (mem_extractNodes_child hdec hc hm)

/-- A child of a good node has a node count in the node's decoding. -/
theorem child_count {s : NodeStatement} {n : ℕ} {dec : SaltedDecoding}
    (hrel : SaltedNodeRelation G.bytecode σ s n dec.witness dec.childCounts)
    {c : Child} (hc : c ∈ dec.witness.children) :
    ∃ k, (c, k) ∈ dec.witness.children.zip dec.childCounts :=
  exists_zip_of_mem (by rw [hrel.2.2.2.2.1]) hc

/-- **A good tree holds the root's leanXMSS claims**: by a raw signature or at the frontier. -/
theorem xmss_heldAt :
    ∀ (depth level : ℕ) (s : NodeStatement) (n : ℕ) (π : Proof),
      (∀ m ∈ extractNodes (nodeDecodingAt G σ L) level depth s n π, ExplainedAt G σ m) →
      ∀ claim ∈ s.claims.xmss,
        XmssBacked (extractNodes (nodeDecodingAt G σ L) level depth s n π) claim ∨
          ∃ m ∈ extractNodes (nodeDecodingAt G σ L) level depth s n π, m.level = level + depth ∧
            claim ∈ m.statement.claims.xmss
  | 0, level, s, n, π, _, _, hc => Or.inr ⟨_, root_mem_extractNodes level 0 s n π, rfl, hc⟩
  | depth + 1, level, s, n, π, hg, claim, hc => by
    obtain ⟨dec, hdec, -, -, -, hrel, -⟩ := hg _ (root_mem_extractNodes level (depth + 1) s n π)
    obtain ⟨hx, -, hxc, -⟩ := hrel.1
    rcases hxc claim hc with hraw | ⟨c, hcm, hcl⟩
    · obtain ⟨raw, hmem, rfl⟩ := List.mem_map.mp hraw
      exact Or.inl ⟨_, root_mem_extractNodes level (depth + 1) s n π, dec, hdec, raw.2, hmem,
        hx raw hmem⟩
    · obtain ⟨k, hk⟩ := child_count hrel hcm
      rcases xmss_heldAt depth (level + 1) c.statement k c.proof (good_child hdec hk hg) claim
          hcl with ⟨m, hm, h⟩ | ⟨m, hm, hl, h⟩
      · exact Or.inl ⟨m, mem_extractNodes_child hdec hk hm, h⟩
      · exact Or.inr ⟨m, mem_extractNodes_child hdec hk hm, by rw [hl]; omega, h⟩

/-- **A good tree holds the root's leanSPHINCS claims**: by a raw signature or at the frontier. -/
theorem sphincs_heldAt :
    ∀ (depth level : ℕ) (s : NodeStatement) (n : ℕ) (π : Proof),
      (∀ m ∈ extractNodes (nodeDecodingAt G σ L) level depth s n π, ExplainedAt G σ m) →
      ∀ claim ∈ s.claims.sphincs,
        SphincsBacked (extractNodes (nodeDecodingAt G σ L) level depth s n π) claim ∨
          ∃ m ∈ extractNodes (nodeDecodingAt G σ L) level depth s n π, m.level = level + depth ∧
            claim ∈ m.statement.claims.sphincs
  | 0, level, s, n, π, _, _, hc => Or.inr ⟨_, root_mem_extractNodes level 0 s n π, rfl, hc⟩
  | depth + 1, level, s, n, π, hg, claim, hc => by
    obtain ⟨dec, hdec, -, -, -, hrel, -⟩ := hg _ (root_mem_extractNodes level (depth + 1) s n π)
    obtain ⟨-, hx, -, hxc⟩ := hrel.1
    rcases hxc claim hc with hraw | ⟨c, hcm, hcl⟩
    · obtain ⟨raw, hmem, rfl⟩ := List.mem_map.mp hraw
      exact Or.inl ⟨_, root_mem_extractNodes level (depth + 1) s n π, dec, hdec, raw.2, hmem,
        hx raw hmem⟩
    · obtain ⟨k, hk⟩ := child_count hrel hcm
      rcases sphincs_heldAt depth (level + 1) c.statement k c.proof (good_child hdec hk hg) claim
          hcl with ⟨m, hm, h⟩ | ⟨m, hm, hl, h⟩
      · exact Or.inl ⟨m, mem_extractNodes_child hdec hk hm, h⟩
      · exact Or.inr ⟨m, mem_extractNodes_child hdec hk hm, by rw [hl]; omega, h⟩

/-- **A good tree holds the root's DA digest**: zero, a node's matrix's DA claim under `σ`, or a
frontier node's digest. -/
theorem da_heldAt :
    ∀ (depth level : ℕ) (s : NodeStatement) (n : ℕ) (π : Proof),
      (∀ m ∈ extractNodes (nodeDecodingAt G σ L) level depth s n π, ExplainedAt G σ m) →
        s.claims.daDigest = zeroDigest ∨
          (∃ m ∈ extractNodes (nodeDecodingAt G σ L) level depth s n π, ∃ dec,
            m.decoding = some dec ∧ ∃ c matrix, dec.witness.daMatrix = some (c, matrix) ∧
            s.claims.daDigest = saltedDaClaimDigest σ c ∧
            OpensUnder σ c.daRoot c.membershipChallenge matrix) ∨
          ∃ m ∈ extractNodes (nodeDecodingAt G σ L) level depth s n π, m.level = level + depth ∧
            m.statement.claims.daDigest = s.claims.daDigest
  | 0, level, s, n, π, _ => Or.inr (Or.inr ⟨_, root_mem_extractNodes level 0 s n π, rfl, rfl⟩)
  | depth + 1, level, s, n, π, hg => by
    obtain ⟨dec, hdec, -, -, -, hrel, -⟩ := hg _ (root_mem_extractNodes level (depth + 1) s n π)
    have hda := hrel.2.1
    unfold SaltedDaDigestHeld at hda
    rcases hm : dec.witness.daMatrix with _ | ⟨c, matrix⟩
    · rw [hm] at hda
      rcases hda with hz | ⟨child, hcm, hcd⟩
      · exact Or.inl hz
      · obtain ⟨k, hk⟩ := child_count hrel hcm
        rcases da_heldAt depth (level + 1) child.statement k child.proof
            (good_child hdec hk hg) with hz | ⟨m, hm', d', hd', c', m', hm'', he, ho⟩ |
            ⟨m, hm', hl, he⟩
        · exact Or.inl (hcd ▸ hz)
        · exact Or.inr (Or.inl ⟨m, mem_extractNodes_child hdec hk hm', d', hd', c', m', hm'',
            hcd ▸ he, ho⟩)
        · exact Or.inr (Or.inr ⟨m, mem_extractNodes_child hdec hk hm', by rw [hl]; omega,
            he.trans hcd⟩)
    · rw [hm] at hda
      exact Or.inr (Or.inl ⟨_, root_mem_extractNodes level (depth + 1) s n π, dec, hdec, c,
        matrix, hm, hda.1, hda.2⟩)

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

/-- **What a good tree without a node at its depth holds**, its root's DA digest the one the outer
verifier expects under `σ`: the root's claims, or an event of the DA root. -/
theorem claimsHeld_of_goodAt {depth : ℕ} {o : TreeOutput}
    (hg : ∀ m ∈ extractNodes (nodeDecodingAt G σ L) 0 depth o.statement o.nodeCount o.proof,
      ExplainedAt G σ m)
    (hlev : ∀ m ∈ extractNodes (nodeDecodingAt G σ L) 0 depth o.statement o.nodeCount o.proof,
      m.level ≠ depth)
    (hda : o.statement.claims.daDigest = saltedDaDigestOf σ o.daRoot) :
    ClaimsHeldIn σ o
        (extractNodes (nodeDecodingAt G σ L) 0 depth o.statement o.nodeCount o.proof) ∨
      DaEventAt σ o.daRoot
        (extractNodes (nodeDecodingAt G σ L) 0 depth o.statement o.nodeCount o.proof) := by
  set T := extractNodes (nodeDecodingAt G σ L) 0 depth o.statement o.nodeCount o.proof
  have hx := xmss_heldAt depth 0 o.statement o.nodeCount o.proof hg
  have hp := sphincs_heldAt depth 0 o.statement o.nodeCount o.proof hg
  simp only [Nat.zero_add] at hx hp
  have hsig : (∀ claim ∈ o.statement.claims.xmss, XmssBacked T claim) ∧
      ∀ claim ∈ o.statement.claims.sphincs, SphincsBacked T claim :=
    ⟨fun claim hc ↦ (hx claim hc).resolve_right fun ⟨m, hm, hl, _⟩ ↦ hlev m hm hl,
      fun claim hc ↦ (hp claim hc).resolve_right fun ⟨m, hm, hl, _⟩ ↦ hlev m hm hl⟩
  rcases hr : o.daRoot with _ | R
  · exact Or.inl ⟨hsig.1, hsig.2, fun R h ↦ by rw [hr] at h; cases h⟩
  have hroot : o.statement.claims.daDigest =
      keyedHash σ (daClaimPreimage (derivedDaClaim σ R)) := by
    rw [hda, hr]
    rfl
  rcases da_heldAt depth 0 o.statement o.nodeCount o.proof hg with hz |
      ⟨m, hm, dec, hdec, c, mat, hmat, he, ho⟩ | ⟨m, hm, hl, -⟩
  · exact Or.inr ⟨R, rfl, Or.inl (hroot ▸ hz)⟩
  · by_cases hpre : daClaimPreimage c = daClaimPreimage (derivedDaClaim σ R)
    · obtain rfl := daClaimPreimage_injective hpre
      by_cases hcw : RowsAreCodewords mat
      · refine Or.inl ⟨hsig.1, hsig.2, fun R' hR ↦ ?_⟩
        obtain rfl : R = R' := Option.some.inj (hr.symm.trans hR)
        exact ⟨m, hm, dec, hdec, mat, hmat, ho, hcw⟩
      · exact Or.inr ⟨R, rfl, Or.inr (Or.inr ⟨m, hm, dec, hdec, mat, hmat, ho, hcw⟩)⟩
    · exact Or.inr ⟨R, rfl, Or.inr (Or.inl ⟨m, hm, dec, hdec, c, mat, hmat, hpre,
        he.symm.trans hroot⟩)⟩
  · exact absurd (by rw [hl, Nat.zero_add]) (hlev m hm)

end Held

end
end Recursion.Salted
