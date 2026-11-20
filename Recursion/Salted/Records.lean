/-
  Recursion.Salted.Records

  The records of the extracted tree win a local game on every bad event: `SaltedTreeRecordsWin`.
-/

module

public import Recursion.Salted.Tree

/-!
# The tree's records win

`saltedTreeRecordsWin` proves `SaltedTreeRecordsWin`. The games' wins are existential over the
records, so records of a list of nodes win where the records of the tree win and the list holds the
tree's nodes (`winsLocalGame_treeRecords_mono`); `winsLocalGame_saltedTree` is the case of the tree
itself. The root is accepted with the answers under the salt's seed `σ`, so the tree is good or a
node has an event (`tree_soundAt`). A good tree holds
the signature claims, and the DA root or a DA event (`daHeld_of_goodAt`). Every event but awareness
is a win of the tree's records:

* a collision among the listed inputs with the IV input: the IV input's answer is `σ`, the digest of
  the salt's string (the salt, then the IV input), and every other listed input's is the digest of
  its keyed input, a string of the collision game; the salt's string is no keyed input, as the IV
  input starts with the version tag's `l` where a keyed input has a zero byte
  (`winsCollision_of_listCollision`);
* two statements' strings, a node's DA claim and the derived one, or the derived claim's zero
  digest: strings of the records' statements and DA claims;
* a decoded seed other than `σ` with the node's digest, the two statements of the bytecode's
  shape: the node's seed link;
* acceptance with the answers the list explains and a bad group without an opening, or an
  unsupported member or residual passing the query group of a level whose word the list holds
  completely: the proof game, unless the listed inputs collide;
* a bad batching: the node's batching record, its conditions from `BatchEventAt`;
* a matrix that opens the derived claim with a row that is not a codeword: the node's matrix
  record.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node

@[expose] public section

variable {G : SaltedGuest}

/-! ## The salt's string -/

/-- The version tag starts with `l`. -/
theorem versionTag_head : versionTag.head? = some 108 := by
  simp [versionTag]
  decide +kernel

/-- The IV input starts with `l`. -/
theorem ivInput_head (prog : LeanIsaProgram) : (ivInput prog).head? = some 108 := by
  rw [ivInput, List.head?_append, versionTag_head]
  rfl

/-- **The salt's string is no keyed input.** -/
theorem saltString_ne_keyedInput (prog : LeanIsaProgram) (salt σ : Digest) (y : Bytes) :
    digestBytes salt ++ ivInput prog ≠ keyedInput σ y := by
  intro h
  have h' := congrArg (List.drop 32) h
  rw [keyedInput, List.append_assoc, List.drop_left' (digestBytes_length salt),
    List.drop_left' (digestBytes_length σ)] at h'
  have h0 : (List.replicate 240 (0 : UInt8) ++ y).head? = some 0 := by
    rw [List.replicate_succ]
    rfl
  have := ivInput_head prog
  rw [h', h0] at this
  exact absurd (Option.some.inj this) (by decide)

/-! ## Wins of the collision game -/

section Collision

variable {salt : Salt} {rs : List CollisionRecord}

/-- A string of a record is among the collision game's strings. -/
theorem mem_strings {x : Bytes} {r : CollisionRecord} (hr : r ∈ rs)
    (hx : x ∈ r.strings (seedOfSalt G.program salt)) :
    x ∈ (digestBytes salt ++ ivInput G.program) ::
      rs.flatMap (·.strings (seedOfSalt G.program salt)) :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r, hr, hx⟩)

/-- **Colliding strings of the records win the collision game.** -/
theorem winsCollision_of {xs : List Bytes} (hc : CollidesAmong xs)
    (hsub : ∀ x ∈ xs, ∃ r ∈ rs, x ∈ r.strings (seedOfSalt G.program salt)) :
    WinsCollision G salt rs := by
  obtain ⟨x, hx, y, hy, hne, he⟩ := hc
  obtain ⟨r, hr, hxr⟩ := hsub x hx
  obtain ⟨r', hr', hyr⟩ := hsub y hy
  exact Or.inl ⟨x, mem_strings hr hxr, y, mem_strings hr' hyr, hne, he⟩

/-- **A string of the records with the zero digest wins the collision game.** -/
theorem winsCollision_of_zero {x : Bytes} {r : CollisionRecord} (hr : r ∈ rs)
    (hx : x ∈ r.strings (seedOfSalt G.program salt)) (hz : keccak256 x = zeroDigest) :
    WinsCollision G salt rs :=
  Or.inr ⟨x, mem_strings hr hx, hz⟩

/-- **A collision among the listed inputs under the salt's seed wins the collision game**, where the
records list the inputs. -/
theorem winsCollision_of_listCollision {L : List Bytes} (hL : CollisionRecord.payloads L ∈ rs)
    (h : Collision G.program (keyedAnswers G.program (seedOfSalt G.program salt)) L) :
    WinsCollision G salt rs := by
  set σ := seedOfSalt G.program salt
  set iv := ivInput G.program
  let str (z : Bytes) : Bytes := if z = iv then digestBytes salt ++ iv else keyedInput σ z
  have hmem : ∀ z ∈ iv :: L, str z ∈ (digestBytes salt ++ iv) :: rs.flatMap (·.strings σ) := by
    intro z hz
    by_cases hzi : z = iv
    · simp only [str, hzi, ↓reduceIte, List.mem_cons, true_or]
    · simp only [str, hzi, ↓reduceIte]
      rcases List.mem_cons.mp hz with rfl | hzL
      · exact absurd rfl hzi
      · exact mem_strings hL (List.mem_map.mpr ⟨z, hzL, rfl⟩)
  have hans : ∀ z, keyedAnswers G.program σ z = some (keccak256 (str z)) := by
    intro z
    simp only [keyedAnswers, str]
    split_ifs <;> rfl
  obtain ⟨x, hx, y, hy, hne, d, hxd, hyd⟩ := h
  rw [hans] at hxd hyd
  refine Or.inl ⟨str x, hmem x hx, str y, hmem y hy, ?_, ?_⟩
  · intro he
    simp only [str] at he
    split_ifs at he with h1 h2 h2
    · exact hne (h1.trans h2.symm)
    · exact saltString_ne_keyedInput _ salt σ y he
    · exact saltString_ne_keyedInput _ salt σ x he.symm
    · exact hne (keyedInput_inj he)
  · exact (Option.some.inj hxd).trans (Option.some.inj hyd).symm

end Collision

/-! ## The records of a tree -/

section Members

variable {o : TreeOutput} {tree : List TreeNode} {n : TreeNode} {dec : SeedStatementAndWitness}

theorem payloads_mem : CollisionRecord.payloads o.list ∈ (treeRecords o tree).collisions :=
  List.mem_cons_self

theorem derived_mem {R : Digest} (h : o.daRoot = some R) :
    CollisionRecord.derivedDaClaim R ∈ (treeRecords o tree).collisions := by
  unfold treeRecords
  simp only [h]
  simp

theorem nodeCollision_mem (hn : n ∈ tree) {r : CollisionRecord} (hr : r ∈ nodeCollisionRecords n) :
    r ∈ (treeRecords o tree).collisions := by
  show r ∈ CollisionRecord.payloads o.list :: (_ ++ tree.flatMap nodeCollisionRecords)
  exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨n, hn, hr⟩))

theorem statement_mem (hn : n ∈ tree) :
    CollisionRecord.statement n.statement ∈ (treeRecords o tree).collisions :=
  nodeCollision_mem hn (by simp [nodeCollisionRecords])

theorem decodedStatement_mem (hn : n ∈ tree) (hdec : n.decoding = some dec) :
    CollisionRecord.statement dec.statement ∈ (treeRecords o tree).collisions :=
  nodeCollision_mem hn (by simp [nodeCollisionRecords, hdec])

theorem daClaim_mem (hn : n ∈ tree) (hdec : n.decoding = some dec) {c : DaClaim}
    {m : Da.MatrixWitness} (hm : dec.witness.daMatrix = some (c, m)) :
    CollisionRecord.daClaim c ∈ (treeRecords o tree).collisions :=
  nodeCollision_mem hn (by simp [nodeCollisionRecords, hdec, hm])

theorem seedLink_mem (hn : n ∈ tree) (hdec : n.decoding = some dec) :
    (⟨n.statement, dec.seed, dec.statement⟩ : SeedLinkRecord) ∈ (treeRecords o tree).seedLinks := by
  simp only [treeRecords, List.mem_flatMap]
  exact ⟨n, hn, by simp [nodeSeedLinks, hdec]⟩

theorem proof_mem (hn : n ∈ tree) :
    (n.statement, n.proof) ∈ (treeRecords o tree).proofs.proofs :=
  List.mem_map.mpr ⟨n, hn, rfl⟩

theorem batching_mem (hn : n ∈ tree) (hdec : n.decoding = some dec) :
    (⟨dec.witness.children, dec.witness.batchingHints⟩ : BatchingRecord) ∈
      (treeRecords o tree).batchings := by
  simp only [treeRecords, List.mem_flatMap]
  exact ⟨n, hn, by simp [nodeBatchings, hdec]⟩

theorem matrix_mem (hn : n ∈ tree) (hdec : n.decoding = some dec) {c : DaClaim}
    {m : Da.MatrixWitness} (hm : dec.witness.daMatrix = some (c, m)) :
    (⟨c.daRoot, m⟩ : MatrixRecord) ∈ (treeRecords o tree).matrices := by
  simp only [treeRecords, List.mem_flatMap]
  exact ⟨n, hn, by simp [nodeMatrices, hdec, hm]⟩

end Members

/-! ## Records of more nodes -/

section Mono

variable {salt : Salt}

theorem winsCollision_mono {rs rs' : List CollisionRecord} (h : ∀ r ∈ rs, r ∈ rs')
    (hw : WinsCollision G salt rs) : WinsCollision G salt rs' := by
  have hsub : ∀ x ∈ (digestBytes salt ++ ivInput G.program) ::
      rs.flatMap (·.strings (seedOfSalt G.program salt)),
      x ∈ (digestBytes salt ++ ivInput G.program) ::
        rs'.flatMap (·.strings (seedOfSalt G.program salt)) := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · obtain ⟨r, hr, hxr⟩ := List.mem_flatMap.mp hx
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r, h r hr, hxr⟩)
  rcases hw with ⟨x, hx, y, hy, hne, he⟩ | ⟨x, hx, hz⟩
  · exact Or.inl ⟨x, hsub x hx, y, hsub y hy, hne, he⟩
  · exact Or.inr ⟨x, hsub x hx, hz⟩

/-- **Records of a list holding the tree's nodes win where the tree's records win.** -/
theorem winsLocalGame_treeRecords_mono {o : TreeOutput} {tree nodes : List TreeNode}
    (h : ∀ n ∈ tree, n ∈ nodes) (hw : WinsLocalGame G salt (treeRecords o tree)) :
    WinsLocalGame G salt (treeRecords o nodes) := by
  have hfm : ∀ {β : Type} (f : TreeNode → List β) (b : β), b ∈ tree.flatMap f →
      b ∈ nodes.flatMap f := fun f b hb ↦ by
    obtain ⟨n, hn, hb⟩ := List.mem_flatMap.mp hb
    exact List.mem_flatMap.mpr ⟨n, h n hn, hb⟩
  rcases hw with hw | ⟨r, hr, hw⟩ | ⟨hc, r, hr, hw⟩ | ⟨r, hr, hw⟩ | ⟨r, hr, hw⟩
  · refine Or.inl (winsCollision_mono (fun r hr ↦ ?_) hw)
    change r ∈ CollisionRecord.payloads o.list :: (_ ++ tree.flatMap nodeCollisionRecords) at hr
    change r ∈ CollisionRecord.payloads o.list :: (_ ++ nodes.flatMap nodeCollisionRecords)
    rcases List.mem_cons.mp hr with hr | hr
    · exact hr ▸ List.mem_cons_self
    · rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hr)
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (hfm _ _ hr))
  · exact Or.inr (Or.inl ⟨r, hfm _ _ hr, hw⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨hc, r, ?_, hw⟩))
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hr
    exact List.mem_map.mpr ⟨n, h n hn, rfl⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hfm _ _ hr, hw⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hfm _ _ hr, hw⟩)))

end Mono

/-! ## The statement -/

/-- **The tree's records win on a bad event**: the records of the extracted tree itself. -/
theorem winsLocalGame_saltedTree (hG : G.KnowledgeSound) (salt : Salt) (depth : ℕ)
    (o : TreeOutput) (hacc : SaltedRootAccepted G salt o) (hnh : ¬ ClaimsHeldAt G salt depth o)
    (hna : ¬ BreaksAwarenessAt G salt depth o) :
    WinsLocalGame G salt (treeRecords o (saltedTree G (seedOfSalt G.program salt) depth o)) := by
  obtain ⟨h1, h2, h3⟩ := hacc
  set σ := seedOfSalt G.program salt with hσ
  have htree : saltedTree G σ depth o =
      extractNodes (nodeDecodingAt G σ o.list) 0 depth o.statement o.proof := rfl
  set tree := saltedTree G σ depth o
  set R := treeRecords o tree
  unfold WinsLocalGame
  rcases tree_soundAt hG σ o.list depth 0 o.statement o.proof h1 h2 with hg | ⟨n, hn, he⟩
  · rw [← htree] at hg
    have hs : SignaturesHeld depth o.statement tree := signaturesHeld_of_goodAt hg
    rcases daHeld_of_goodAt hg h3 with hd | ⟨r, hr, hev⟩
    · exact absurd ⟨hs, hd⟩ hnh
    rcases hev with hz | ⟨m, hm, dec, hdec, c, mat, hmat, hpre, he⟩ |
        ⟨m, hm, dec, hdec, mat, hmat, ho, hcw⟩
    · exact Or.inl (winsCollision_of_zero (derived_mem hr) (List.mem_singleton_self _) hz)
    · refine Or.inl (winsCollision_of (xs := [keyedInput σ (daClaimPreimage c),
        keyedInput σ (daClaimPreimage (derivedDaClaim σ r))])
        ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self,
          fun h ↦ hpre (keyedInput_inj h), he⟩ ?_)
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨_, daClaim_mem hm hdec hmat, List.mem_singleton_self _⟩
      · exact ⟨_, derived_mem hr, List.mem_singleton_self _⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨⟨r, mat⟩, matrix_mem hm hdec hmat, ho, hcw⟩)))
  · rw [← htree] at hn
    rcases he with hp | ⟨dec, hdec, h16, hsh, hr, hbad⟩
    · rcases hp with hu | hcol | hwe | ⟨dec, hdec, hs1, hs2, hne, hd⟩ | ⟨dec, hdec, hc⟩
      · exact absurd ⟨n, hn, hu⟩ hna
      · exact Or.inl (winsCollision_of_listCollision payloads_mem hcol)
      · by_cases hc : Collision G.program (keyedAnswers G.program σ) o.list
        · exact Or.inl (winsCollision_of_listCollision payloads_mem hc)
        · exact Or.inr (Or.inr (Or.inl ⟨hc, _, proof_mem hn, hwe⟩))
      · exact Or.inr (Or.inl ⟨_, seedLink_mem hn hdec, hs1, hs2, hne, hd⟩)
      · refine Or.inl (winsCollision_of hc ?_)
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact ⟨_, statement_mem hn, hx⟩
        · exact ⟨_, decodedStatement_mem hn hdec, hx⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨_, batching_mem hn hdec, h16, hsh, hr, hbad⟩)))

/-- **The tree's records win on a bad event.** -/
theorem saltedTreeRecordsWin : SaltedTreeRecordsWin := by
  intro G hG salt depth o hacc hnh hna tree distinct hdist
  exact winsLocalGame_treeRecords_mono (fun n hn ↦ (hdist.2 n).mpr hn)
    (winsLocalGame_saltedTree hG salt depth o hacc hnh hna)

end
end Recursion.Salted
