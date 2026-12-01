/-
  Recursion.Salted.Records

  The records of the extracted tree win a local game on every bad event: `SaltedTreeRecordsWin`.
-/

module

public import Recursion.Salted.Tree
public import Recursion.Extractor.Larger
public import Recursion.Extractor.LargerQ

/-!
# The tree's records win

`saltedTreeRecordsWin` proves `SaltedTreeRecordsWin`. The root is accepted with the answers under
the salt's seed `σ` for its node count, below `2^64 - 1`, so the first `nodes` nodes of the tree are
each explained, or one of them has an event (`tree_soundAt`). Where they are explained and the
root's count, positive as the root is accepted, is at most `nodes`, the tree has at most the root's
count of nodes (`length_le_of_explained`): the first `nodes` nodes are the whole tree, and no node is at the depth
`nodes`. Such a tree holds the root's claims, or a DA event (`claimsHeld_of_goodAt`). Every event
but awareness is a win of the records of the first `nodes` nodes:

* a collision among the listed inputs with the IV input: the IV input's answer is `σ`, the digest of
  the salt's string (the salt, then the IV input), and every other listed input's is the digest of
  its keyed input, a string of the collision game; the salt's string is no keyed input, as the IV
  input starts with the version tag's `l` where a keyed input has a zero byte
  (`winsCollision_of_listCollision`);
* two statements' strings, each with its node count, a node's DA claim and the derived one, or the
  derived claim's zero digest: strings of the records' statements and DA claims;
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

variable {seed : Digest} {o : TreeOutput} {tree : List TreeNode} {n : TreeNode}
  {dec : SaltedDecoding}

theorem payloads_mem :
    CollisionRecord.payloads (treeProofInputs seed tree ++ o.list) ∈
      (treeRecords seed o tree).collisions :=
  List.mem_cons_self

theorem derived_mem {R : Digest} (h : o.daRoot = some R) :
    CollisionRecord.derivedDaClaim R ∈ (treeRecords seed o tree).collisions := by
  unfold treeRecords
  simp only [h]
  simp

theorem nodeCollision_mem (hn : n ∈ tree) {r : CollisionRecord}
    (hr : r ∈ nodeCollisionRecords n) : r ∈ (treeRecords seed o tree).collisions := by
  show r ∈ CollisionRecord.payloads _ :: (_ ++ tree.flatMap nodeCollisionRecords)
  exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨n, hn, hr⟩))

theorem statement_mem (hn : n ∈ tree) :
    CollisionRecord.statement n.statement n.nodeCount ∈ (treeRecords seed o tree).collisions :=
  nodeCollision_mem hn (by simp [nodeCollisionRecords])

theorem decodedStatement_mem (hn : n ∈ tree) (hdec : n.decoding = some dec) :
    CollisionRecord.statement dec.statement dec.nodeCount ∈ (treeRecords seed o tree).collisions :=
  nodeCollision_mem hn (by simp [nodeCollisionRecords, hdec])

theorem daClaim_mem (hn : n ∈ tree) (hdec : n.decoding = some dec) {c : DaClaim}
    {m : Da.MatrixWitness} (hm : dec.witness.daMatrix = some (c, m)) :
    CollisionRecord.daClaim c ∈ (treeRecords seed o tree).collisions :=
  nodeCollision_mem hn (by simp [nodeCollisionRecords, hdec, hm])

theorem proof_mem (hn : n ∈ tree) :
    (n.statement, n.nodeCount, n.proof) ∈ (treeRecords seed o tree).proofs.proofs :=
  List.mem_map.mpr ⟨n, hn, rfl⟩

theorem batching_mem (hn : n ∈ tree) (hdec : n.decoding = some dec) :
    (⟨dec.witness.children, dec.childCounts, dec.witness.batchingHints⟩ : BatchingRecord) ∈
      (treeRecords seed o tree).batchings := by
  simp only [treeRecords, List.mem_flatMap]
  exact ⟨n, hn, by simp [nodeBatchings, hdec]⟩

theorem matrix_mem (hn : n ∈ tree) (hdec : n.decoding = some dec) {c : DaClaim}
    {m : Da.MatrixWitness} (hm : dec.witness.daMatrix = some (c, m)) :
    (⟨c.daRoot, m⟩ : MatrixRecord) ∈ (treeRecords seed o tree).matrices := by
  simp only [treeRecords, List.mem_flatMap]
  exact ⟨n, hn, by simp [nodeMatrices, hdec, hm]⟩

end Members

/-! ## The statement -/

/-- **The tree's records win on a bad event**: the records of the first `nodes` nodes of the tree
extracted to depth `nodes`, the root's node count at most `nodes` and below `2^64 - 1`. -/
theorem saltedTreeRecordsWin : SaltedTreeRecordsWin := by
  intro G hG salt nodes o hle hrange seed tree hacc hnh hna
  obtain ⟨h0, h1, h2, h3⟩ := hacc
  have htree : tree =
      extractNodes (nodeDecodingAt G seed o.list) 0 nodes o.statement o.nodeCount o.proof := rfl
  unfold WinsLocalGame
  rcases tree_soundAt hG seed o.list nodes 0 o.statement o.nodeCount o.proof hrange h1 h2 nodes
    with hg | ⟨n, hn, he⟩
  · rw [← htree] at hg
    have hlen : tree.length ≤ o.nodeCount :=
      length_le_of_explained seed o.list nodes 0 o.statement o.nodeCount o.proof nodes h0 hle hg
    have htake : tree.take nodes = tree := List.take_of_length_le (by omega)
    rw [htake] at hg ⊢
    have hlev : ∀ m ∈ tree, m.level ≠ nodes := fun m hm ↦ by
      rw [htree] at hm
      have := level_lt_length hm
      rw [← htree] at this
      omega
    rw [htree] at hg hlev
    rcases claimsHeld_of_goodAt hg hlev h3 with hc | ⟨r, hr, hev⟩
    · rw [← htree] at hc
      exact absurd hc hnh
    rw [← htree] at hev
    rcases hev with hz | ⟨m, hm, dec, hdec, c, mat, hmat, hpre, he⟩ |
        ⟨m, hm, dec, hdec, mat, hmat, ho, hcw⟩
    · exact Or.inl (winsCollision_of_zero (derived_mem hr) (List.mem_singleton_self _) hz)
    · refine Or.inl (winsCollision_of (xs := [keyedInput seed (daClaimPreimage c),
        keyedInput seed (daClaimPreimage (derivedDaClaim seed r))])
        ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self,
          fun h ↦ hpre (keyedInput_inj h), he⟩ ?_)
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨_, daClaim_mem hm hdec hmat, List.mem_singleton_self _⟩
      · exact ⟨_, derived_mem hr, List.mem_singleton_self _⟩
    · exact Or.inr (Or.inr (Or.inr ⟨⟨r, mat⟩, matrix_mem hm hdec hmat, ho, hcw⟩))
  · rw [← htree] at hn
    set distinct := tree.take nodes
    set allList := treeProofInputs seed distinct ++ o.list
    have hsub : o.list ++ proofInputs seed n.proof ⊆ allList := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_right _ hx
      · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨n, hn, hx⟩)
    rcases he with hp | ⟨dec, hdec, h16, hsh, hr, hbad⟩
    · rcases hp with hu | hcol | ⟨hl, hwe⟩ | ⟨dec, hdec, hc⟩
      · exact absurd ⟨n, List.mem_of_mem_take hn, hu⟩ hna
      · exact Or.inl (winsCollision_of_listCollision payloads_mem (collision_mono hsub hcol))
      · by_cases hc : Collision G.program (keyedAnswers G.program seed) allList
        · exact Or.inl (winsCollision_of_listCollision payloads_mem hc)
        · set V := SecondDigest.seededSecondDigest G.program
            (nodeInputAt seed n.statement n.nodeCount)
          have hl' : Accepted V (listedTable G.program (keyedAnswers G.program seed) allList)
              keccakPermAnswers n.proof :=
            Recursion.Rom.accepted_mono (listedTable_mono G.program hsub) (fun _ _ h ↦ h) hl
          refine Or.inr (Or.inl ⟨hc, _, proof_mem hn, hl', ?_⟩)
          rcases hwe with ⟨hacc_n, h₁, h₂, hpre, hb, hg, hbad⟩ | ⟨i, hQ, hW⟩
          · obtain ⟨h₁', h₂', hpre', -, -, -, hb', hg', -, hbad'⟩ :=
              badGroup_larger V _ _ _ _ _ _ _ hsub hc hpre hb hg hbad
            exact Or.inl ⟨hacc_n, h₁', h₂', hpre', hb', hg', hbad'⟩
          · rcases (queryPassOnLargerList V _ _ _ _ _ _ hsub hc hl hQ hW).2 with hQ' | hR'
            · exact Or.inr ⟨i, hQ', wordComplete_mono V hsub hl hW⟩
            · exact Or.inl hR'
      · refine Or.inl (winsCollision_of hc ?_)
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact ⟨_, statement_mem hn, hx⟩
        · exact ⟨_, decodedStatement_mem hn hdec, hx⟩
    · exact Or.inr (Or.inr (Or.inl ⟨_, batching_mem hn hdec, h16, hsh, hr, hbad⟩))

end
end Recursion.Salted
