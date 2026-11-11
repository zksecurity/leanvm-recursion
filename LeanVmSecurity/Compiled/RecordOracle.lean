/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.OracleReads
public import LeanVmSecurity.Compiled.RootGuard
public import LeanVmSecurity.Compiled.PathKeys
public import LeanVmSecurity.Compiled.AuthenticatedRandomOracle
public import LeanVmSecurity.Compiled.AcceptCongr

/-! The record games against the shared random oracle. An adversary outputs compiled proofs; the
game reads, for every record, its challenge keys, the empty-leaf digest, every Merkle expansion
with each expanded path's climb, and every operation predicted by the dictionary of the adversary's
own commitment-query log. The record events are the generic events at the logged hash and challenge
answers. -/

set_option autoImplicit false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

@[expose] public section
namespace LeanVmSecurity.Compiled.RecordOracle
open LeanVmSecurity.Field
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs StateRestoration
open OracleComp OracleSpec Commit.RandomOracleTrace ChallengeSnapshot
open scoped ENNReal

variable {S : Type} (family : Indexed.Family S) [DecidableEq (JointWitnessOracle.Key family)]

/-- The raw-byte answers recorded in a log; unrecorded inputs read the zero digest. -/
def logHash (log : QueryLog (JointWitnessOracle.Spec family)) (input : ByteArray) : Commit.Digest :=
  (Bcs.cacheOf (freshen log []) (.inl input)).getD (Vector.replicate 32 0)

/-- The challenge answers recorded in a log; unrecorded keys read an arbitrary challenge. -/
noncomputable def logTable (log : QueryLog (JointWitnessOracle.Spec family)) : Indexed.Challenges family :=
  fun key => ((Bcs.cacheOf (freshen log []) (.inr key)).getD (Classical.arbitrary _)).1

/-- The logged hash returns every recorded raw-byte answer of an actual execution. -/
theorem logHash_eq {α : Type} (program : OracleComp (JointWitnessOracle.Spec family) α)
    (table : (query : ByteArray ⊕ JointWitnessOracle.Key family) → (JointWitnessOracle.Spec family).Range query)
    (input : ByteArray)
    (member : ⟨.inl input, table (.inl input)⟩ ∈ tableQueryLog program table) :
    logHash family (tableQueryLog program table) input = table (.inl input) := by
  unfold logHash
  rw [freshen_tableLog_known program table _ member]
  rfl

/-- The logged table returns every recorded challenge answer of an actual execution. -/
theorem logTable_eq {α : Type} (program : OracleComp (JointWitnessOracle.Spec family) α)
    (table : (query : ByteArray ⊕ JointWitnessOracle.Key family) → (JointWitnessOracle.Spec family).Range query)
    (key : JointWitnessOracle.Key family)
    (member : ⟨.inr key, table (.inr key)⟩ ∈ tableQueryLog program table) :
    logTable family (tableQueryLog program table) key = (table (.inr key)).1 := by
  unfold logTable
  rw [freshen_tableLog_known program table _ member]
  rfl

/-- The logged hash agrees with every raw-byte entry of a sublog of an actual execution. -/
theorem logHash_agrees {α : Type} (program : OracleComp (JointWitnessOracle.Spec family) α)
    (table : (query : ByteArray ⊕ JointWitnessOracle.Key family) → (JointWitnessOracle.Spec family).Range query)
    (part : QueryLog (JointWitnessOracle.Spec family))
    (contained : ∀ entry ∈ part, entry ∈ tableQueryLog program table) :
    OracleReads.HashAgrees (logHash family (tableQueryLog program table)) part := by
  intro input value member
  have logged := contained _ member
  have value_eq : table (.inl input) = value := tableLog_agrees program table _ logged
  subst value_eq
  exact logHash_eq family program table input logged

/-- The challenge keys of a record's own compiled path. -/
def recordKeys (proof : Indexed.Proof family) : List (JointWitnessOracle.Key family) :=
  (prefixKeys (compiledCoin Commit.Digest (Indexed.coin family proof.1))
    (CorrelationIntractable.erasePath _ proof.2.1)).map (Sigma.mk proof.1)

/-- The Merkle commitments of a record. -/
def recordTrees (proof : Indexed.Proof family) : List TreeOpening :=
  trees (family.params proof.1) ⟨PUnit.unit, proof.2⟩

/-- The operation predicted by a dictionary at a record's commitment position. -/
def prediction (hash : ByteArray → Commit.Digest) (entries : List (Commit.Digest × ByteArray))
    (proof : Indexed.Proof family) (slot : ℕ) (v : MixedMerkleTree.Knowledge.Position) :
    MixedMerkleTree.Knowledge.Op (List K) Commit.Digest :=
  Indexed.dictionaryExtractor entries v
    (Indexed.nodeAdversary hash family (fun _ : PUnit => proof) (Indexed.dictionaryExtractor entries) slot v)
    PUnit.unit

omit [DecidableEq (JointWitnessOracle.Key family)] in
/-- Dictionary predictions read the hash only through the empty-leaf digest. -/
theorem prediction_congr (hash other : ByteArray → Commit.Digest)
    (empty : hash (Commit.leafBytes []) = other (Commit.leafBytes []))
    (entries : List (Commit.Digest × ByteArray)) (proof : Indexed.Proof family) (slot : ℕ)
    (v : MixedMerkleTree.Knowledge.Position) :
    prediction family hash entries proof slot v = prediction family other entries proof slot v := by
  induction v using (measure MixedMerkleTree.Knowledge.Position.rank).wf.induction with
  | h v ih =>
    unfold prediction
    simp only [Compiled.targetMap]
    rw [Indexed.nodeAdversary, Indexed.nodeAdversary]
    cases edge : v.parent 0 (fun _ => false) with
    | none =>
        dsimp only
        rw [show Commit.leafWith hash [] = Commit.leafWith other [] from empty]
        rfl
    | some pair =>
        obtain ⟨parent, right⟩ := pair
        dsimp only
        have parentEq := ih parent
          (MixedMerkleTree.Knowledge.Position.parent_rank_lt 0 (fun _ => false) v parent right edge)
        unfold prediction at parentEq
        rw [parentEq, show Commit.leafWith hash [] = Commit.leafWith other [] from empty]

/-- Every operation the dictionary predicts on a record's commitment trees, with the empty-leaf digest
fixed. -/
def extractionInputs (empty : Commit.Digest) (entries : List (Commit.Digest × ByteArray))
    (proof : Indexed.Proof family) : List ByteArray :=
  (List.range (recordTrees family proof).length).flatMap fun slot =>
    (Indexed.rootPositions (Indexed.treeAt family (fun _ : PUnit => proof) slot PUnit.unit).height).map fun v =>
      Commit.operationBytes (prediction family (fun _ => empty) entries proof slot v)

/-- Query every listed challenge key. -/
noncomputable def queryKeys : List (JointWitnessOracle.Key family) → OracleComp (JointWitnessOracle.Spec family) Unit
  | [] => pure ()
  | key :: rest => do
      let _ ← liftM ((JointWitnessOracle.Spec family).query (.inr key))
      queryKeys rest

/-- Query every listed raw-byte input. -/
def queryInputs : List ByteArray → OracleComp (JointWitnessOracle.Spec family) Unit
  | [] => pure ()
  | input :: rest => do
      let _ ← OracleReads.hashQ input
      queryInputs rest

/-- Climb every listed path. -/
def pathsQ : List Commit.Path → OracleComp (JointWitnessOracle.Spec family) Unit
  | [] => pure ()
  | path :: rest => do
      let _ ← OracleReads.pathQ path
      pathsQ rest

/-- Expand one commitment's pruned batch and climb each expanded path. -/
def treeQ (tree : TreeOpening) : OracleComp (JointWitnessOracle.Spec family) Unit := do
  let expanded ← OracleReads.expandQ tree.height tree.rowWords tree.leafWords tree.opening.queries
    tree.opening.batch
  match expanded with
  | none => pure ()
  | some (_, paths) => pathsQ family paths

/-- Expand every listed commitment's pruned batch and climb each expanded path. -/
def treesQ : List TreeOpening → OracleComp (JointWitnessOracle.Spec family) Unit
  | [] => pure ()
  | tree :: rest => do
      treeQ family tree
      treesQ rest

/-- The hash reads of the listed records: each record's Merkle expansions and climbs and every
operation predicted by the dictionary. -/
noncomputable def hashReads (entries : List (Commit.Digest × ByteArray)) (empty : Commit.Digest) :
    List (Indexed.Proof family) → OracleComp (JointWitnessOracle.Spec family) Unit
  | [] => pure ()
  | proof :: rest => do
      treesQ family (recordTrees family proof)
      queryInputs family (extractionInputs family empty entries proof)
      hashReads entries empty rest

/-- The game reads of the listed records: first every record's challenge keys, then the empty-leaf
digest and the hash reads, so every commitment root is bound before any game hash read. -/
noncomputable def recordsReads (entries : List (Commit.Digest × ByteArray))
    (proofs : List (Indexed.Proof family)) : OracleComp (JointWitnessOracle.Spec family) Unit := do
  queryKeys family (proofs.flatMap (recordKeys family))
  let empty ← OracleReads.hashQ (Commit.leafBytes [])
  hashReads family entries empty proofs

/-- The record game: the adversary outputs records on the shared oracle, the game reads every record,
and the dictionary entries are the adversary's own commitment-query log. -/
noncomputable def experiment (A : OracleComp (JointWitnessOracle.Spec family) (List (Indexed.Proof family))) :
    OracleComp (JointWitnessOracle.Spec family)
      (List (Indexed.Proof family) × List (Commit.Digest × ByteArray) × QueryLog (JointWitnessOracle.Spec family)) := do
  let (proofs, adversaryLog) ← A.withQueryLog
  let entries := MerkleTrace.logEntries (freshen adversaryLog [])
  let (_, readLog) ← (recordsReads family entries proofs).withQueryLog
  return (proofs, entries, readLog)

/-- A record game win: some listed record has an unexplained opening, an incomplete-prefix query
escape or an authenticated witness win, at the logged hash and challenge answers. -/
def Win (result : List (Indexed.Proof family) × List (Commit.Digest × ByteArray) ×
    QueryLog (JointWitnessOracle.Spec family)) : Prop :=
  ∃ proof ∈ result.1,
    Indexed.Aware (logHash family result.2.2) family result.2.1 (logTable family result.2.2) proof ∨
      Indexed.WitnessBad (logHash family result.2.2) family result.2.1 (logTable family result.2.2) proof

section Logs
variable (table : (query : ByteArray ⊕ JointWitnessOracle.Key family) → (JointWitnessOracle.Spec family).Range query)

omit [DecidableEq (JointWitnessOracle.Key family)] in
/-- Reading keys logs each key with its answer. -/
theorem queryKeys_log (keys : List (JointWitnessOracle.Key family)) :
    tableQueryLog (queryKeys family keys) table = keys.map fun key => ⟨.inr key, table (.inr key)⟩ := by
  induction keys with
  | nil => rfl
  | cons key rest ih =>
      rw [queryKeys]
      simp only [tableQueryLog_query_bind, ih, List.map_cons]

omit [DecidableEq (JointWitnessOracle.Key family)] in
/-- Reading inputs logs each input with its answer. -/
theorem queryInputs_log (inputs : List ByteArray) :
    tableQueryLog (queryInputs family inputs) table = inputs.map fun input => ⟨.inl input, table (.inl input)⟩ := by
  induction inputs with
  | nil => rfl
  | cons input rest ih =>
      rw [queryInputs]
      simp only [OracleReads.hashQ, tableQueryLog_query_bind, ih, List.map_cons]

omit [DecidableEq (JointWitnessOracle.Key family)] in
/-- Every listed path climb belongs to the paths' log. -/
theorem pathsQ_log (paths : List Commit.Path) (path : Commit.Path) (member : path ∈ paths) :
    ∀ entry ∈ tableQueryLog (OracleReads.pathQ path) table, entry ∈ tableQueryLog (pathsQ family paths) table := by
  intro entry entryMember
  induction paths with
  | nil => cases member
  | cons head rest ih =>
      rw [pathsQ, tableQueryLog_bind]
      rcases List.mem_cons.mp member with rfl | member
      · exact List.mem_append_left _ entryMember
      · exact List.mem_append_right _ (ih member)

omit [DecidableEq (JointWitnessOracle.Key family)] in
/-- Every listed tree's expansion reads and the climbs of its expanded paths belong to the trees' log. -/
theorem treesQ_log (trees : List TreeOpening) (tree : TreeOpening) (member : tree ∈ trees) :
    (∀ entry ∈ tableQueryLog (OracleReads.expandQ tree.height tree.rowWords tree.leafWords tree.opening.queries
      tree.opening.batch) table, entry ∈ tableQueryLog (treesQ family trees) table) ∧
    ∀ root paths, evalWithAnswerFn (QueryImpl.ofFn table) (OracleReads.expandQ tree.height tree.rowWords
      tree.leafWords tree.opening.queries tree.opening.batch) = some (root, paths) →
      ∀ path ∈ paths, ∀ entry ∈ tableQueryLog (OracleReads.pathQ path) table,
        entry ∈ tableQueryLog (treesQ family trees) table := by
  induction trees with
  | nil => cases member
  | cons head rest ih =>
      rw [treesQ, tableQueryLog_bind]
      rcases List.mem_cons.mp member with rfl | member
      · rw [treeQ, tableQueryLog_bind]
        refine ⟨fun entry entryMember => List.mem_append_left _ (List.mem_append_left _ entryMember), ?_⟩
        intro root paths expanded path pathMember entry entryMember
        apply List.mem_append_left
        apply List.mem_append_right
        rw [expanded]
        exact pathsQ_log family table paths path pathMember entry entryMember
      · obtain ⟨expansion, climbs⟩ := ih member
        exact ⟨fun entry entryMember => List.mem_append_right _ (expansion entry entryMember),
          fun root paths expanded path pathMember entry entryMember => List.mem_append_right _
            (climbs root paths expanded path pathMember entry entryMember)⟩

omit [DecidableEq (JointWitnessOracle.Key family)] in
/-- Every listed record's tree reads and predicted-operation reads belong to the hash reads' log. -/
theorem hashReads_log (entries : List (Commit.Digest × ByteArray)) (empty : Commit.Digest)
    (proofs : List (Indexed.Proof family)) (proof : Indexed.Proof family) (member : proof ∈ proofs) :
    (∀ entry ∈ tableQueryLog (treesQ family (recordTrees family proof)) table,
      entry ∈ tableQueryLog (hashReads family entries empty proofs) table) ∧
    ∀ input ∈ extractionInputs family empty entries proof,
      (⟨.inl input, table (.inl input)⟩ : (query : ByteArray ⊕ JointWitnessOracle.Key family) ×
        (JointWitnessOracle.Spec family).Range query) ∈
        tableQueryLog (hashReads family entries empty proofs) table := by
  induction proofs with
  | nil => cases member
  | cons head rest ih =>
      rw [hashReads, tableQueryLog_bind, tableQueryLog_bind]
      rcases List.mem_cons.mp member with rfl | member
      · refine ⟨fun entry entryMember => List.mem_append_left _ entryMember, fun input inputMember => ?_⟩
        apply List.mem_append_right
        apply List.mem_append_left
        rw [queryInputs_log]
        exact List.mem_map.mpr ⟨input, inputMember, rfl⟩
      · obtain ⟨trees, inputs⟩ := ih member
        exact ⟨fun entry entryMember => List.mem_append_right _ (List.mem_append_right _ (trees entry entryMember)),
          fun input inputMember => List.mem_append_right _ (List.mem_append_right _ (inputs input inputMember))⟩

omit [DecidableEq (JointWitnessOracle.Key family)] in
/-- The record reads log every record's keys, then the empty-leaf digest, then the hash reads. -/
theorem recordsReads_log (entries : List (Commit.Digest × ByteArray)) (proofs : List (Indexed.Proof family)) :
    tableQueryLog (recordsReads family entries proofs) table =
      (proofs.flatMap (recordKeys family)).map (fun key => ⟨.inr key, table (.inr key)⟩) ++
        ⟨.inl (Commit.leafBytes []), table (.inl (Commit.leafBytes []))⟩ ::
          tableQueryLog (hashReads family entries (table (.inl (Commit.leafBytes []))) proofs) table := by
  rw [recordsReads, tableQueryLog_bind, queryKeys_log]
  simp only [OracleReads.hashQ, tableQueryLog_query_bind]

/-- Replaying the record game returns the adversary's records, its log's entries and the game reads. -/
theorem experiment_eval (A : OracleComp (JointWitnessOracle.Spec family) (List (Indexed.Proof family))) :
    evalWithAnswerFn (QueryImpl.ofFn table) (experiment family A) =
      (evalWithAnswerFn (QueryImpl.ofFn table) A,
        MerkleTrace.logEntries (freshen (tableQueryLog A table) []),
        tableQueryLog (recordsReads family (MerkleTrace.logEntries (freshen (tableQueryLog A table) []))
          (evalWithAnswerFn (QueryImpl.ofFn table) A)) table) := by
  simp only [experiment, evalWithAnswerFn_bind, eval_withQueryLog, evalWithAnswerFn_pure]

/-- The record game's log is the adversary's log followed by the game reads. -/
theorem experiment_log (A : OracleComp (JointWitnessOracle.Spec family) (List (Indexed.Proof family))) :
    tableQueryLog (experiment family A) table =
      tableQueryLog A table ++ tableQueryLog (recordsReads family
        (MerkleTrace.logEntries (freshen (tableQueryLog A table) [])) (evalWithAnswerFn (QueryImpl.ofFn table) A))
        table := by
  simp only [experiment, tableQueryLog_bind, tableLog_withQueryLog, eval_withQueryLog, tableQueryLog_pure,
    List.append_nil]

end Logs

section Unexplained
variable (table : (query : ByteArray ⊕ JointWitnessOracle.Key family) → (JointWitnessOracle.Spec family).Range query)

omit [DecidableEq (JointWitnessOracle.Key family)] in
/-- The table's own raw-byte answers agree with every actual execution log. -/
theorem table_agrees {α : Type} (program : OracleComp (JointWitnessOracle.Spec family) α) :
    OracleReads.HashAgrees (fun input => table (.inl input)) (tableQueryLog program table) := by
  intro input value member
  exact tableLog_agrees program table _ member

omit [DecidableEq (JointWitnessOracle.Key family)] in
/-- A coin-selected position of a record names a commitment of the record and a valid position of
its tree. -/
theorem position_tree (proof : Indexed.Proof family) (slot : ℕ) (v : MixedMerkleTree.Knowledge.Position)
    (member : (slot, v) ∈ Indexed.positions family (fun _ : PUnit => proof) PUnit.unit) :
    Indexed.treeAt family (fun _ : PUnit => proof) slot PUnit.unit ∈ recordTrees family proof ∧
      v.Valid (Indexed.treeAt family (fun _ : PUnit => proof) slot PUnit.unit).height 0 (fun _ => false) := by
  rw [← Indexed.mem_positionList] at member
  simp only [Indexed.positionList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    Prod.mk.injEq] at member
  obtain ⟨index, u, uMember, rfl, rfl⟩ := member
  have shapes := trees_shapes (family.params proof.1) ⟨PUnit.unit, proof.2⟩
  have lengths := congrArg List.length shapes
  simp only [List.length_map] at lengths
  have bound : index.val < (trees (family.params proof.1) ⟨PUnit.unit, proof.2⟩).length := by
    rw [lengths]; exact index.isLt
  have treeEq : Indexed.treeAt family (fun _ : PUnit => proof) index.val PUnit.unit =
      (trees (family.params proof.1) ⟨PUnit.unit, proof.2⟩)[index.val] := by
    simp only [Indexed.treeAt, List.getElem?_eq_getElem bound, Option.getD_some]
  have height : (Indexed.treeAt family (fun _ : PUnit => proof) index.val PUnit.unit).height =
      ((treeShapes (family.params proof.1).schedule (family.params proof.1).semanticRowWords)[index]).1 := by
    have shape := List.getElem_of_eq shapes (by rw [List.length_map]; exact bound)
    rw [List.getElem_map] at shape
    rw [treeEq]
    exact congrArg Prod.fst shape
  refine ⟨by rw [treeEq]; exact List.getElem_mem bound, ?_⟩
  rw [height]
  exact (MixedMerkleTree.Knowledge.mem_positions _ 0 (fun _ => false) u).mp
    ((Indexed.mem_rootPositions _ u).mp uMember)

/-- On a nonexceptional record-game trace, no record has an unexplained opening at the oracle's
answers: every operation a verifying opening reveals was hashed by the adversary under a bound root,
so the dictionary of its log predicts it. -/
theorem unexplained_false (A : OracleComp (JointWitnessOracle.Spec family) (List (Indexed.Proof family)))
    (good : ¬ Bad (MerkleTrace.references (JointWitnessOracle.roots family))
      (freshen (tableQueryLog (experiment family A) table) []))
    (proof : Indexed.Proof family) (member : proof ∈ evalWithAnswerFn (QueryImpl.ofFn table) A) :
    ¬ Indexed.Unexplained (fun input => table (.inl input)) family
      (MerkleTrace.logEntries (freshen (tableQueryLog A table) [])) proof := by
  classical
  let hash := fun input => table (.inl input)
  let entries := MerkleTrace.logEntries (freshen (tableQueryLog A table) [])
  let proofs := evalWithAnswerFn (QueryImpl.ofFn table) A
  let keysLog := (proofs.flatMap (recordKeys family)).map
    (fun key => (⟨.inr key, table (.inr key)⟩ : (query : ByteArray ⊕ JointWitnessOracle.Key family) ×
      (JointWitnessOracle.Spec family).Range query))
  let hashLog := ⟨.inl (Commit.leafBytes []), table (.inl (Commit.leafBytes []))⟩ ::
    tableQueryLog (hashReads family entries (table (.inl (Commit.leafBytes []))) proofs) table
  have fullLog : tableQueryLog (experiment family A) table = tableQueryLog A table ++ (keysLog ++ hashLog) := by
    rw [experiment_log, recordsReads_log]
  rintro ⟨⟨slot, v⟩, positionMember, q, qMember, -, different⟩
  obtain ⟨treeMember, valid⟩ := position_tree family proof slot v positionMember
  set tree := Indexed.treeAt family (fun _ : PUnit => proof) slot PUnit.unit with treeDef
  rw [Indexed.nodeAdversary] at qMember
  simp only [MixedMerkleTree.Knowledge.revealedOps, List.mem_flatMap, List.mem_filter,
    decide_eq_true_eq] at qMember
  obtain ⟨o, ⟨openingMember, verified⟩, opMember⟩ := qMember
  rw [← treeDef] at opMember verified
  -- The opening is an expanded path of the record's tree.
  have expandEq := OracleReads.expandQ_eq hash table tree.height tree.rowWords tree.leafWords
    tree.opening.queries tree.opening.batch (table_agrees family table _)
  change o ∈ (Commit.mixedAdversary hash tree.height tree.rowWords tree.leafWords
    (fun _ => (tree.root, tree.opening.queries, tree.opening.batch)) PUnit.unit).2 at openingMember
  simp only [Commit.mixedAdversary] at openingMember
  rw [expandEq] at openingMember
  cases expanded : evalWithAnswerFn (QueryImpl.ofFn table) (OracleReads.expandQ tree.height tree.rowWords
      tree.leafWords tree.opening.queries tree.opening.batch) with
  | none => rw [expanded] at openingMember; cases openingMember
  | some result =>
    obtain ⟨digest, paths⟩ := result
    rw [expanded] at openingMember
    obtain ⟨path, pathMember, rfl⟩ := List.mem_map.mp openingMember
    -- The revealed operation is the opening's operation at the position.
    have onPath : path.toMixed.index >>> (tree.height - v.depth) = v.index := by
      by_contra off
      simp only [MixedMerkleTree.Knowledge.Opening.ops, off, ↓reduceIte, List.not_mem_nil] at opMember
    rw [path.toMixed.ops_eq_singleton _ _ [] _ 0 (fun _ => false) _ verified v valid onPath,
      List.mem_singleton] at opMember
    subst opMember
    -- Every operation of the opening's path is in the final log.
    have climbed : ∀ entry ∈ tableQueryLog (OracleReads.pathQ path) table,
        entry ∈ tableQueryLog (experiment family A) table := by
      intro entry entryMember
      rw [fullLog]
      apply List.mem_append_right
      apply List.mem_append_right
      apply List.mem_cons_of_mem
      exact (hashReads_log family table entries _ proofs proof member).1 entry
        ((treesQ_log family table (recordTrees family proof) tree treeMember).2 digest paths expanded path
          pathMember entry entryMember)
    have leafValid : (MixedMerkleTree.Knowledge.Position.mk tree.height path.index .leaf).Valid tree.height 0
        (fun _ => false) := ⟨Nat.zero_le _, le_rfl, verified.2.2.1, rfl⟩
    have queried : ∀ u ∈ MixedMerkleTree.Knowledge.extractionPathPositions 0 (fun _ => false)
        ⟨tree.height, path.index, .leaf⟩,
        Bcs.cacheOf (freshen (tableQueryLog (experiment family A) table) [])
          (.inl (Commit.operationBytes (path.toMixed.opAt (Commit.leafWith hash) (Commit.pairWith hash) []
            tree.height 0 u))) =
          some (table (.inl (Commit.operationBytes (path.toMixed.opAt (Commit.leafWith hash) (Commit.pairWith hash) []
            tree.height 0 u)))) := by
      intro u uMember
      obtain ⟨uValid, uIndex⟩ := path.toMixed.extractionPath_valid tree.height 0 (fun _ => false) _ leafValid
        (by simp only [Commit.Path.toMixed, Nat.sub_self, Nat.shiftRight_zero]) u uMember
      have length : path.siblings.length = tree.height := by
        simpa only [Commit.Path.toMixed, Nat.sub_zero] using verified.2.2.2.1
      exact freshen_tableLog_known (experiment family A) table _
        (climbed _ (OracleReads.pathQ_ops table path tree.height length u uValid uIndex))
    -- Split the final log at the end of the challenge reads.
    obtain ⟨keysFresh, keysEq, keysMember⟩ := freshen_prepends keysLog (freshen (tableQueryLog A table) [])
    obtain ⟨later, laterEq, -⟩ := freshen_prepends hashLog (freshen keysLog (freshen (tableQueryLog A table) []))
    have split : freshen (tableQueryLog (experiment family A) table) [] =
        later ++ (keysFresh ++ freshen (tableQueryLog A table) []) := by
      rw [fullLog, ← List.append_assoc, freshen_append, freshen_append, laterEq, keysEq]
    have coherent := freshen_agrees table (tableQueryLog (experiment family A) table) []
      (tableLog_agrees _ table) (fun _ h => nomatch h)
    rw [split] at coherent good queried
    -- The record's root is bound by one of its challenge keys.
    obtain ⟨pre, preMember, rooted⟩ := (presentation (family.params proof.1)).trees_root_protected
      (presentation_guarded (family.params proof.1)) proof.2.1 proof.2.2 0 tree treeMember
    let key : JointWitnessOracle.Key family := ⟨proof.1, pre⟩
    have keyLogged : (⟨.inr key, table (.inr key)⟩ : (query : ByteArray ⊕ JointWitnessOracle.Key family) ×
        (JointWitnessOracle.Spec family).Range query) ∈ keysLog :=
      List.mem_map.mpr ⟨key, List.mem_flatMap.mpr ⟨proof, member, List.mem_map.mpr ⟨pre, preMember, rfl⟩⟩, rfl⟩
    have keyCached : Bcs.cacheOf (keysFresh ++ freshen (tableQueryLog A table) []) (.inr key) ≠ none := by
      rw [← keysEq]
      exact freshen_records_key keysLog _ _ keyLogged
    have retained := JointWitnessOracle.roots_protected family _ key keyCached tree.root rooted
    -- Recover every path operation from the adversary's log and compare with the dictionary.
    have recovered := MerkleTrace.checkedPath_recover (JointWitnessOracle.roots family) table
      (keysFresh ++ freshen (tableQueryLog A table) []) later coherent good tree.height tree.root retained
      (fun u => path.toMixed.opAt (Commit.leafWith hash) (Commit.pairWith hash) [] tree.height 0 u)
      ⟨tree.height, path.index, .leaf⟩
      (OracleReads.verifies_checkPositionPath _ _ [] tree.height tree.root path.toMixed verified) queried
      v (by
        apply List.mem_append_left
        exact OracleReads.mem_leafAncestors tree.height path.index _ v valid rfl onPath) valid
    have challengesOnly : ∀ entry ∈ keysFresh, entry.1.isRight = true := by
      intro entry entryMember
      obtain ⟨key, -, rfl⟩ := List.mem_map.mp (keysMember entry entryMember)
      rfl
    rw [MerkleTrace.recover_challenges _ keysFresh challengesOnly] at recovered
    exact different (Indexed.recover_prediction hash family proof _ slot v valid _ recovered).symm

end Unexplained

omit [DecidableEq (JointWitnessOracle.Key family)] in
/-- Node targets read the hash only through the empty-leaf digest. -/
theorem target_congr (hash other : ByteArray → Commit.Digest)
    (empty : hash (Commit.leafBytes []) = other (Commit.leafBytes []))
    (entries : List (Commit.Digest × ByteArray)) (proof : Indexed.Proof family) (slot : ℕ)
    (v : MixedMerkleTree.Knowledge.Position) :
    (Indexed.nodeAdversary hash family (fun _ : PUnit => proof) (Indexed.dictionaryExtractor entries) slot v
      PUnit.unit).1 =
    (Indexed.nodeAdversary other family (fun _ : PUnit => proof) (Indexed.dictionaryExtractor entries) slot v
      PUnit.unit).1 := by
  rw [Indexed.nodeAdversary, Indexed.nodeAdversary]
  cases v.parent 0 (fun _ => false) with
  | none =>
      dsimp only
      rw [show Commit.leafWith hash [] = Commit.leafWith other [] from empty]
      rfl
  | some pair =>
      obtain ⟨parent, right⟩ := pair
      dsimp only
      have parentEq := prediction_congr family hash other empty entries proof slot parent
      unfold prediction at parentEq
      rw [parentEq, show Commit.leafWith hash [] = Commit.leafWith other [] from empty]


omit [DecidableEq (JointWitnessOracle.Key family)] in
/-- Decoded messages read the leaf images only at the path's commitment occurrences. -/
theorem _root_.LeanVmSecurity.Compiled.Presentation.messages_congr {original : Protocol}
    (presentation : Presentation original)
    (path : (compile Commit.Digest presentation.coin).tree.ExecutionPath) (openings : Openings)
    (leaves other : ℕ → ℕ → Option (List K)) (slot : ℕ)
    (agree : ∀ j < (presentation.trees path openings slot).length, leaves (slot + j) = other (slot + j)) :
    presentation.messages path leaves slot = presentation.messages path other slot := by
  induction presentation generalizing slot with
  | refine wire projection ih => exact ih path slot agree
  | done => funext i; exact nomatch i
  | sender encode next ih => exact ih path.1 path.2 slot agree
  | reveal encode next ih => exact ih path.2 slot agree
  | merkle layout next ih =>
      funext i
      cases i with
      | inl i =>
          change layout.decode (leaves slot) = layout.decode (other slot)
          rw [show leaves slot = other slot by simpa only [Nat.add_zero] using agree 0 (Nat.zero_lt_succ _)]
      | inr i =>
          refine congrFun (ih path.2 (slot + 1) fun j bound => ?_) i
          simpa only [Nat.add_assoc, Nat.add_comm 1 j] using agree (j + 1) (Nat.succ_lt_succ bound)
  | announce encode valid next ih => exact ih path.1 path.2 slot agree
  | grind bits next ih => exact ih path.2 slot agree
  | challenge move shape draw next ih => exact ih path.2 slot agree

section Congruence
variable (table : (query : ByteArray ⊕ JointWitnessOracle.Key family) → (JointWitnessOracle.Spec family).Range query)

omit [DecidableEq (JointWitnessOracle.Key family)] in
/-- Every hash read of the listed records belongs to the game reads' log. -/
theorem hashReads_mem (entries : List (Commit.Digest × ByteArray)) (proofs : List (Indexed.Proof family)) :
    ∀ entry ∈ tableQueryLog (hashReads family entries (table (.inl (Commit.leafBytes []))) proofs) table,
      entry ∈ tableQueryLog (recordsReads family entries proofs) table := by
  intro entry member
  rw [recordsReads_log]
  exact List.mem_append_right _ (List.mem_cons_of_mem _ member)

omit [DecidableEq (JointWitnessOracle.Key family)] in
/-- The empty-leaf read belongs to the game reads' log. -/
theorem empty_mem (entries : List (Commit.Digest × ByteArray)) (proofs : List (Indexed.Proof family)) :
    (⟨.inl (Commit.leafBytes []), table (.inl (Commit.leafBytes []))⟩ :
      (query : ByteArray ⊕ JointWitnessOracle.Key family) × (JointWitnessOracle.Spec family).Range query) ∈
      tableQueryLog (recordsReads family entries proofs) table := by
  rw [recordsReads_log]
  exact List.mem_append_right _ List.mem_cons_self

/-- An unexplained opening at the logged answers is an unexplained opening at the oracle's answers. -/
theorem unexplained_table (entries : List (Commit.Digest × ByteArray)) (proofs : List (Indexed.Proof family))
    (proof : Indexed.Proof family) (member : proof ∈ proofs)
    (unexplained : Indexed.Unexplained (logHash family (tableQueryLog (recordsReads family entries proofs) table))
      family entries proof) :
    Indexed.Unexplained (fun input => table (.inl input)) family entries proof := by
  classical
  let hash := logHash family (tableQueryLog (recordsReads family entries proofs) table)
  let tableHash := fun input => table (.inl input)
  have agree : ∀ part : QueryLog (JointWitnessOracle.Spec family),
      (∀ entry ∈ part,
        entry ∈ tableQueryLog (hashReads family entries (table (.inl (Commit.leafBytes []))) proofs) table) →
      OracleReads.HashAgrees hash part := fun part contained =>
    logHash_agrees family (recordsReads family entries proofs) table part
      (fun entry entryMember => hashReads_mem family table entries proofs entry (contained entry entryMember))
  have emptyAgree : hash (Commit.leafBytes []) = tableHash (Commit.leafBytes []) :=
    logHash_eq family (recordsReads family entries proofs) table _ (empty_mem family table entries proofs)
  obtain ⟨⟨slot, v⟩, positionMember, q, qMember, answerEq, different⟩ := unexplained
  obtain ⟨treeMember, valid⟩ := position_tree family proof slot v positionMember
  set tree := Indexed.treeAt family (fun _ : PUnit => proof) slot PUnit.unit with treeDef
  have treeReads := treesQ_log family table (recordTrees family proof) tree treeMember
  have hashedTrees := (hashReads_log family table entries (table (.inl (Commit.leafBytes []))) proofs proof member).1
  have expandAgree := agree _ (fun entry entryMember => hashedTrees entry (treeReads.1 entry entryMember))
  have expandHash := OracleReads.expandQ_eq hash table tree.height tree.rowWords tree.leafWords
    tree.opening.queries tree.opening.batch expandAgree
  have expandTable := OracleReads.expandQ_eq tableHash table tree.height tree.rowWords tree.leafWords
    tree.opening.queries tree.opening.batch (table_agrees family table _)
  have revealed := qMember
  rw [Indexed.nodeAdversary] at revealed
  simp only [MixedMerkleTree.Knowledge.revealedOps, List.mem_flatMap, List.mem_filter,
    decide_eq_true_eq] at revealed
  obtain ⟨o, ⟨openingMember, verified⟩, opMember⟩ := revealed
  rw [← treeDef] at opMember verified
  change o ∈ (Commit.mixedAdversary hash tree.height tree.rowWords tree.leafWords
    (fun _ => (tree.root, tree.opening.queries, tree.opening.batch)) PUnit.unit).2 at openingMember
  simp only [Commit.mixedAdversary] at openingMember
  rw [expandHash] at openingMember
  cases expanded : evalWithAnswerFn (QueryImpl.ofFn table) (OracleReads.expandQ tree.height tree.rowWords
      tree.leafWords tree.opening.queries tree.opening.batch) with
  | none => rw [expanded] at openingMember; cases openingMember
  | some result =>
    obtain ⟨digest, paths⟩ := result
    rw [expanded] at openingMember
    obtain ⟨path, pathMember, rfl⟩ := List.mem_map.mp openingMember
    have pathAgree := agree _ (fun entry entryMember => hashedTrees entry
      (treeReads.2 digest paths expanded path pathMember entry entryMember))
    have length : path.siblings.length = tree.height := by
      simpa only [Commit.Path.toMixed, Nat.sub_zero] using verified.2.2.2.1
    have digestEq : path.digest hash = path.digest tableHash :=
      (OracleReads.pathQ_eq hash table path pathAgree).trans
        (OracleReads.pathQ_eq tableHash table path (table_agrees family table _)).symm
    have verifiedTable : path.toMixed.Verifies (Commit.leafWith tableHash) (Commit.pairWith tableHash)
        tree.height 0 (fun _ => false) [tree.root] := by
      obtain ⟨v1, v2, v3, v4, v5, v6⟩ := verified
      exact ⟨v1, v2, v3, v4, v5, v6.trans (congrArg some digestEq)⟩
    have onPath : path.toMixed.index >>> (tree.height - v.depth) = v.index := by
      by_contra off
      simp only [MixedMerkleTree.Knowledge.Opening.ops, off, ↓reduceIte, List.not_mem_nil] at opMember
    rw [path.toMixed.ops_eq_singleton _ _ [] _ 0 (fun _ => false) _ verified v valid onPath,
      List.mem_singleton] at opMember
    have opEq : q = path.toMixed.opAt (Commit.leafWith tableHash) (Commit.pairWith tableHash) [] tree.height 0 v :=
      opMember.trans (OracleReads.pathQ_opAt hash table path pathAgree tree.height length v valid)
    have leafValid : (MixedMerkleTree.Knowledge.Position.mk tree.height path.index .leaf).Valid tree.height 0
        (fun _ => false) := ⟨Nat.zero_le _, le_rfl, verified.2.2.1, rfl⟩
    have opLogged := OracleReads.pathQ_ops table path tree.height length v valid onPath
    have answerAgree : hash (Commit.operationBytes q) = tableHash (Commit.operationBytes q) := by
      rw [opEq]
      exact pathAgree _ _ opLogged
    refine ⟨⟨slot, v⟩, positionMember, q, ?_, ?_, ?_⟩
    · rw [Indexed.nodeAdversary]
      simp only [MixedMerkleTree.Knowledge.revealedOps, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
      refine ⟨path.toMixed, ⟨?_, verifiedTable⟩, ?_⟩
      · change path.toMixed ∈ (Commit.mixedAdversary tableHash tree.height tree.rowWords tree.leafWords
          (fun _ => (tree.root, tree.opening.queries, tree.opening.batch)) PUnit.unit).2
        simp only [Commit.mixedAdversary]
        rw [expandTable, expanded]
        exact List.mem_map.mpr ⟨path, pathMember, rfl⟩
      · rw [path.toMixed.ops_eq_singleton _ _ [] _ 0 (fun _ => false) _ verifiedTable v valid onPath,
          List.mem_singleton]
        exact opEq
    · rw [← target_congr family hash tableHash emptyAgree entries proof slot v]
      refine Eq.trans ?_ answerEq
      unfold Commit.answerWith
      rw [Commit.answer_eq_hash_operationBytes, Commit.answer_eq_hash_operationBytes]
      exact answerAgree.symm
    · have predictionEq := prediction_congr family hash tableHash emptyAgree entries proof slot v
      unfold prediction at predictionEq
      rw [← predictionEq]
      exact different

/-- At a record commitment, the extracted leaf image at the logged answers is the image at the oracle's
answers. -/
theorem leaves_table (entries : List (Commit.Digest × ByteArray)) (proofs : List (Indexed.Proof family))
    (proof : Indexed.Proof family) (member : proof ∈ proofs) (slot : ℕ)
    (bound : slot < (recordTrees family proof).length) :
    Indexed.leaves (logHash family (tableQueryLog (recordsReads family entries proofs) table)) family
      (fun _ : PUnit => proof) (Indexed.dictionaryExtractor entries) PUnit.unit slot =
    Indexed.leaves (fun input => table (.inl input)) family
      (fun _ : PUnit => proof) (Indexed.dictionaryExtractor entries) PUnit.unit slot := by
  classical
  let hash := logHash family (tableQueryLog (recordsReads family entries proofs) table)
  let tableHash := fun input => table (.inl input)
  have emptyAgree : hash (Commit.leafBytes []) = tableHash (Commit.leafBytes []) :=
    logHash_eq family (recordsReads family entries proofs) table _ (empty_mem family table entries proofs)
  have predictions : (fun v => Indexed.dictionaryExtractor entries v
      (Indexed.nodeAdversary hash family (fun _ : PUnit => proof) (Indexed.dictionaryExtractor entries) slot v)
      PUnit.unit) = fun v => prediction family tableHash entries proof slot v := by
    funext v
    exact prediction_congr family hash tableHash emptyAgree entries proof slot v
  funext index
  unfold Indexed.leaves
  dsimp only
  rw [predictions]
  have tablePredictions : (fun v => Indexed.dictionaryExtractor entries v
      (Indexed.nodeAdversary tableHash family (fun _ : PUnit => proof) (Indexed.dictionaryExtractor entries) slot v)
      PUnit.unit) = fun v => prediction family tableHash entries proof slot v := rfl
  rw [tablePredictions, Indexed.merkleAdversary_cap, Indexed.merkleAdversary_cap]
  by_cases inRange : index < 2 ^ (Indexed.treeAt family (fun _ : PUnit => proof) slot PUnit.unit).height
  · have check := OracleAuthentication.pathCheck_congr hash tableHash
      (Indexed.treeAt family (fun _ : PUnit => proof) slot PUnit.unit).height
      (Indexed.treeAt family (fun _ : PUnit => proof) slot PUnit.unit).root
      (fun v => prediction family tableHash entries proof slot v)
      ⟨(Indexed.treeAt family (fun _ : PUnit => proof) slot PUnit.unit).height, index, .leaf⟩ emptyAgree (by
        intro u uMember
        have leafValid : (MixedMerkleTree.Knowledge.Position.mk
            (Indexed.treeAt family (fun _ : PUnit => proof) slot PUnit.unit).height index .leaf).Valid
            (Indexed.treeAt family (fun _ : PUnit => proof) slot PUnit.unit).height 0 (fun _ => false) :=
          ⟨Nat.zero_le _, le_rfl, inRange, rfl⟩
        obtain ⟨uValid, -⟩ := (MixedMerkleTree.Knowledge.Opening.mk index ([] : List K) (fun _ => none)
          ([] : List Commit.Digest)).extractionPath_valid _ 0 (fun _ => false) _ leafValid
          (by simp only [Nat.sub_self, Nat.shiftRight_zero]) u uMember
        have read := (hashReads_log family table entries (table (.inl (Commit.leafBytes []))) proofs proof member).2
          (Commit.operationBytes (prediction family (fun _ => table (.inl (Commit.leafBytes []))) entries proof slot u))
          (List.mem_flatMap.mpr ⟨slot, List.mem_range.mpr bound, List.mem_map.mpr ⟨u,
            (Indexed.mem_rootPositions _ u).mpr
              ((MixedMerkleTree.Knowledge.mem_positions _ 0 (fun _ => false) u).mpr uValid),
            rfl⟩⟩)
        have sameOp : prediction family (fun _ => table (.inl (Commit.leafBytes []))) entries proof slot u =
            prediction family tableHash entries proof slot u :=
          prediction_congr family (fun _ => table (.inl (Commit.leafBytes []))) tableHash rfl entries proof slot u
        rw [sameOp] at read
        exact logHash_eq family (recordsReads family entries proofs) table _
          (hashReads_mem family table entries proofs _ read))
    simp only [inRange, ↓reduceIte]
    rw [check]
    have pointwise := prediction_congr family hash tableHash emptyAgree entries proof slot
      ⟨(Indexed.treeAt family (fun _ : PUnit => proof) slot PUnit.unit).height, index, .leaf⟩
    unfold prediction at pointwise
    rw [pointwise]
  · simp only [inRange, ↓reduceIte]

/-- The record's extracted messages at the logged answers are its messages at the oracle's answers. -/
theorem messages_table (entries : List (Commit.Digest × ByteArray)) (proofs : List (Indexed.Proof family))
    (proof : Indexed.Proof family) (member : proof ∈ proofs) :
    Indexed.messages (logHash family (tableQueryLog (recordsReads family entries proofs) table)) family
      (fun _ : PUnit => proof) (Indexed.dictionaryExtractor entries) PUnit.unit =
    Indexed.messages (fun input => table (.inl input)) family
      (fun _ : PUnit => proof) (Indexed.dictionaryExtractor entries) PUnit.unit := by
  unfold Indexed.messages
  apply Presentation.messages_congr _ _ proof.2.2
  intro j bound
  simp only [Nat.zero_add]
  exact leaves_table family table entries proofs proof member j bound

/-- A record's path key is read with its table answer. -/
theorem logTable_key (entries : List (Commit.Digest × ByteArray)) (proofs : List (Indexed.Proof family))
    (proof : Indexed.Proof family) (member : proof ∈ proofs)
    (pre : Prefix PUnit (compiledCoin Commit.Digest (Indexed.coin family proof.1)))
    (preMember : pre ∈ prefixKeys (compiledCoin Commit.Digest (Indexed.coin family proof.1))
      (CorrelationIntractable.erasePath _ proof.2.1)) :
    logTable family (tableQueryLog (recordsReads family entries proofs) table) ⟨proof.1, pre⟩ =
      (table (.inr ⟨proof.1, pre⟩)).1 := by
  apply logTable_eq family (recordsReads family entries proofs) table
  rw [recordsReads_log]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨proof.1, pre⟩,
    List.mem_flatMap.mpr ⟨proof, member, List.mem_map.mpr ⟨pre, preMember, rfl⟩⟩, rfl⟩)

/-- A witness-game win at the logged answers is a witness-game win at the oracle's answers. -/
theorem witnessBad_table (entries : List (Commit.Digest × ByteArray)) (proofs : List (Indexed.Proof family))
    (proof : Indexed.Proof family) (member : proof ∈ proofs)
    (win : Indexed.WitnessBad (logHash family (tableQueryLog (recordsReads family entries proofs) table))
      family entries (logTable family (tableQueryLog (recordsReads family entries proofs) table)) proof) :
    Indexed.WitnessBad (fun input => table (.inl input)) family entries (fun key => (table (.inr key)).1) proof := by
  classical
  obtain ⟨rank, bound, win⟩ := win
  refine ⟨rank, bound, ?_⟩
  unfold Indexed.witnessAdversary reductionAdversary at win ⊢
  dsimp only [Indexed.toProof] at win ⊢
  rw [messages_table family table entries proofs proof member] at win
  cases selected : selectedPrefix (Indexed.coin family proof.1) proof.2.1
      (Indexed.messages (fun input => table (.inl input)) family (fun _ : PUnit => proof)
        (Indexed.dictionaryExtractor entries) PUnit.unit) rank with
  | none => rw [selected] at win; cases win
  | some result =>
    obtain ⟨pre, words⟩ := result
    rw [selected] at win
    simp only [Option.map_some, Indexed.checkWith, Bool.and_eq_true] at win ⊢
    obtain ⟨⟨⟨admitted, consistent⟩, -⟩, check⟩ := win
    have key := PathKeys.selectedPrefix_key _ _ _ rank ⟨pre, words⟩ selected
    have keyMember : pre ∈ prefixKeys (compiledCoin Commit.Digest (Indexed.coin family proof.1))
        (CorrelationIntractable.erasePath _ proof.2.1) := List.mem_of_getElem? key
    refine ⟨⟨⟨admitted, ?_⟩, ?_⟩, ?_⟩
    · rw [← consistent]
      apply WitnessRandomOracle.prefixConsistent_congr
      intro ancestor ancestorMember
      exact (logTable_key family table entries proofs proof member ancestor
        (PathKeys.strictAncestors_mem _ _ pre keyMember ancestor ancestorMember)).symm
    · exact Indexed.messages_authenticate _ family (fun _ : PUnit => proof) (Indexed.dictionaryExtractor entries)
        PUnit.unit rank ⟨pre, words⟩ selected
    · rw [← logTable_key family table entries proofs proof member pre keyMember]
      exact check

/-- An incomplete-prefix query escape at the logged answers is one at the oracle's answers. -/
theorem incompleteQuery_table (entries : List (Commit.Digest × ByteArray)) (proofs : List (Indexed.Proof family))
    (proof : Indexed.Proof family) (member : proof ∈ proofs)
    (escape : Indexed.IncompleteQuery (logHash family (tableQueryLog (recordsReads family entries proofs) table))
      family entries (logTable family (tableQueryLog (recordsReads family entries proofs) table)) proof) :
    Indexed.IncompleteQuery (fun input => table (.inl input)) family entries (fun key => (table (.inr key)).1) proof := by
  classical
  obtain ⟨rank, bound, query⟩ := escape
  refine ⟨rank, bound, ?_⟩
  unfold Indexed.QueryBad QueryEscape at query ⊢
  dsimp only [Indexed.toProof] at query ⊢
  rw [messages_table family table entries proofs proof member] at query
  obtain ⟨⟨selected, found, isQuery, incomplete⟩, escaped⟩ := query
  refine ⟨⟨selected, found, isQuery, incomplete⟩, ?_⟩
  have key := PathKeys.selectedPrefix_key _ _ _ rank selected found
  have keyMember : selected.1 ∈ prefixKeys (compiledCoin Commit.Digest (Indexed.coin family proof.1))
      (CorrelationIntractable.erasePath _ proof.2.1) := List.mem_of_getElem? key
  exact (escapeAt_congr _ _ _ _ _ _ rank selected.1 key
    (fun ancestor ancestorMember => logTable_key family table entries proofs proof member ancestor
      (PathKeys.strictAncestors_mem _ _ selected.1 keyMember ancestor ancestorMember))
    (logTable_key family table entries proofs proof member selected.1 keyMember)).mp escaped

/-- Verification at the logged answers is verification at the oracle's answers. -/
theorem verify_table (entries : List (Commit.Digest × ByteArray)) (proofs : List (Indexed.Proof family))
    (proof : Indexed.Proof family) (member : proof ∈ proofs) (bytecode : ByteArray) :
    Indexed.verify (logHash family (tableQueryLog (recordsReads family entries proofs) table)) family
      (logTable family (tableQueryLog (recordsReads family entries proofs) table)) bytecode proof ↔
    Indexed.verify (fun input => table (.inl input)) family (fun key => (table (.inr key)).1) bytecode proof := by
  unfold Indexed.verify StandardBcs.verify Indexed.accept
  apply and_congr
  · exact PathKeys.consistent_congr _ _ _ _
      (fun pre preMember => logTable_key family table entries proofs proof member pre preMember)
  · apply accept_congr
    intro tree treeMember
    unfold ExpandsAgree
    rw [OracleReads.expandQ_eq _ table tree.height tree.rowWords tree.leafWords tree.opening.queries
        tree.opening.batch (logHash_agrees family (recordsReads family entries proofs) table _
          (fun entry entryMember => hashReads_mem family table entries proofs _
            ((hashReads_log family table entries _ proofs proof member).1 entry
              ((treesQ_log family table _ tree treeMember).1 entry entryMember)))),
      OracleReads.expandQ_eq _ table tree.height tree.rowWords tree.leafWords tree.opening.queries
        tree.opening.batch (table_agrees family table _)]

/-- The extracted stack at the logged answers is the extracted stack at the oracle's answers. -/
theorem compositeExtractor_table (entries : List (Commit.Digest × ByteArray)) (proofs : List (Indexed.Proof family))
    (proof : Indexed.Proof family) (member : proof ∈ proofs) :
    Indexed.compositeExtractor (logHash family (tableQueryLog (recordsReads family entries proofs) table)) family
      (fun _ : PUnit => proof) (Indexed.dictionaryExtractor entries) PUnit.unit =
    Indexed.compositeExtractor (fun input => table (.inl input)) family
      (fun _ : PUnit => proof) (Indexed.dictionaryExtractor entries) PUnit.unit := by
  unfold Indexed.compositeExtractor
  rw [messages_table family table entries proofs proof member]

end Congruence

omit [DecidableEq (JointWitnessOracle.Key family)] in
/-- Every leaf-path position of a root-only tree is one of its positions. -/
theorem leafPath_rootPositions (height index : ℕ) (inRange : index < 2 ^ height)
    (u : MixedMerkleTree.Knowledge.Position)
    (member : u ∈ MixedMerkleTree.Knowledge.extractionPathPositions 0 (fun _ => false) ⟨height, index, .leaf⟩) :
    u ∈ Indexed.rootPositions height := by
  have leafValid : (MixedMerkleTree.Knowledge.Position.mk height index .leaf).Valid height 0 (fun _ => false) :=
    ⟨Nat.zero_le _, le_rfl, inRange, rfl⟩
  obtain ⟨uValid, -⟩ := (MixedMerkleTree.Knowledge.Opening.mk index ([] : List K) (fun _ => none)
    ([] : List Commit.Digest)).extractionPath_valid height 0 (fun _ => false) _ leafValid
    (by simp only [Nat.sub_self, Nat.shiftRight_zero]) u member
  exact (Indexed.mem_rootPositions _ u).mpr
    ((MixedMerkleTree.Knowledge.mem_positions _ 0 (fun _ => false) u).mpr uValid)

omit [DecidableEq (JointWitnessOracle.Key family)] in
/-- Every hash input the root checker reads in a selected prefix's authentication is the empty leaf or an
operation at a position of one of the path's commitments. -/
theorem _root_.LeanVmSecurity.Compiled.Presentation.selected_authenticationInputs (hash : ByteArray → Commit.Digest)
    {original : Protocol} (presentation : Presentation original)
    (path : (compile Commit.Digest presentation.coin).tree.ExecutionPath) (openings : Openings)
    (messages : ExtractedMessages presentation.coin path)
    (ops : ℕ → MixedMerkleTree.Knowledge.Position → MixedMerkleTree.Knowledge.Op (List K) Commit.Digest)
    (slot rank : ℕ)
    (selected : (pre : Prefix PUnit (compiledCoin Commit.Digest presentation.coin)) ×
      PrefixMessages presentation.coin pre)
    (found : selectedPrefix presentation.coin path messages rank = some selected) :
    ∀ input ∈ presentation.authenticationInputs selected.1 (presentation.prefixAuthentication hash selected.1 ops slot),
      input = Commit.leafBytes [] ∨ ∃ j tree, (presentation.trees path openings slot)[j]? = some tree ∧
        ∃ u ∈ Indexed.rootPositions tree.height, input = Commit.operationBytes (ops (slot + j) u) := by
  induction presentation generalizing slot rank with
  | refine wire projection ih => exact ih path messages slot rank selected found
  | done => cases found
  | sender encode next ih =>
      change (selectedPrefix (next path.1).coin path.2 messages rank).map
          (fun x => ⟨⟨path.1, x.1⟩, x.2⟩) = some selected at found
      obtain ⟨⟨pre, words⟩, inner, rfl⟩ := Option.map_eq_some_iff.mp found
      exact ih path.1 path.2 messages slot rank ⟨pre, words⟩ inner
  | reveal encode next ih =>
      change (selectedPrefix next.coin path.2 messages rank).map
        (fun x => ⟨⟨path.1, x.1⟩, x.2⟩) = some selected at found
      obtain ⟨⟨pre, words⟩, inner, rfl⟩ := Option.map_eq_some_iff.mp found
      exact ih path.2 messages slot rank ⟨pre, words⟩ inner
  | merkle layout next ih =>
      change (selectedPrefix next.coin path.2 (fun i => messages (.inr i)) rank).map
        (fun x => ⟨⟨path.1, x.1⟩, messages (.inl ()), x.2⟩) = some selected at found
      obtain ⟨⟨pre, words⟩, inner, rfl⟩ := Option.map_eq_some_iff.mp found
      intro input member
      change input ∈ OracleAuthentication.rootInputs layout.height
          (Commit.rootAuthentication hash layout.height path.1 (ops slot)) ++
        next.authenticationInputs pre (next.prefixAuthentication hash pre ops (slot + 1)) at member
      rcases List.mem_append.mp member with member | member
      · simp only [OracleAuthentication.rootInputs, List.mem_cons, List.mem_flatMap] at member
        rcases member with equal | ⟨index, -, indexMember⟩
        · exact Or.inl equal
        · split at indexMember
          · cases indexMember
          · obtain ⟨u, uMember, rfl⟩ := List.mem_map.mp indexMember
            exact Or.inr ⟨0, _, rfl, u, leafPath_rootPositions layout.height index.val index.isLt u uMember, rfl⟩
      · rcases ih path.2 (fun i => messages (.inr i)) (slot + 1) rank ⟨pre, words⟩ inner input member with
          equal | ⟨j, tree, treeAt, u, uMember, equal⟩
        · exact Or.inl equal
        · exact Or.inr ⟨j + 1, tree, treeAt, u, uMember, by rw [equal, Nat.add_assoc, Nat.add_comm 1 j]⟩
  | announce encode valid next ih =>
      change (selectedPrefix (next path.1).coin path.2 messages rank).map
          (fun x => ⟨⟨path.1, x.1⟩, x.2⟩) = some selected at found
      obtain ⟨⟨pre, words⟩, inner, rfl⟩ := Option.map_eq_some_iff.mp found
      exact ih path.1 path.2 messages slot rank ⟨pre, words⟩ inner
  | grind bits next ih =>
      change (selectedPrefix next.coin path.2 messages rank).map
        (fun x => ⟨⟨path.1, x.1⟩, x.2⟩) = some selected at found
      obtain ⟨⟨pre, words⟩, inner, rfl⟩ := Option.map_eq_some_iff.mp found
      exact ih path.2 messages slot rank ⟨pre, words⟩ inner
  | challenge move shape draw next ih =>
      cases rank with
      | zero =>
          change some ⟨Sum.inl PUnit.unit, PUnit.unit⟩ = some selected at found
          cases Option.some.inj found
          intro input member
          cases member
      | succ rank =>
          change (selectedPrefix next.coin path.2 messages rank).map
            (fun x => ⟨Sum.inr ⟨PUnit.unit, x.1⟩, path.1, x.2⟩) = some selected at found
          obtain ⟨⟨pre, words⟩, inner, rfl⟩ := Option.map_eq_some_iff.mp found
          exact ih path.2 messages slot rank ⟨pre, words⟩ inner

section Frozen
variable (table : (query : ByteArray ⊕ JointWitnessOracle.Key family) → (JointWitnessOracle.Spec family).Range query)

/-- Every game read of the record game belongs to its execution log. -/
theorem reads_mem (A : OracleComp (JointWitnessOracle.Spec family) (List (Indexed.Proof family)))
    (entry : (query : ByteArray ⊕ JointWitnessOracle.Key family) × (JointWitnessOracle.Spec family).Range query)
    (member : entry ∈ tableQueryLog (recordsReads family (MerkleTrace.logEntries (freshen (tableQueryLog A table) []))
      (evalWithAnswerFn (QueryImpl.ofFn table) A)) table) :
    entry ∈ tableQueryLog (experiment family A) table := by
  rw [experiment_log]
  exact List.mem_append_right _ member

/-- On a nonexceptional record-game trace, a record's authenticated witness win at the oracle's answers
is a bad event at a queried key on the prefix frozen before its first query. -/
theorem witness_frozenBad (A : OracleComp (JointWitnessOracle.Spec family) (List (Indexed.Proof family)))
    (good : ¬ Bad (MerkleTrace.references (JointWitnessOracle.roots family))
      (freshen (tableQueryLog (experiment family A) table) []))
    (proof : Indexed.Proof family) (member : proof ∈ evalWithAnswerFn (QueryImpl.ofFn table) A)
    (win : Indexed.WitnessBad (fun input => table (.inl input)) family
      (MerkleTrace.logEntries (freshen (tableQueryLog A table) [])) (fun key => (table (.inr key)).1) proof) :
    ∃ key ∈ recordKeys family proof, ⟨.inr key, table (.inr key)⟩ ∈ tableQueryLog (experiment family A) table ∧
      JointWitnessOracle.FrozenBad family (experiment family A) key table := by
  classical
  let entries := MerkleTrace.logEntries (freshen (tableQueryLog A table) [])
  let proofs := evalWithAnswerFn (QueryImpl.ofFn table) A
  obtain ⟨rank, -, win⟩ := win
  unfold Indexed.witnessAdversary reductionAdversary at win
  dsimp only [Indexed.toProof] at win
  cases selected : selectedPrefix (Indexed.coin family proof.1) proof.2.1
      (Indexed.messages (fun input => table (.inl input)) family (fun _ : PUnit => proof)
        (Indexed.dictionaryExtractor entries) PUnit.unit) rank with
  | none => rw [selected] at win; cases win
  | some result =>
    obtain ⟨pre, words⟩ := result
    rw [selected] at win
    simp only [Option.map_some, Indexed.checkWith, Bool.and_eq_true] at win
    obtain ⟨⟨⟨admitted, consistent⟩, authenticated⟩, check⟩ := win
    let key : JointWitnessOracle.Key family := ⟨proof.1, pre⟩
    have keyMember : pre ∈ prefixKeys (compiledCoin Commit.Digest (Indexed.coin family proof.1))
        (CorrelationIntractable.erasePath _ proof.2.1) :=
      List.mem_of_getElem? (PathKeys.selectedPrefix_key _ _ _ rank ⟨pre, words⟩ selected)
    have target : ⟨.inr key, table (.inr key)⟩ ∈ tableQueryLog (experiment family A) table := by
      apply reads_mem family table A
      rw [recordsReads_log]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨key,
        List.mem_flatMap.mpr ⟨proof, member, List.mem_map.mpr ⟨pre, keyMember, rfl⟩⟩, rfl⟩)
    refine ⟨key, List.mem_map.mpr ⟨pre, keyMember, rfl⟩, target, ?_⟩
    let ops := Indexed.authenticationOperations (fun input => table (.inl input)) family (fun _ : PUnit => proof)
      (Indexed.dictionaryExtractor entries) PUnit.unit
    have related := composed_authenticated_first_snapshot (JointWitnessOracle.roots family) (experiment family A)
      table key target good (family.params proof.1) pre words
      ((presentation (family.params proof.1)).prefixAuthentication (fun input => table (.inl input)) pre ops 0)
      (fun _ member => member) (fun pre => (table (.inr ⟨proof.1, pre⟩)).1)
      (fun pre => (Indexed.witnessRefinement family).toWitnessCIRelation.challengeEq ⟨proof.1, pre⟩)
      consistent (by rw [OracleAuthentication.checkPrefix_eq]; exact authenticated) (by
        intro entry entryMember
        simp only [OracleAuthentication.checkPrefix, tableQueryLog_bind, tableQueryLog_pure, List.append_nil,
          OracleAuthentication.readHashes_log] at entryMember
        obtain ⟨input, inputMember, rfl⟩ := List.mem_map.mp entryMember
        apply reads_mem family table A
        rcases (presentation (family.params proof.1)).selected_authenticationInputs _ proof.2.1 proof.2.2 _ ops 0 rank
            ⟨pre, words⟩ selected input inputMember with equal | ⟨j, tree, treeAt, u, uMember, equal⟩
        · subst equal
          exact empty_mem family table entries proofs
        · subst equal
          have bound : j < (recordTrees family proof).length := (List.getElem?_eq_some_iff.mp treeAt).1
          have treeEq : Indexed.treeAt family (fun _ : PUnit => proof) j PUnit.unit = tree := by
            simp only [Indexed.treeAt]
            change (trees (family.params proof.1) ⟨PUnit.unit, proof.2⟩)[j]?.getD _ = tree
            rw [show (trees (family.params proof.1) ⟨PUnit.unit, proof.2⟩)[j]? = some tree from treeAt]
            rfl
          have read := (hashReads_log family table entries (table (.inl (Commit.leafBytes []))) proofs proof member).2
            (Commit.operationBytes (prediction family (fun _ => table (.inl (Commit.leafBytes []))) entries proof j u))
            (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr bound, List.mem_map.mpr ⟨u, by rw [treeEq]; exact uMember,
              rfl⟩⟩)
          have sameOp : prediction family (fun _ => table (.inl (Commit.leafBytes []))) entries proof j u =
              ops (0 + j) u := by
            rw [Nat.zero_add]
            exact prediction_congr family _ (fun input => table (.inl input)) rfl entries proof j u
          rw [sameOp] at read
          exact hashReads_mem family table entries proofs _ read)
    exact (Indexed.witnessRefinement family).toWitnessCIRelation.monotone key words
      (JointWitnessOracle.frozenWords family (experiment family A) table key) related
      (fun query => by
        have query' : (Indexed.witnessRefinement family).isQuery ⟨proof.1, pre⟩ = true := query
        simpa only [query', Bool.not_true, Bool.false_or] using admitted)
      (table (.inr key)).1
      (((Indexed.witnessRefinement family).toWitnessCIRelation.check_iff _ _ _).mp check)

omit [DecidableEq (JointWitnessOracle.Key family)] in
/-- The path check reads the operations only on the checked path. -/
theorem checkPositionPath_ops_congr (hash : ByteArray → Commit.Digest) (height : ℕ) (root : Commit.Digest)
    (ops other : MixedMerkleTree.Knowledge.Position → MixedMerkleTree.Knowledge.Op (List K) Commit.Digest)
    (v : MixedMerkleTree.Knowledge.Position)
    (agree : ∀ u ∈ MixedMerkleTree.Knowledge.extractionPathPositions 0 (fun _ => false) v, ops u = other u) :
    MixedMerkleTree.Knowledge.checkPositionPath (Commit.leafWith hash) (Commit.pairWith hash) [] height 0
      (fun _ => false) [root] ops v =
    MixedMerkleTree.Knowledge.checkPositionPath (Commit.leafWith hash) (Commit.pairWith hash) [] height 0
      (fun _ => false) [root] other v := by
  unfold MixedMerkleTree.Knowledge.checkPositionPath
  congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  apply forall₂_congr
  intro u member
  rw [agree u member]
  cases edge : u.parent 0 (fun _ => false) with
  | none => exact Iff.rfl
  | some pair =>
      obtain ⟨parent, right⟩ := pair
      dsimp only
      simp only [agree parent (MixedMerkleTree.Knowledge.extractionPath_parent_mem 0 (fun _ => false) v u parent member
        right edge)]

omit [DecidableEq (JointWitnessOracle.Key family)] in
/-- Wherever a log recovers a leaf below a record's root, the dictionary predicts the recovered operation at
every position of the leaf's path. -/
theorem prediction_recovered (hash : ByteArray → Commit.Digest) (log : QueryLog (JointWitnessOracle.Spec family))
    (proof : Indexed.Proof family) (slot index : ℕ)
    (inRange : index < 2 ^ (Indexed.treeAt family (fun _ : PUnit => proof) slot PUnit.unit).height)
    (op : MixedMerkleTree.Knowledge.Op (List K) Commit.Digest)
    (recovered : MerkleTrace.recover log (Indexed.treeAt family (fun _ : PUnit => proof) slot PUnit.unit).root
      ⟨(Indexed.treeAt family (fun _ : PUnit => proof) slot PUnit.unit).height, index, .leaf⟩ = some op) :
    ∀ u ∈ MixedMerkleTree.Knowledge.extractionPathPositions 0 (fun _ => false)
        ⟨(Indexed.treeAt family (fun _ : PUnit => proof) slot PUnit.unit).height, index, .leaf⟩,
      prediction family hash (MerkleTrace.logEntries log) proof slot u =
        (MerkleTrace.recover log (Indexed.treeAt family (fun _ : PUnit => proof) slot PUnit.unit).root u).getD
          (.inl []) := by
  set tree := Indexed.treeAt family (fun _ : PUnit => proof) slot PUnit.unit with treeDef
  have leafValid : (MixedMerkleTree.Knowledge.Position.mk tree.height index .leaf).Valid tree.height 0
      (fun _ => false) := ⟨Nat.zero_le _, le_rfl, inRange, rfl⟩
  intro u member
  obtain ⟨uValid, -⟩ := (MixedMerkleTree.Knowledge.Opening.mk index ([] : List K) (fun _ => none)
    ([] : List Commit.Digest)).extractionPath_valid tree.height 0 (fun _ => false) _ leafValid
    (by simp only [Nat.sub_self, Nat.shiftRight_zero]) u member
  have onChain : u ∈ (MixedMerkleTree.Knowledge.Position.mk tree.height index .leaf) ::
      (MixedMerkleTree.Knowledge.Position.mk tree.height index .leaf).ancestors 0 (fun _ => false) := by
    simp only [MixedMerkleTree.Knowledge.extractionPathPositions, List.mem_append, List.mem_filterMap] at member
    rcases member with member | ⟨w, -, equal⟩
    · exact member
    · split at equal
      · cases Option.some.inj equal
        exact absurd uValid.2.2.2.2 Bool.false_ne_true
      · cases equal
  obtain ⟨uOp, uRecovered⟩ := MerkleTrace.recover_ancestors log tree.root _ op recovered u onChain
  rw [uRecovered, Option.getD_some]
  exact Indexed.recover_prediction hash family proof log slot u uValid uOp uRecovered

/-- On a nonexceptional record-game trace, a record's extracted leaf image at the oracle's answers is
the leaf mask recovered from the final log below the commitment's root. -/
theorem leaves_snapshot (A : OracleComp (JointWitnessOracle.Spec family) (List (Indexed.Proof family)))
    (good : ¬ Bad (MerkleTrace.references (JointWitnessOracle.roots family))
      (freshen (tableQueryLog (experiment family A) table) []))
    (proof : Indexed.Proof family) (member : proof ∈ evalWithAnswerFn (QueryImpl.ofFn table) A)
    (slot : ℕ) (bound : slot < (recordTrees family proof).length) :
    Indexed.leaves (fun input => table (.inl input)) family (fun _ : PUnit => proof)
      (Indexed.dictionaryExtractor (MerkleTrace.logEntries (freshen (tableQueryLog A table) []))) PUnit.unit slot =
    leafMaskNat (MerkleTrace.snapshotMask (freshen (tableQueryLog (experiment family A) table) [])
      (Indexed.treeAt family (fun _ : PUnit => proof) slot PUnit.unit).height
      (Indexed.treeAt family (fun _ : PUnit => proof) slot PUnit.unit).root) := by
  classical
  let hash : ByteArray → Commit.Digest := fun input => table (.inl input)
  let adversaryLog := freshen (tableQueryLog A table) []
  let entries := MerkleTrace.logEntries adversaryLog
  let proofs := evalWithAnswerFn (QueryImpl.ofFn table) A
  let keysLog := (proofs.flatMap (recordKeys family)).map
    (fun key => (⟨.inr key, table (.inr key)⟩ : (query : ByteArray ⊕ JointWitnessOracle.Key family) ×
      (JointWitnessOracle.Spec family).Range query))
  let hashLog := ⟨.inl (Commit.leafBytes []), table (.inl (Commit.leafBytes []))⟩ ::
    tableQueryLog (hashReads family entries (table (.inl (Commit.leafBytes []))) proofs) table
  have fullLog : tableQueryLog (experiment family A) table = tableQueryLog A table ++ (keysLog ++ hashLog) := by
    rw [experiment_log, recordsReads_log]
  set tree := Indexed.treeAt family (fun _ : PUnit => proof) slot PUnit.unit with treeDef
  have treeMember : tree ∈ recordTrees family proof := by
    rw [treeDef]
    simp only [Indexed.treeAt]
    simp only [recordTrees] at bound ⊢
    rw [List.getElem?_eq_getElem bound, Option.getD_some]
    exact List.getElem_mem bound
  obtain ⟨keysFresh, keysEq, keysMember⟩ := freshen_prepends keysLog adversaryLog
  obtain ⟨later, laterEq, -⟩ := freshen_prepends hashLog (freshen keysLog adversaryLog)
  have split : freshen (tableQueryLog (experiment family A) table) [] = later ++ (keysFresh ++ adversaryLog) := by
    rw [fullLog, ← List.append_assoc, freshen_append, freshen_append, laterEq, keysEq]
  have coherentFull := freshen_agrees table (tableQueryLog (experiment family A) table) []
    (tableLog_agrees _ table) (fun _ h => nomatch h)
  have coherentAdversary : ∀ entry ∈ adversaryLog, table entry.1 = entry.2 := by
    intro entry entryMember
    apply coherentFull
    rw [split]
    exact List.mem_append_right _ (List.mem_append_right _ entryMember)
  obtain ⟨pre, preMember, rooted⟩ := (presentation (family.params proof.1)).trees_root_protected
    (presentation_guarded (family.params proof.1)) proof.2.1 proof.2.2 0 tree treeMember
  let key : JointWitnessOracle.Key family := ⟨proof.1, pre⟩
  have keyLogged : (⟨.inr key, table (.inr key)⟩ : (query : ByteArray ⊕ JointWitnessOracle.Key family) ×
      (JointWitnessOracle.Spec family).Range query) ∈ keysLog :=
    List.mem_map.mpr ⟨key, List.mem_flatMap.mpr ⟨proof, member, List.mem_map.mpr ⟨pre, preMember, rfl⟩⟩, rfl⟩
  have keyCached : Bcs.cacheOf (keysFresh ++ adversaryLog) (.inr key) ≠ none := by
    rw [← keysEq]
    exact freshen_records_key keysLog _ _ keyLogged
  have retained := JointWitnessOracle.roots_protected family _ key keyCached tree.root rooted
  have goodSplit := good
  rw [split] at goodSplit
  have challengesOnly : ∀ entry ∈ keysFresh, entry.1.isRight = true := by
    intro entry entryMember
    obtain ⟨key, -, rfl⟩ := List.mem_map.mp (keysMember entry entryMember)
    rfl
  have recoverEq : ∀ u, MerkleTrace.recover (freshen (tableQueryLog (experiment family A) table) []) tree.root u =
      MerkleTrace.recover adversaryLog tree.root u := by
    intro u
    rw [split, MerkleTrace.recover_append (JointWitnessOracle.roots family) _ later goodSplit tree.root retained u,
      MerkleTrace.recover_challenges _ keysFresh challengesOnly]
  funext index
  unfold Indexed.leaves leafMaskNat
  dsimp only
  rw [← treeDef]
  by_cases inRange : index < 2 ^ tree.height
  · simp only [inRange, ↓reduceIte, dite_true, MerkleTrace.snapshotMask, Indexed.merkleAdversary_cap]
    change (if MixedMerkleTree.Knowledge.checkPositionPath (Commit.leafWith hash) (Commit.pairWith hash) []
        tree.height 0 (fun _ => false) [tree.root] (prediction family hash entries proof slot)
        ⟨tree.height, index, .leaf⟩ = true then
        some (MixedMerkleTree.Knowledge.opPayload [] (prediction family hash entries proof slot
          ⟨tree.height, index, .leaf⟩)) else none) =
      (MerkleTrace.recover (freshen (tableQueryLog (experiment family A) table) []) tree.root
        ⟨tree.height, index, .leaf⟩).map (MixedMerkleTree.Knowledge.opPayload [])
    rw [recoverEq]
    have leafValid : (MixedMerkleTree.Knowledge.Position.mk tree.height index .leaf).Valid tree.height 0
        (fun _ => false) := ⟨Nat.zero_le _, le_rfl, inRange, rfl⟩
    cases recovered : MerkleTrace.recover adversaryLog tree.root ⟨tree.height, index, .leaf⟩ with
    | some op =>
        have checked := MerkleTrace.recover_checkPositionPath table adversaryLog coherentAdversary tree.height index
          inRange tree.root op recovered
        rw [← checkPositionPath_ops_congr hash tree.height tree.root _ _ _
          (prediction_recovered family hash adversaryLog proof slot index inRange op recovered)] at checked
        rw [ite_eq_left checked, Option.map_some]
        exact congrArg (fun op => some (MixedMerkleTree.Knowledge.opPayload [] op))
          (Indexed.recover_prediction hash family proof adversaryLog slot _ leafValid op recovered)
    | none =>
        rw [Option.map_none, ite_eq_right_iff]
        intro checked
        have queried : ∀ u ∈ MixedMerkleTree.Knowledge.extractionPathPositions 0 (fun _ => false)
            ⟨tree.height, index, .leaf⟩,
            Bcs.cacheOf (later ++ (keysFresh ++ adversaryLog))
              (.inl (Commit.operationBytes (prediction family hash entries proof slot u))) =
              some (table (.inl (Commit.operationBytes (prediction family hash entries proof slot u)))) := by
          intro u uMember
          have read := (hashReads_log family table entries (table (.inl (Commit.leafBytes []))) proofs proof member).2
            (Commit.operationBytes
              (prediction family (fun _ => table (.inl (Commit.leafBytes []))) entries proof slot u))
            (List.mem_flatMap.mpr ⟨slot, List.mem_range.mpr bound, List.mem_map.mpr ⟨u,
              leafPath_rootPositions tree.height index inRange u uMember, rfl⟩⟩)
          rw [← prediction_congr family hash (fun _ => table (.inl (Commit.leafBytes []))) rfl entries proof slot u]
            at read
          rw [← split]
          exact freshen_tableLog_known (experiment family A) table _
            (reads_mem family table A _ (hashReads_mem family table entries proofs _ read))
        have coherent : Agrees table (later ++ (keysFresh ++ adversaryLog)) := split ▸ coherentFull
        have found := MerkleTrace.checkedPath_recover (JointWitnessOracle.roots family) table
          (keysFresh ++ adversaryLog) later coherent goodSplit tree.height tree.root retained
          (prediction family hash entries proof slot) ⟨tree.height, index, .leaf⟩ checked queried
          ⟨tree.height, index, .leaf⟩ (List.mem_append_left _ List.mem_cons_self) leafValid
        rw [MerkleTrace.recover_challenges _ keysFresh challengesOnly, recovered] at found
        cases found
  · simp only [inRange, ↓reduceIte, dite_false]

omit [DecidableEq (JointWitnessOracle.Key family)] in
/-- A prefix selected from messages decoded from snapshot leaf masks, with table-consistent challenges, is
the snapshot reconstruction of its key. -/
theorem _root_.LeanVmSecurity.Compiled.Presentation.selected_snapshot {Key : Type} {Response : Key → Type}
    (log : QueryLog (MerkleTrace.Spec Response)) (openings : Openings) (leaves : ℕ → ℕ → Option (List K))
    {original : Protocol} (presentation : Presentation original)
    (path : (compile Commit.Digest presentation.coin).tree.ExecutionPath) (slot : ℕ)
    (masks : ∀ j tree, (presentation.trees path openings slot)[j]? = some tree →
      leaves (slot + j) = leafMaskNat (MerkleTrace.snapshotMask log tree.height tree.root))
    (rank : ℕ) (selected : (pre : Prefix PUnit (compiledCoin Commit.Digest presentation.coin)) ×
      PrefixMessages presentation.coin pre)
    (found : selectedPrefix presentation.coin path (presentation.messages path leaves slot) rank = some selected)
    (challenges : PrefixTable PUnit (compiledCoin Commit.Digest presentation.coin))
    (equality : (q : Prefix PUnit (compiledCoin Commit.Digest presentation.coin)) → DecidableEq q.Challenge)
    (consistent : prefixConsistent presentation.coin selected.1 selected.2 challenges equality = true) :
    selected.2 = presentation.snapshotMessages log selected.1 challenges := by
  induction presentation generalizing slot rank with
  | refine wire projection ih => exact ih path slot masks rank selected found challenges equality consistent
  | done => cases found
  | sender encode next ih =>
      obtain ⟨⟨pre, words⟩, inner, rfl⟩ := Option.map_eq_some_iff.mp found
      exact ih path.1 path.2 slot masks rank ⟨pre, words⟩ inner _ _ consistent
  | reveal encode next ih =>
      obtain ⟨⟨pre, words⟩, inner, rfl⟩ := Option.map_eq_some_iff.mp found
      exact ih path.2 slot masks rank ⟨pre, words⟩ inner _ _ consistent
  | merkle layout next ih =>
      obtain ⟨⟨pre, words⟩, inner, rfl⟩ := Option.map_eq_some_iff.mp found
      refine Prod.ext ?_ (ih path.2 (slot + 1) (fun j tree member => ?_) rank ⟨pre, words⟩ inner _ _ consistent)
      · show layout.decode (leaves slot) =
          layout.decode (leafMaskNat (MerkleTrace.snapshotMask log layout.height path.1))
        rw [← Nat.add_zero slot, masks 0 _ rfl]
      · rw [Nat.add_assoc, Nat.add_comm 1 j]
        exact masks (j + 1) tree member
  | announce encode valid next ih =>
      obtain ⟨⟨pre, words⟩, inner, rfl⟩ := Option.map_eq_some_iff.mp found
      exact ih path.1 path.2 slot masks rank ⟨pre, words⟩ inner _ _ consistent
  | grind bits next ih =>
      obtain ⟨⟨pre, words⟩, inner, rfl⟩ := Option.map_eq_some_iff.mp found
      exact ih path.2 slot masks rank ⟨pre, words⟩ inner _ _ consistent
  | challenge move shape draw next ih =>
      cases rank with
      | zero =>
          cases Option.some.inj found
          rfl
      | succ rank =>
          obtain ⟨⟨pre, words⟩, inner, rfl⟩ := Option.map_eq_some_iff.mp found
          obtain ⟨equal, rest⟩ := Bool.and_eq_true_iff.mp consistent
          exact Prod.ext (@of_decide_eq_true _ (equality (.inl PUnit.unit) _ _) equal)
            (ih path.2 slot masks rank ⟨pre, words⟩ inner _ _ rest)

/-- On a nonexceptional record-game trace, a record's incomplete-prefix query escape at the oracle's
answers is a bad event at a queried key on the prefix frozen before its first query. -/
theorem query_frozenBad (A : OracleComp (JointWitnessOracle.Spec family) (List (Indexed.Proof family)))
    (good : ¬ Bad (MerkleTrace.references (JointWitnessOracle.roots family))
      (freshen (tableQueryLog (experiment family A) table) []))
    (proof : Indexed.Proof family) (member : proof ∈ evalWithAnswerFn (QueryImpl.ofFn table) A)
    (win : Indexed.IncompleteQuery (fun input => table (.inl input)) family
      (MerkleTrace.logEntries (freshen (tableQueryLog A table) [])) (fun key => (table (.inr key)).1) proof) :
    ∃ key ∈ recordKeys family proof, ⟨.inr key, table (.inr key)⟩ ∈ tableQueryLog (experiment family A) table ∧
      JointWitnessOracle.FrozenBad family (experiment family A) key table := by
  classical
  let entries := MerkleTrace.logEntries (freshen (tableQueryLog A table) [])
  let proofs := evalWithAnswerFn (QueryImpl.ofFn table) A
  let full := freshen (tableQueryLog (experiment family A) table) []
  obtain ⟨rank, -, ⟨selected, found, -⟩, escape⟩ := win
  let relation := (Indexed.witnessRefinement family).toWitnessCIRelation
  have bad := (Indexed.witnessRefinement family).escape_subset _ _ _ _ rank selected found escape
  have consistent := prefixConsistent_of_escape _ _ _ _ _
    (fun pre => relation.challengeEq ⟨proof.1, pre⟩) rank selected found escape
  let key : JointWitnessOracle.Key family := ⟨proof.1, selected.1⟩
  have keyMember : selected.1 ∈ prefixKeys (compiledCoin Commit.Digest (Indexed.coin family proof.1))
      (CorrelationIntractable.erasePath _ proof.2.1) :=
    List.mem_of_getElem? (PathKeys.selectedPrefix_key _ _ _ rank selected found)
  have target : ⟨.inr key, table (.inr key)⟩ ∈ tableQueryLog (experiment family A) table := by
    apply reads_mem family table A
    rw [recordsReads_log]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨key,
      List.mem_flatMap.mpr ⟨proof, member, List.mem_map.mpr ⟨selected.1, keyMember, rfl⟩⟩, rfl⟩)
  refine ⟨key, List.mem_map.mpr ⟨selected.1, keyMember, rfl⟩, target, ?_⟩
  -- The selected words are the snapshot reconstruction from the final log.
  have snapshot := (presentation (family.params proof.1)).selected_snapshot full proof.2.2
    (Indexed.leaves (fun input => table (.inl input)) family (fun _ : PUnit => proof)
      (Indexed.dictionaryExtractor entries) PUnit.unit) proof.2.1 0 (by
      intro j tree treeAt
      have bound : j < (recordTrees family proof).length := (List.getElem?_eq_some_iff.mp treeAt).1
      have treeEq : Indexed.treeAt family (fun _ : PUnit => proof) j PUnit.unit = tree := by
        simp only [Indexed.treeAt]
        change (trees (family.params proof.1) ⟨PUnit.unit, proof.2⟩)[j]?.getD _ = tree
        rw [show (trees (family.params proof.1) ⟨PUnit.unit, proof.2⟩)[j]? = some tree from treeAt]
        rfl
      rw [Nat.zero_add, leaves_snapshot family table A good proof member j bound, treeEq])
    rank selected found _ _ consistent
  -- The final log's snapshot is the snapshot frozen before the key's first query.
  obtain ⟨later, split⟩ := ChallengeSnapshot.freshen_tableLog_split (experiment family A) table (.inr key) target
  have goodSplit := good
  rw [split] at goodSplit
  have frozen : (presentation (family.params proof.1)).snapshotMessages full selected.1
      (fun pre => (table (.inr ⟨proof.1, pre⟩)).1) =
        JointWitnessOracle.frozenWords family (experiment family A) table key := by
    unfold JointWitnessOracle.frozenWords
    rw [show full = _ from split,
      Presentation.snapshotMessages_append (JointWitnessOracle.roots family) _ later goodSplit
      _ _ _ (fun root rooted => MerkleTrace.challenge_root_protected _ _ key _ root rooted),
      Presentation.snapshotMessages_cons_challenge]
  unfold JointWitnessOracle.FrozenBad
  rw [← frozen]
  have selectedBad : relation.Bad key selected.2 (table (.inr key)).1 := bad
  rw [snapshot] at selectedBad
  exact selectedBad

/-- On a nonexceptional trace, a record-game win is a bad event at a queried key on the prefix frozen before
its first query. -/
theorem experiment_frozenBad (A : OracleComp (JointWitnessOracle.Spec family) (List (Indexed.Proof family)))
    (good : ¬ Bad (MerkleTrace.references (JointWitnessOracle.roots family))
      (freshen (tableQueryLog (experiment family A) table) []))
    (won : Win family (evalWithAnswerFn (QueryImpl.ofFn table) (experiment family A))) :
    ∃ key, ⟨.inr key, table (.inr key)⟩ ∈ tableQueryLog (experiment family A) table ∧
      JointWitnessOracle.FrozenBad family (experiment family A) key table := by
  rw [experiment_eval] at won
  obtain ⟨proof, member, (unexplained | escape) | witness⟩ := won
  · exact (unexplained_false family table A good proof member
      (unexplained_table family table _ _ proof member unexplained)).elim
  · obtain ⟨key, -, logged, bad⟩ :=
      query_frozenBad family table A good proof member (incompleteQuery_table family table _ _ proof member escape)
    exact ⟨key, logged, bad⟩
  · obtain ⟨key, -, logged, bad⟩ :=
      witness_frozenBad family table A good proof member (witnessBad_table family table _ _ proof member witness)
    exact ⟨key, logged, bad⟩

end Frozen

/-- Good-trace record-game wins are bounded by the summed key-dependent charges along each run. -/
theorem good_experiment_le_weighted (A : OracleComp (JointWitnessOracle.Spec family) (List (Indexed.Proof family)))
    (budget : ℝ≥0∞)
    (bounded : WorstCaseCostBound (experiment family A) ⟨JointWitnessOracle.queryError family⟩ budget) :
    Pr{let result ← (simulateQ randomOracle (experiment family A).withQueryLog).run' ∅}[
      Win family result.1 ∧
        ¬ Bad (MerkleTrace.references (JointWitnessOracle.roots family)) (freshen result.2 [])] ≤ budget := by
  classical
  apply prEvent_randomOracle_le_of_bad_queries_weighted (experiment family A).withQueryLog
    (JointWitnessOracle.queryError family) budget ((costBound_withQueryLog_iff _ _ _).mpr bounded) _
    (fun query table => match query with
      | .inl _ => False
      | .inr key => JointWitnessOracle.FrozenBad family (experiment family A) key table)
  · intro query table
    cases query with
    | inl input => exact (prEvent_eq_zero_of_forall_not _ _ (fun _ => id)).le
    | inr key => exact JointWitnessOracle.frozenBad_density family (experiment family A) key table
  · intro table event
    rw [eval_withQueryLog] at event
    obtain ⟨key, queried, bad⟩ := experiment_frozenBad family table A event.2 event.1
    refine ⟨⟨.inr key, table (.inr key)⟩, ?_, bad⟩
    rw [tableLog_withQueryLog]
    exact queried

/-- Some listed record is unaware or wins the witness game with probability at most the summed per-key
errors of the challenge calls plus the chronological hash-exception bound. -/
theorem experiment_le_weighted (A : OracleComp (JointWitnessOracle.Spec family) (List (Indexed.Proof family)))
    (queries : ℕ) (bounded : IsTotalQueryBound (experiment family A) queries)
    (rootCount : ℕ) (boundedRoots : ∀ key, (JointWitnessOracle.roots family key).length ≤ rootCount)
    (budget : ℝ≥0∞)
    (weighted : WorstCaseCostBound (experiment family A) ⟨JointWitnessOracle.queryError family⟩ budget) :
    Pr{let result ← (simulateQ randomOracle (experiment family A)).run' ∅}[Win family result] ≤
      budget + ((max 2 rootCount + 1) * queries * queries : ℕ) / (2 ^ 256 : ℝ≥0∞) := by
  classical
  let run := (simulateQ randomOracle (experiment family A).withQueryLog).run' ∅
  have projection : Prod.fst <$> run = (simulateQ randomOracle (experiment family A)).run' ∅ := by
    have eq := congrArg (fun computation => Prod.fst <$> computation) (randomOracle_fresh_log (experiment family A))
    simpa only [Functor.map_map, Function.comp_def, handler_output, Bcs.cacheOf_nil, run] using eq
  have split := prEvent_le_prEvent_add_prEvent_and_not run
    (fun result => Win family result.1)
    (fun result => Bad (MerkleTrace.references (JointWitnessOracle.roots family)) (freshen result.2 []))
  have exception := MerkleTrace.exception_probability_le (JointWitnessOracle.roots family) rootCount boundedRoots
    (experiment family A) queries bounded
  rw [← randomOracle_fresh_log] at exception
  have bound := split.trans (add_le_add (by simpa only [prEvent_map] using exception)
    (good_experiment_le_weighted family A budget weighted))
  rw [← projection, prEvent_map]
  exact bound.trans_eq (add_comm _ _)

/-- Accepted extraction failure at the logged answers: some listed proof verifies, and the extractor reading
the dictionary of the adversary's commitment-query log fails the input relation. -/
def Fails (bytecode : ByteArray) (result : List (Indexed.Proof family) × List (Commit.Digest × ByteArray) ×
    QueryLog (JointWitnessOracle.Spec family)) : Prop :=
  ∃ proof ∈ result.1,
    Indexed.verify (logHash family result.2.2) family (logTable family result.2.2) bytecode proof ∧
      ¬ (Compose.inputState (family.params proof.1)).holds
        (Indexed.compositeExtractor (logHash family result.2.2) family (fun _ : PUnit => proof)
          (Indexed.dictionaryExtractor result.2.1) PUnit.unit)

/-- Extraction failure of a record whose transcript and opening verify at the logged answers is an
unexplained opening, an incomplete-prefix query escape or a witness win, by the decomposition of the
headline. -/
theorem failure_win (result : List (Indexed.Proof family) × List (Commit.Digest × ByteArray) ×
    QueryLog (JointWitnessOracle.Spec family)) (proof : Indexed.Proof family)
    (failure : Indexed.openingVerify (logHash family result.2.2) family (logTable family result.2.2) proof ∧
      ¬ (Compose.inputState (family.params proof.1)).holds
        (Indexed.compositeExtractor (logHash family result.2.2) family (fun _ : PUnit => proof)
          (Indexed.dictionaryExtractor result.2.1) PUnit.unit)) :
    Indexed.Aware (logHash family result.2.2) family result.2.1 (logTable family result.2.2) proof ∨
      Indexed.WitnessBad (logHash family result.2.2) family result.2.1 (logTable family result.2.2) proof := by
  rcases Indexed.failure_witness_events (logHash family result.2.2) family (logTable family result.2.2)
      (fun _ : PUnit => proof) (Indexed.dictionaryExtractor result.2.1) PUnit.unit failure with
    node | witness | query
  · exact Or.inl (Or.inl node)
  · exact Or.inr witness
  · exact Or.inl (Or.inr query)

/-- Accepted extraction failure is an unexplained opening, an incomplete-prefix query escape or a witness
win, by the decomposition of the headline. -/
theorem fails_win (bytecode : ByteArray) (result : List (Indexed.Proof family) × List (Commit.Digest × ByteArray) ×
    QueryLog (JointWitnessOracle.Spec family)) (fails : Fails family bytecode result) : Win family result := by
  obtain ⟨proof, member, bad⟩ := fails
  exact ⟨proof, member, failure_win family result proof
    ⟨Indexed.verify_openingVerify _ family _ bytecode proof bad.1, bad.2⟩⟩

/-- On every run, accepted extraction failure at the logged answers is accepted extraction failure at the
oracle's answers: some listed proof verifies against the oracle while the extractor reading the dictionary
of the adversary's log fails the input relation. -/
theorem fails_table
    (table : (query : ByteArray ⊕ JointWitnessOracle.Key family) → (JointWitnessOracle.Spec family).Range query)
    (A : OracleComp (JointWitnessOracle.Spec family) (List (Indexed.Proof family))) (bytecode : ByteArray) :
    Fails family bytecode (evalWithAnswerFn (QueryImpl.ofFn table) (experiment family A)) ↔
      ∃ proof ∈ evalWithAnswerFn (QueryImpl.ofFn table) A,
        Indexed.verify (fun input => table (.inl input)) family (fun key => (table (.inr key)).1) bytecode proof ∧
          ¬ (Compose.inputState (family.params proof.1)).holds
            (Indexed.compositeExtractor (fun input => table (.inl input)) family (fun _ : PUnit => proof)
              (Indexed.dictionaryExtractor (MerkleTrace.logEntries (freshen (tableQueryLog A table) [])))
              PUnit.unit) := by
  rw [experiment_eval]
  apply exists_congr
  intro proof
  constructor
  · rintro ⟨member, verified, fails⟩
    exact ⟨member, (verify_table family table _ _ proof member bytecode).mp verified,
      by rwa [← compositeExtractor_table family table _ _ proof member]⟩
  · rintro ⟨member, verified, fails⟩
    exact ⟨member, (verify_table family table _ _ proof member bytecode).mpr verified,
      by rwa [compositeExtractor_table family table _ _ proof member]⟩

/-- Random-oracle knowledge soundness of one compiled proof: it verifies while the extractor reading the
dictionary of the adversary's own commitment-query log fails the input relation with probability at most
the summed per-key errors of the challenge calls plus the chronological hash-exception bound. -/
theorem knowledgeSoundness_le_weighted (bytecode : ByteArray)
    (A : OracleComp (JointWitnessOracle.Spec family) (Indexed.Proof family))
    (queries : ℕ) (bounded : IsTotalQueryBound (experiment family ((fun proof => [proof]) <$> A)) queries)
    (rootCount : ℕ) (boundedRoots : ∀ key, (JointWitnessOracle.roots family key).length ≤ rootCount)
    (budget : ℝ≥0∞) (weighted : WorstCaseCostBound (experiment family ((fun proof => [proof]) <$> A))
      ⟨JointWitnessOracle.queryError family⟩ budget) :
    Pr{let result ← (simulateQ randomOracle (experiment family ((fun proof => [proof]) <$> A))).run' ∅}[
      Fails family bytecode result] ≤
      budget + ((max 2 rootCount + 1) * queries * queries : ℕ) / (2 ^ 256 : ℝ≥0∞) :=
  (prEvent_mono _ _ _ (fun result fails => fails_win family bytecode result fails)).trans
    (experiment_le_weighted family _ queries bounded rootCount boundedRoots budget weighted)

/-- Some listed record is unaware with probability at most the record-game bound. -/
theorem aware_le_weighted (A : OracleComp (JointWitnessOracle.Spec family) (List (Indexed.Proof family)))
    (queries : ℕ) (bounded : IsTotalQueryBound (experiment family A) queries)
    (rootCount : ℕ) (boundedRoots : ∀ key, (JointWitnessOracle.roots family key).length ≤ rootCount)
    (budget : ℝ≥0∞)
    (weighted : WorstCaseCostBound (experiment family A) ⟨JointWitnessOracle.queryError family⟩ budget) :
    Pr{let result ← (simulateQ randomOracle (experiment family A)).run' ∅}[
      ∃ proof ∈ result.1, Indexed.Aware (logHash family result.2.2) family result.2.1
        (logTable family result.2.2) proof] ≤
      budget + ((max 2 rootCount + 1) * queries * queries : ℕ) / (2 ^ 256 : ℝ≥0∞) :=
  (prEvent_mono _ _ _ (fun _ aware => let ⟨proof, member, unaware⟩ := aware; ⟨proof, member, Or.inl unaware⟩)).trans
    (experiment_le_weighted family A queries bounded rootCount boundedRoots budget weighted)

end LeanVmSecurity.Compiled.RecordOracle
