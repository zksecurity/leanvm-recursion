/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.OracleReads
public import LeanVmSecurity.Compiled.RootGuard
public import LeanVmSecurity.Compiled.AuthenticatedRandomOracle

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
  fun key => (Bcs.cacheOf (freshen log []) (.inr key)).getD (Classical.arbitrary _)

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
    logTable family (tableQueryLog program table) key = table (.inr key) := by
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
        have parentEq := ih parent (MixedMerkleTree.Knowledge.Position.parent_rank_lt 0 (fun _ => false) v parent right edge)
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

/-- Expand every listed commitment's pruned batch and climb each expanded path. -/
def treesQ : List TreeOpening → OracleComp (JointWitnessOracle.Spec family) Unit
  | [] => pure ()
  | tree :: rest => do
      let expanded ← OracleReads.expandQ tree.height tree.rowWords tree.leafWords tree.opening.queries
        tree.opening.batch
      match expanded with
      | none => pure ()
      | some (_, paths) => pathsQ family paths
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

end LeanVmSecurity.Compiled.RecordOracle
