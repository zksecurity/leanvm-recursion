/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.IndexedWitness
public import LeanVmSecurity.Compiled.TargetExtraction
public import LeanVmSecurity.Wire.MerkleCodec

/-! The per-record games of the headline, generic in the raw-byte hash and the challenge table. A
record is one compiled statement and proof; extraction reads only a dictionary of digest-preimage
entries. At Keccak-256, the production challenge table and the entries of the listed hash inputs these
are the headline's node events; at oracle answers they are the games bounded in the random-oracle
model. -/

set_option autoImplicit false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

@[expose] public section
namespace LeanVmSecurity.Compiled.Indexed
open LeanVmSecurity.Field
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp StandardBcs
open MixedMerkleTree.Knowledge (ExtractorMap)

/-- The node extractor that predicts each target from a dictionary of digest-preimage entries. -/
abbrev dictionaryExtractor (entries : List (Commit.Digest × ByteArray)) {Coins : Type} :
    ExtractorMap Coins (List K) Commit.Digest :=
  targetMap (Wire.dictionary entries)

section Freeze
variable (hash : ByteArray → Commit.Digest) {S Coins : Type} (family : Family S)
  (A : Coins → Proof family) (predict : Commit.Predict) (c : Coins)

/-- A target-only node adversary depends only on the proof chosen on its coins. -/
theorem nodeAdversary_single (slot : ℕ) (v : MixedMerkleTree.Knowledge.Position) :
    nodeAdversary hash family A (targetMap predict) slot v c =
      nodeAdversary hash family (fun _ : PUnit => A c) (targetMap predict) slot v PUnit.unit := by
  rw [nodeAdversary, nodeAdversary]
  cases hp : v.parent 0 (fun _ => false) with
  | none => rfl
  | some pair =>
    rcases pair with ⟨parent, right⟩
    simp only [targetMap]
    rw [nodeAdversary_single slot parent]
    rfl
termination_by v.rank
decreasing_by exact MixedMerkleTree.Knowledge.Position.parent_rank_lt 0 (fun _ => false) _ _ _ hp

/-- Target-only leaves depend only on the proof chosen on their coins. -/
theorem leaves_single :
    leaves hash family A (targetMap predict) c =
      leaves hash family (fun _ : PUnit => A c) (targetMap predict) PUnit.unit := by
  funext slot index
  simp only [leaves, targetMap, nodeAdversary_single hash family A predict c]
  rfl

/-- Target-only messages depend only on the proof chosen on their coins. -/
theorem messages_single :
    messages hash family A (targetMap predict) c =
      messages hash family (fun _ : PUnit => A c) (targetMap predict) PUnit.unit := by
  simp only [messages, leaves_single hash family A predict c]

/-- Target-only extraction depends only on the proof chosen on its coins. -/
theorem compositeExtractor_single :
    compositeExtractor hash family A (targetMap predict) c =
      compositeExtractor hash family (fun _ : PUnit => A c) (targetMap predict) PUnit.unit := by
  simp only [compositeExtractor, messages_single hash family A predict c]

/-- Target-only node failures depend only on the proof chosen on their coins. -/
theorem nodeBad_single :
    NodeBad hash family A (targetMap predict) c ↔
      NodeBad hash family (fun _ : PUnit => A c) (targetMap predict) PUnit.unit := by
  simp only [NodeBad, MixedMerkleTree.Knowledge.NodeBad, targetMap, nodeAdversary_single hash family A predict c]
  rfl

/-- Target-only authentication operations depend only on the proof chosen on their coins. -/
theorem authenticationOperations_single :
    authenticationOperations hash family A (targetMap predict) c =
      authenticationOperations hash family (fun _ : PUnit => A c) (targetMap predict) PUnit.unit := by
  funext slot v
  simp only [authenticationOperations, targetMap, nodeAdversary_single hash family A predict c]

/-- Target-only witness-game outputs depend only on the proof chosen on their coins. -/
theorem witnessAdversary_single (rank : ℕ) :
    witnessAdversary hash family A (targetMap predict) rank c =
      witnessAdversary hash family (fun _ : PUnit => A c) (targetMap predict) rank PUnit.unit := by
  simp only [witnessAdversary, reductionAdversary, messages_single hash family A predict c,
    authenticationOperations_single hash family A predict c]

/-- Target-only query escapes depend only on the proof chosen on their coins. -/
theorem queryBad_single (challenges : Challenges family) (rank : ℕ) :
    QueryBad hash family challenges A (targetMap predict) rank c ↔
      QueryBad hash family challenges (fun _ : PUnit => A c) (targetMap predict) rank PUnit.unit := by
  simp only [QueryBad, QueryEscape, messages_single hash family A predict c]

end Freeze

section Games
variable (hash : ByteArray → Commit.Digest) {S : Type} (family : Family S)
  (entries : List (Commit.Digest × ByteArray))

/-- The stack extracted from one record by the dictionary of its entries. -/
def recordExtract (proof : Proof family) : Whir.Table K (family.vars proof.1) :=
  compositeExtractor hash family (fun _ : PUnit => proof) (dictionaryExtractor entries) PUnit.unit

/-- An unexplained opening: a revealed operation of the record hashes to its target but differs from
the dictionary's prediction for that target. -/
def Unexplained (proof : Proof family) : Prop :=
  NodeBad hash family (fun _ : PUnit => proof) (dictionaryExtractor entries) PUnit.unit

/-- The record wins the authenticated witness game at some rank of its own schedule. -/
def WitnessBad (challenges : Challenges family) (proof : Proof family) : Prop :=
  ∃ rank < count (family.params proof.1),
    checkWith family hash challenges
      (witnessAdversary hash family (fun _ : PUnit => proof) (dictionaryExtractor entries) rank PUnit.unit) = true

/-- A column-query escape of the record's extraction on an incomplete prefix. -/
def IncompleteQuery (challenges : Challenges family) (proof : Proof family) : Prop :=
  ∃ rank < count (family.params proof.1),
    QueryBad hash family challenges (fun _ : PUnit => proof) (dictionaryExtractor entries) rank PUnit.unit

/-- The awareness event of one record: an unexplained opening or an incomplete-prefix query escape. -/
def Aware (challenges : Challenges family) (proof : Proof family) : Prop :=
  Unexplained hash family entries proof ∨ IncompleteQuery hash family entries challenges proof

end Games

end LeanVmSecurity.Compiled.Indexed
