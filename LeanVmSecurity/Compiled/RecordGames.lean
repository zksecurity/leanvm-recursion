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
model. A record grinds at a probe table; its Keccak instance replays each grinding squeeze from the
statement's seed and holds for every accepted record. -/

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

/-- The challenge keys of a record's own compiled path. -/
def recordKeys (proof : Proof family) :
    List (StateRestoration.Key S PUnit (fun s => compiledCoin Commit.Digest (coin family s))) :=
  (StateRestoration.prefixKeys (compiledCoin Commit.Digest (coin family proof.1))
    (CorrelationIntractable.erasePath _ proof.2.1)).map (Sigma.mk proof.1)

/-- The record grinds at the given probes: every key of its path drawn after a grinding nonce of `bits`
bits has a probe with `bits` low zero bits. -/
def Grinds (probes : StateRestoration.Key S PUnit (fun s => compiledCoin Commit.Digest (coin family s)) →
    GrindProbe) (proof : Proof family) : Prop :=
  ∀ key ∈ recordKeys family proof, ∀ bits,
    (presentation (family.params key.1)).keyGrind key.2 none = some bits → (probes key).val % 2 ^ bits = 0

/-- Decide `Grinds` key by key. -/
def grindsCheck (probes : StateRestoration.Key S PUnit (fun s => compiledCoin Commit.Digest (coin family s)) →
    GrindProbe) (proof : Proof family) : Bool :=
  (recordKeys family proof).all fun key => match (presentation (family.params key.1)).keyGrind key.2 none with
    | some bits => decide ((probes key).val % 2 ^ bits = 0)
    | none => true

/-- The grinding checker decides `Grinds`. -/
theorem grindsCheck_iff (probes : StateRestoration.Key S PUnit (fun s => compiledCoin Commit.Digest (coin family s)) →
    GrindProbe) (proof : Proof family) :
    grindsCheck family probes proof = true ↔ Grinds family probes proof := by
  simp only [grindsCheck, Grinds, List.all_eq_true]
  apply forall₂_congr
  intro key _
  cases (presentation (family.params key.1)).keyGrind key.2 none with
  | none => simp only [reduceCtorEq, false_imp_iff, implies_true]
  | some bits => simp only [decide_eq_true_eq, Option.some.injEq, forall_eq']

/-- The production grinding probes: each key's grinding squeeze replayed from its statement's seed. -/
def grindProbes (bytecode : ByteArray) :
    StateRestoration.Key S PUnit (fun s => compiledCoin Commit.Digest (coin family s)) → GrindProbe :=
  fun key => (presentation (family.params key.1)).keyProbe key.2
    (initialState bytecode (family.publicInput key.1)) 0

/-- Every accepted record grinds at the production probes. -/
theorem accept_grinds (bytecode : ByteArray) (proof : Proof family)
    (accepted : accept hash family bytecode (toProof family proof)) :
    Grinds family (grindProbes family bytecode) proof := by
  intro key member bits grind
  obtain ⟨pre, inner, rfl⟩ := List.mem_map.mp member
  exact Presentation.grindingChecks_keyProbe _ proof.2.1 _ accepted.2.1 none 0 nofun pre inner bits grind

/-- Every verified record grinds at the production probes. -/
theorem verify_grinds (challenges : Challenges family) (bytecode : ByteArray) (proof : Proof family)
    (verified : verify hash family challenges bytecode proof) :
    Grinds family (grindProbes family bytecode) proof :=
  accept_grinds hash family bytecode proof verified.2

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
