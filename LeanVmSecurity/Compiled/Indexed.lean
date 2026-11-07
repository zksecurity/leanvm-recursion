/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.Soundness
public import LeanVmSecurity.Compiled.Statement

/-! Standard-model extraction for adversaries choosing both the layout and the public input.
The statement-indexed carriers retain each production stack's own dimensions. -/

set_option autoImplicit false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

@[expose] public section
namespace LeanVmSecurity.Compiled.Indexed
open LeanVmSecurity.Field LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp
open MixedMerkleTree.Knowledge (ExtractorMap NodeAdversary Position)
open scoped ENNReal

/-- A production parameter family indexed by the entire adversarial statement. -/
structure Family (S : Type) where
  /-- The globally fixed semantic program. -/
  program : Semantics.Program
  /-- The public input bound by each statement. -/
  publicInput : S → Semantics.PublicInput
  /-- The statement's physical dimensions and certified parameters. -/
  parameters : (s : S) → Parameters program (publicInput s)

/-- The physical stack dimension at a statement. -/
abbrev Family.vars {S : Type} (family : Family S) (s : S) := (family.parameters s).1

/-- The Keccak pack dimension at a statement. -/
abbrev Family.packs {S : Type} (family : Family S) (s : S) := (family.parameters s).2.1

/-- The concrete parameters selected by a statement. -/
abbrev Family.params {S : Type} (family : Family S) (s : S) := (family.parameters s).2.2

/-- The concrete production family selects parameters from the checked announcement in a statement. -/
def productionFamily (prog : Semantics.Program) (choices : Instance.JohnsonChoices) :
    Family {s : Statement // s.announcement.Valid prog} where
  program := prog
  publicInput s := s.val.publicInput
  parameters s := ⟨Instance.stackVars prog s.val.announcement.layout, Instance.packs s.val.announcement.layout,
    CheckedAnnouncement.params ⟨s.val.announcement, s.property⟩ choices s.val.publicInput⟩

/-- A statement selects its own public-coin protocol. -/
def coin {S : Type} (family : Family S) (s : S) := Compiled.coin (family.params s)

/-- A proof body belongs to the protocol selected by its chosen statement. -/
abbrev Proof {S : Type} (family : Family S) := Σ s : S, ProofBody (family.params s)

/-- The StandardBCS proof retains the selected statement and its dependent body. -/
def toProof {S : Type} (family : Family S) (proof : Proof family) :
    StandardBcs.FSProof S Commit.Digest Openings (coin family) := ⟨proof.1, proof.2⟩

/-- The statement seeds the challenge table for its own protocol shape. -/
def challengeTable {S : Type} (family : Family S) (bytecode : ByteArray) :
    StateRestoration.Table S PUnit (fun s => StandardBcs.compiledCoin Commit.Digest (coin family s)) :=
  fun key => Compiled.challengeTable (family.params key.1) bytecode ⟨PUnit.unit, key.2⟩

/-- Authenticated opening, setup announcement and grinding checks for the selected parameters. -/
def accept {S : Type} (family : Family S) (bytecode : ByteArray)
    (proof : StandardBcs.FSProof S Commit.Digest Openings (coin family)) : Prop :=
  Compiled.accept (family.params proof.1) bytecode ⟨PUnit.unit, proof.2⟩

/-- Verification uses the statement-indexed protocol and challenge table. -/
def verify {S : Type} (family : Family S) (bytecode : ByteArray) (proof : Proof family) : Prop :=
  StandardBcs.verify (coin family) (challengeTable family bytecode) (accept family bytecode)
    (toProof family proof)

/-- Indexed verification is the concrete verifier at the selected statement's parameters. -/
theorem verify_iff {S : Type} (family : Family S) (bytecode : ByteArray) (proof : Proof family) :
    verify family bytecode proof ↔
      Compiled.verify (family.params proof.1) bytecode ⟨PUnit.unit, proof.2⟩ := Iff.rfl

/-- A missing commitment occurrence has no authenticated rows. -/
def treeAt {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (slot : ℕ) (c : Coins) : TreeOpening :=
  (trees (family.params (A c).1) ⟨PUnit.unit, (A c).2⟩)[slot]?.getD
    ⟨Vector.replicate 32 0, 0, 0, 0, ⟨[], ⟨[], []⟩⟩⟩

/-- Every occurrence uses the root, shape and openings of the coin-selected announcement. -/
def merkleAdversary {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (slot : ℕ) : MixedMerkleTree.Knowledge.MerkleAdversary Coins (List K) Commit.Digest := fun c =>
  let tree := treeAt family A slot c
  Commit.mixedAdversary tree.height tree.rowWords tree.leafWords
    (fun c => let tree := treeAt family A slot c
      (tree.root, tree.opening.queries, tree.opening.batch)) c

/-- Node extraction shares one adversary across varying heights; parent targets use that same
adversary's assigned extractor, rather than freezing the chosen statement on each coin. -/
def nodeAdversary {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (X : ExtractorMap Coins (List K) Commit.Digest) (slot : ℕ) (position : MixedMerkleTree.Knowledge.Position) :
    NodeAdversary Coins (List K) Commit.Digest := fun c =>
  let target := match _hp : position.parent 0 (fun _ => false) with
    | none => (merkleAdversary family A slot c).1.getD position.index (Commit.hashLeaf [])
    | some (parent, right) =>
      let children := MixedMerkleTree.Knowledge.opChildren (Commit.hashLeaf [])
        (X (nodeAdversary family A X slot parent) c)
      if right then children.2 else children.1
  (target, MixedMerkleTree.Knowledge.revealedOps Commit.hashLeaf Commit.compress []
    (treeAt family A slot c).height 0 (fun _ => false)
    (merkleAdversary family A slot) position c)
termination_by position.rank
decreasing_by exact Position.parent_rank_lt 0 (fun _ => false) _ _ _ _hp

/-- The finite commitment positions of the announcement selected on these coins. -/
noncomputable def positions {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (c : Coins) : Finset (ℕ × MixedMerkleTree.Knowledge.Position) :=
  (merklePositions (family.params (A c).1).schedule (family.params (A c).1).initialRowWords).image
    (fun position => (position.1.val, position.2))

/-- Extracted leaves use each selected tree's height with the uniform node adversaries. -/
def leaves {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) (slot index : ℕ) : List K :=
  MixedMerkleTree.Knowledge.opPayload []
    (X (nodeAdversary family A X slot ⟨(treeAt family A slot c).height, index, .leaf⟩) c)

/-- Reconstruct the selected protocol's oracle messages from the same-coins leaf image. -/
def messages {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) :=
  (presentation (family.params (A c).1)).messages (A c).2.1 (leaves family A X c) 0

/-- The extracted physical stack has the dimension of the adversary's chosen statement. -/
def compositeExtractor {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) :
    Whir.Table K (family.vars (A c).1) :=
  extractMessages (family.params (A c).1) (A c).2.1 (messages family A X c)

/-- Some authenticated node preimage differs from its assigned same-coins prediction. -/
def NodeBad {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) : Prop :=
  ∃ position ∈ positions family A c,
    MixedMerkleTree.Knowledge.NodeBad Commit.answer
      (nodeAdversary family A X position.1 position.2)
      (X (nodeAdversary family A X position.1 position.2)) c

/-- Exact binding error for the selected layouts, without a fixed tree-shape union. -/
noncomputable def merkleError {S Coins : Type} [SampleableType Coins] (family : Family S)
    (A : Coins → Proof family) (X : ExtractorMap Coins (List K) Commit.Digest) : ℝ≥0∞ :=
  Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[NodeBad family A X c]

/-- Rank-local CI binds both the announcement and the public input through its statement key. -/
noncomputable def ciRel {S Coins : Type} [SampleableType Coins] (family : Family S)
    (bytecode : ByteArray) (A : Coins → Proof family)
    (X : ExtractorMap Coins (List K) Commit.Digest) (rank : ℕ) : ℝ≥0∞ :=
  StandardBcs.ciRel (coin family) (fun s => Compose.inputState (family.params s))
    (fun s => certificate (family.params s)) (fun c => toProof family (A c))
    (messages family A X) (challengeTable family bytecode) rank

/-- The actual escape event uses the chosen statement's own authored rank bound. -/
def CIBad {S Coins : Type} (family : Family S) (bytecode : ByteArray) (A : Coins → Proof family)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) : Prop :=
  ∃ rank < count (family.params (A c).1),
    StandardBcs.escapeAt (coin family (A c).1) (certificate (family.params (A c).1)).extractor
      (A c).2.1 (messages family A X c)
      (StateRestoration.Table.fibre (challengeTable family bytecode) (A c).1) rank

/-- Exact CI error over the selected statement's finite challenge schedule. -/
noncomputable def ciError {S Coins : Type} [SampleableType Coins] (family : Family S)
    (bytecode : ByteArray) (A : Coins → Proof family)
    (X : ExtractorMap Coins (List K) Commit.Digest) : ℝ≥0∞ :=
  Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[CIBad family bytecode A X c]

set_option warningAsError false in
/-- Acceptance with invalid extracted knowledge exposes a node or CI escape on the same coins. -/
theorem failure_events {S Coins : Type} (family : Family S) (bytecode : ByteArray)
    (A : Coins → Proof family) (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins)
    (bad : verify family bytecode (A c) ∧
      ¬ (Compose.inputState (family.params (A c).1)).holds (compositeExtractor family A X c)) :
    NodeBad family A X c ∨ CIBad family bytecode A X c := by
  sorry

/-- Statement-uniform knowledge soundness permits adversarial layout and input selection. -/
theorem knowledgeSoundness {S Coins : Type} [SampleableType Coins] (family : Family S)
    (bytecode : ByteArray) (A : Coins → Proof family)
    (X : ExtractorMap Coins (List K) Commit.Digest) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      verify family bytecode (A c) ∧
        ¬ (Compose.inputState (family.params (A c).1)).holds (compositeExtractor family A X c)] ≤
      merkleError family A X + ciError family bytecode A X := by
  exact (prEvent_mono ($ᵗ Coins : ProbComp Coins) _ _ (failure_events family bytecode A X)).trans
    (prEvent_or_le _ _ _)

/-- Indexed CI budgets apply to the complete dependent adversary at every challenge rank. -/
def LeanVmCIRel {S Coins : Type} [SampleableType Coins] (family : Family S) (bytecode : ByteArray)
    (X : ExtractorMap Coins (List K) Commit.Digest) (εr : (Coins → Proof family) → ℕ → ℝ≥0∞) : Prop :=
  ∀ A rank, ciRel family bytecode A X rank ≤ εr A rank

/-- Commitment positions that occur for some coins of this dependent adversary. -/
abbrev PositionIndex {S Coins : Type} (family : Family S) (A : Coins → Proof family) :=
  {position : ℕ × MixedMerkleTree.Knowledge.Position // ∃ c, position ∈ positions family A c}

/-- Challenge ranks that occur for some selected statement of this dependent adversary. -/
abbrev RankIndex {S Coins : Type} (family : Family S) (A : Coins → Proof family) :=
  {rank : ℕ // ∃ c, rank < count (family.params (A c).1)}

set_option warningAsError false in
/-- Per-node and per-rank assumptions bound the varying selected finite schedules. -/
theorem knowledgeSoundness_of_assumptions {S Coins : Type} [SampleableType Coins] (family : Family S)
    (bytecode : ByteArray) (A : Coins → Proof family) (X : ExtractorMap Coins (List K) Commit.Digest)
    (ε : NodeAdversary Coins (List K) Commit.Digest → ℝ≥0∞)
    (εr : (Coins → Proof family) → ℕ → ℝ≥0∞)
    (nodes : KeccakNodeExtractable X ε) (ci : LeanVmCIRel family bytecode X εr) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      verify family bytecode (A c) ∧
        ¬ (Compose.inputState (family.params (A c).1)).holds (compositeExtractor family A X c)] ≤
      (∑' position : PositionIndex family A,
        ε (nodeAdversary family A X position.val.1 position.val.2)) + ∑' rank : RankIndex family A, εr A rank.val := by
  sorry

/-- Valid stack knowledge represents an execution at the selected layout and public input. -/
theorem extracted_execution {S Coins : Type} (family : Family S)
    (wellFormed : Arithmetization.WellFormedBytecode family.program) (A : Coins → Proof family)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins)
    (known : (Compose.inputState (family.params (A c).1)).holds (compositeExtractor family A X c)) :
    let assignment := ((family.params (A c).1).stack.interpret (compositeExtractor family A X c)).execution
    ∃ result : Arithmetization.RecoveredExecution assignment,
      Arithmetization.recoverExecution assignment = some result ∧ result.Correct (family.publicInput (A c).1) := by
  exact Arithmetization.recoverExecution_complete wellFormed
    (Compose.stackValid_satisfiedBy (family.params (A c).1).stack _ _
      ((Compose.inputState_iff (family.params (A c).1) _).mp known))

/-- Accepted layout-varying proofs without represented executions have the same exact bound. -/
theorem executionSoundness {S Coins : Type} [SampleableType Coins] (family : Family S)
    (bytecode : ByteArray) (wellFormed : Arithmetization.WellFormedBytecode family.program)
    (A : Coins → Proof family) (X : ExtractorMap Coins (List K) Commit.Digest) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      verify family bytecode (A c) ∧
        ¬ (let assignment := ((family.params (A c).1).stack.interpret (compositeExtractor family A X c)).execution
           ∃ result : Arithmetization.RecoveredExecution assignment,
             Arithmetization.recoverExecution assignment = some result ∧ result.Correct (family.publicInput (A c).1))] ≤
      merkleError family A X + ciError family bytecode A X := by
  refine (prEvent_mono ($ᵗ Coins : ProbComp Coins) _ _ ?_).trans (knowledgeSoundness family bytecode A X)
  intro c bad
  exact ⟨bad.1, fun known => bad.2 (extracted_execution family wellFormed A X c known)⟩

/-- The extractor returns a dependent stack at the chosen statement, for every coin carrier. -/
abbrev ExtractorFamily {S : Type} (family : Family S) :=
  {Coins : Type} → (A : Coins → Proof family) → (c : Coins) → Whir.Table K (family.vars (A c).1)

/-- An indexed knowledge bound quantifies over adversarial statement and protocol selection. -/
structure KnowledgeBound {S : Type} (family : Family S) (bytecode : ByteArray)
    (extract : ExtractorFamily family) where
  /-- Error assigned to the complete dependent adversary. -/
  err : {Coins : Type} → [SampleableType Coins] → (Coins → Proof family) → ℝ≥0∞
  /-- The extracted stack is tested against the chosen statement's own input relation. -/
  sound : ∀ {Coins : Type} [SampleableType Coins] (A : Coins → Proof family),
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      verify family bytecode (A c) ∧
        ¬ (Compose.inputState (family.params (A c).1)).holds (extract A c)] ≤ err A

/-- The compiled indexed theorem supplies the uniform bound used by recursion. -/
noncomputable def knowledgeBound {S : Type} (family : Family S) (bytecode : ByteArray)
    (X : {Coins : Type} → ExtractorMap Coins (List K) Commit.Digest) :
    KnowledgeBound family bytecode (fun A c => compositeExtractor family A X c) where
  err A := merkleError family A X + ciError family bytecode A X
  sound A := knowledgeSoundness family bytecode A X

/-- Framing recovers a prefix while retaining the whole selected statement in the CI key. -/
theorem observer_encode_injective {S : Type} (family : Family S)
    (queries : ∀ s, positiveQueries (family.params s).schedule) :
    Function.Injective (WireObserver.encode (fun s => (presentation (family.params s)).observer)) :=
  WireObserver.encode_injective _ (fun s => observer_framed (family.params s) (queries s))

end LeanVmSecurity.Compiled.Indexed
