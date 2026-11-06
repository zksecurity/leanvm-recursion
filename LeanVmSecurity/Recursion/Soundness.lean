/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest

/-! Depth-bounded aggregation knowledge soundness. False emitted claims are explicit debts
in the generic recursion adapter; root truth and accumulation discharge them. Finite-depth
signature coverage additionally requires closure of the published claims at the frontier. -/

set_option Elab.async false
set_option autoImplicit false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

@[expose] public section
namespace LeanVmSecurity.Recursion

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp
open MixedMerkleTree.Knowledge (ExtractorMap NodeAdversary)
open scoped ENNReal

namespace Generic
export Interaction.Oracle.Security.Recursion
  (KnowledgeBound WitnessTree Deep paths derivedAdversary treeExtractor)
end Generic

noncomputable section

/-- ArkLib's uniform extractor interface must be available for every explicit coin carrier. -/
abbrev Extractors :=
  {Coins : Type} → [SampleableType Coins] → ExtractorMap Coins (List K) Commit.Digest

/-- Public-input-dependent input relation for the uniform compiled certificate. -/
def inputState (setup : Setup) (statement : NodeStatement setup) : KnowledgeState :=
  Compose.inputState (setup.params statement.public.publicInput)

/-- The compiled protocol shape is shared by all aggregation statements. -/
def coin (setup : Setup) (_statement : NodeStatement setup) := Compiled.coin setup.base

/-- The composed compiled certificate retains the exact physical stack at each statement. -/
def certificate (setup : Setup) (statement : NodeStatement setup) :=
  Compiled.certificate (setup.params statement.public.publicInput)

/-- Uniform Fiat–Shamir table, seeded separately by each statement's public-input digest. -/
def challengeTable (setup : Setup) : StateRestoration.Table (NodeStatement setup) PUnit
    (fun statement => StandardBcs.compiledCoin Commit.Digest (coin setup statement)) :=
  fun key => Compiled.challengeTable (setup.params key.1.public.publicInput) setup.bytecode
    ⟨PUnit.unit, key.2⟩

/-- Retain the aggregation statement while passing the unchanged wire body to StandardBcs. -/
def toProof (setup : Setup) (pair : NodeStatement setup × Proof setup) :
    StandardBcs.FSProof (NodeStatement setup) Commit.Digest Compiled.Openings (coin setup) :=
  ⟨pair.1, pair.2.body⟩

/-- Exact same-coins Merkle messages for the statement-dependent compiled certificate. -/
def messages (setup : Setup) {Coins : Type} (A : Coins → NodeStatement setup × Proof setup)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) :=
  Compiled.messages setup.base (fun c => (A c).2.compiled) X c

/-- An arbitrary terminal inhabitant, chosen independently of terminal truth. -/
def terminalWitness (setup : Setup) {Coins : Type} (A : Coins → NodeStatement setup × Proof setup)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) :
    ((certificate setup (A c).1).extractor.terminalState
      (StandardBcs.extractedPath (coin setup (A c).1) (A c).2.body.1 (messages setup A X c))).Witness :=
  Classical.choice (Compiled.terminal_nonempty (setup.params (A c).1.public.publicInput)
    (StandardBcs.extractedPath (coin setup (A c).1) (A c).2.body.1 (messages setup A X c)))

/-- The identical physical-stack composite extractor under a statement-uniform certificate. -/
def compositeExtractor (setup : Setup) {Coins : Type}
    (A : Coins → NodeStatement setup × Proof setup)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) : Whir.Table K setup.stackLog :=
  StandardBcs.compositeExtractor (coin setup) (inputState setup) (certificate setup)
    (fun c => toProof setup (A c)) (messages setup A X) (terminalWitness setup A X) c

/-- The compiled Merkle error at the explicit wire-body adversary. -/
def merkleError (setup : Setup) {Coins : Type} [SampleableType Coins]
    (A : Coins → NodeStatement setup × Proof setup)
    (X : ExtractorMap Coins (List K) Commit.Digest) : ℝ≥0∞ :=
  Compiled.merkleError setup.base (fun c => (A c).2.compiled) X

/-- Exact rank-local compiled CI with the statement-dependent relation and statement-seeded table. -/
def ciRel (setup : Setup) {Coins : Type} [SampleableType Coins]
    (A : Coins → NodeStatement setup × Proof setup)
    (X : ExtractorMap Coins (List K) Commit.Digest) (rank : ℕ) : ℝ≥0∞ :=
  StandardBcs.ciRel (coin setup) (inputState setup) (certificate setup)
    (fun c => toProof setup (A c)) (messages setup A X) (challengeTable setup) rank

/-- The one-level extraction budget; every summand names the actual proof-body adversary. -/
def oneLevelError (setup : Setup) {Coins : Type} [SampleableType Coins]
    (A : Coins → NodeStatement setup × Proof setup)
    (X : ExtractorMap Coins (List K) Commit.Digest) : ℝ≥0∞ :=
  merkleError setup A X + ∑ r ∈ Finset.range (Compiled.count setup.base), ciRel setup A X r

/-- Keep the physical stack, stopping the abstract traversal precisely when its emitted debt is false. -/
def extractWitness (setup : Setup) {Coins : Type}
    (A : Coins → NodeStatement setup × Proof setup)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) : Witness setup := by
  classical
  exact ⟨compositeExtractor setup A X c, decide (¬ (A c).1.emitted.True)⟩

/-- Single-level deferred extraction either exposes a false emitted debt or yields the valid guest
stack and its checked children; the debt branch contributes no fabricated child witnesses. -/
theorem oneLevelSoundness (setup : Setup) (guest : GuestInterface setup)
    (correct : GuestCorrect guest) {Coins : Type} [SampleableType Coins]
    (A : Coins → NodeStatement setup × Proof setup)
    (X : ExtractorMap Coins (List K) Commit.Digest) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      (argument setup guest).verify (A c).1 (A c).2 ∧
        ¬ (argument setup guest).Relation (A c).1 (extractWitness setup A X c)] ≤
      oneLevelError setup A X := by
  sorry

/-- The concrete uniform bound supplied to ArkLib's generic recursion theorem. -/
def knowledgeBound (setup : Setup) (guest : GuestInterface setup) (correct : GuestCorrect guest)
    (X : Extractors) : Generic.KnowledgeBound (argument setup guest) where
  ext A := extractWitness setup A X
  err A := oneLevelError setup A X
  sound A := oneLevelSoundness setup guest correct A X

/-- An ordinary root adversary is lifted using the native verifier's actual bytecode evaluation.
The fresh debt is proof-local and adds no public-input field; malformed roots remain rejecting. -/
def rootAdversary (setup : Setup) {Coins : Type} (A : Coins → Statement setup × Proof setup)
    (c : Coins) : NodeStatement setup × Proof setup :=
  let proof := nativeProof setup (A c).2
  (⟨(A c).1, (emittedClaim setup proof).getD ⟨fun _ => 0, 0⟩⟩, proof)

/-- Native root acceptance initializes generic deferred recursion with both claims true. -/
theorem rootAdversary_verifies (setup : Setup) (guest : GuestInterface setup) {Coins : Type}
    (A : Coins → Statement setup × Proof setup) (c : Coins)
    (accepted : rootAccepted setup (A c).1 (A c).2) :
    (argument setup guest).verify (rootAdversary setup A c).1 (rootAdversary setup A c).2 ∧
      (rootAdversary setup A c).1.emitted.True ∧ (rootAdversary setup A c).1.public.carried.True := by
  sorry

/-- The derived batching adversary outputs exactly the transcript decoded from the extracted stack. -/
def batchAdversary (setup : Setup) (guest : GuestInterface setup) {Coins : Type}
    (A : Coins → NodeStatement setup × Proof setup)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) : Batch.Transcript setup :=
  let data := guest.read (setup.base.stack.interpret (compositeExtractor setup A X c))
  ⟨data.batchInputs, data.batch⟩

/-- A batching escape is a rank-selected bad challenge on this actual explicit-message path. -/
def BatchEscape (setup : Setup) (transcript : Batch.Transcript setup) : Prop :=
  ∃ r ∈ Finset.range (setup.variables + 1), ∃ key,
    (CorrelationIntractable.proofKeys (Batch.coin setup) transcript)[r]? = some key ∧
      Batch.Bad setup (Batch.challengeTable setup) r key (Batch.challengeTable setup key)

/-- Every bounded derived adversary avoids its batching escape at these same explicit coins. -/
def NoBatchEscape (setup : Setup) (guest : GuestInterface setup) (correct : GuestCorrect guest)
    (X : Extractors) (fallback : NodeStatement setup × Proof setup) {Coins : Type}
    [SampleableType Coins] (A : Coins → NodeStatement setup × Proof setup)
    (depth fanout : ℕ) (c : Coins) : Prop :=
  ∀ path ∈ Generic.paths fanout depth,
    ¬ BatchEscape setup (batchAdversary setup guest
      (Generic.derivedAdversary (knowledgeBound setup guest correct X) fallback A path) X c)

/-- Generic recursion yields a tree of deferred witnesses with explicit debt leaves. -/
theorem deferredTreeSoundness (setup : Setup) (guest : GuestInterface setup)
    (correct : GuestCorrect guest) (X : Extractors)
    (fallback : NodeStatement setup × Proof setup) {Coins : Type} [SampleableType Coins]
    (A : Coins → NodeStatement setup × Proof setup) (depth fanout : ℕ)
    (fanoutBound : ∀ s w, (argument setup guest).Relation s w →
      ((argument setup guest).children w).length ≤ fanout) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      (argument setup guest).verify (A c).1 (A c).2 ∧
        ¬ Generic.Deep (argument setup guest) depth (A c).1
          (Generic.treeExtractor (knowledgeBound setup guest correct X) fallback depth A c)] ≤
      ∑ path ∈ Generic.paths fanout depth,
        oneLevelError setup
          (Generic.derivedAdversary (knowledgeBound setup guest correct X) fallback A path) X := by
  exact Interaction.Oracle.Security.Recursion.knowledgeSoundness
    (knowledgeBound setup guest correct X) fallback A depth fanout fanoutBound

/-- Root truth and the absence of batching escapes discharge every live node's carried and fresh
claims, remove all debt stops, and give full child verification, including at depth-zero leaves. -/
theorem accumulation_tree (setup : Setup) (guest : GuestInterface setup)
    (correct : GuestCorrect guest) (X : Extractors)
    (fallback : NodeStatement setup × Proof setup) {Coins : Type} [SampleableType Coins]
    (A : Coins → NodeStatement setup × Proof setup) (depth fanout : ℕ) (c : Coins)
    (fanoutBound : ∀ s w, (argument setup guest).Relation s w →
      ((argument setup guest).children w).length ≤ fanout)
    (deep : Generic.Deep (argument setup guest) depth (A c).1
      (Generic.treeExtractor (knowledgeBound setup guest correct X) fallback depth A c))
    (fresh : (A c).1.emitted.True) (carried : (A c).1.public.carried.True)
    (noEscape : NoBatchEscape setup guest correct X fallback A depth fanout c) :
    Generic.Deep (fullArgument setup guest) depth (A c).1
      (Generic.treeExtractor (knowledgeBound setup guest correct X) fallback depth A c) := by
  sorry

/-- A checked deferred proof with a true emitted claim passes the original compiled verifier. -/
theorem deferred_true_full (setup : Setup) (statement : Statement setup) (proof : Proof setup)
    (claim : Claim setup) (checked : verifyDeferred setup statement proof = some claim)
    (truth : claim.True) :
    Compiled.verify (setup.params statement.publicInput) setup.bytecode proof.compiled := by
  sorry

/-- A live full-relation node represents a valid execution of this same physical stack. -/
theorem fullNode_execution (setup : Setup) (guest : GuestInterface setup)
    (statement : NodeStatement setup) (witness : Witness setup)
    (known : (fullArgument setup guest).Relation statement witness) :
    ∃ trace : Trace setup.program,
      ValidExecution setup.program statement.public.publicInput trace ∧
      Arithmetization.AssignmentRepresents
        (setup.base.stack.interpret witness.stack).execution trace := by
  sorry

/-- Coverage traces a published assertion to an actual valid raw signature within the extracted
levels. At depth zero it must be checked directly at the frontier node. -/
def Covered (setup : Setup) (guest : GuestInterface setup)
    (published : Statement setup → List SignatureClaim)
    (raw : GuestData setup → List RawSignature) (valid : SignatureClaim → ByteArray → Prop) :
    ℕ → Generic.WitnessTree (NodeStatement setup) (Witness setup) → SignatureClaim → Prop
  | depth, .node witness subtrees, claim =>
    (∃ signature ∈ raw (guest.read (setup.base.stack.interpret witness.stack)),
      signature.claim = claim ∧ valid claim signature.bytes) ∨
    match depth with
    | 0 => False
    | n + 1 => ∃ subtree ∈ subtrees, claim ∈ published subtree.1.public ∧
        Covered setup guest published raw valid n subtree.2 claim

/-- All frontier publications have direct supporting raw signatures, closing finite-depth coverage.
This is a boundary condition on the requested extraction depth, not guest correctness. -/
def FrontierClosed (setup : Setup) (guest : GuestInterface setup) :
    ℕ → NodeStatement setup → Generic.WitnessTree (NodeStatement setup) (Witness setup) → Prop
  | 0, statement, .node witness _ =>
      let data := guest.read (setup.base.stack.interpret witness.stack)
      (∀ claim ∈ statement.public.xmss, claim ∈ data.xmss.map RawSignature.claim) ∧
      (∀ claim ∈ statement.public.sphincs, claim ∈ data.sphincs.map RawSignature.claim)
  | n + 1, _, .node _ subtrees =>
      ∀ subtree ∈ subtrees, FrontierClosed setup guest n subtree.1 subtree.2

/-- Every publication at every extracted node reaches a valid raw signature before the frontier. -/
def PublicationsCovered (setup : Setup) (guest : GuestInterface setup) :
    ℕ → NodeStatement setup → Generic.WitnessTree (NodeStatement setup) (Witness setup) → Prop
  | depth, statement, tree@(.node _ subtrees) =>
    (∀ claim ∈ statement.public.xmss,
      Covered setup guest Statement.xmss GuestData.xmss guest.XmssValid depth tree claim) ∧
    (∀ claim ∈ statement.public.sphincs,
      Covered setup guest Statement.sphincs GuestData.sphincs guest.SphincsValid depth tree claim) ∧
    match depth with
    | 0 => True
    | n + 1 => ∀ subtree ∈ subtrees, PublicationsCovered setup guest n subtree.1 subtree.2

/-- Valid guest executions, full child verification and finite-depth raw signature coverage at
every extracted node. The leaves also fully verify all children listed by their own execution. -/
def TreeGood (setup : Setup) (guest : GuestInterface setup) (depth : ℕ)
    (statement : NodeStatement setup)
    (tree : Generic.WitnessTree (NodeStatement setup) (Witness setup)) : Prop :=
  Generic.Deep (fullArgument setup guest) depth statement tree ∧
    PublicationsCovered setup guest depth statement tree

/-- Occurrence-slot coverage propagates through the fully verified tree to a closed frontier. -/
theorem coverage_propagates (setup : Setup) (guest : GuestInterface setup) (depth : ℕ)
    (statement : NodeStatement setup)
    (tree : Generic.WitnessTree (NodeStatement setup) (Witness setup))
    (deep : Generic.Deep (fullArgument setup guest) depth statement tree)
    (closed : FrontierClosed setup guest depth statement tree) :
    TreeGood setup guest depth statement tree := by
  sorry

/-- Statement-uniform compiled CI assumption, generalizing `Compiled.LeanVmCIRel` beyond its
fixed public input. The bound depends on the complete derived statement/proof adversary. -/
def LeanVmCIRel (setup : Setup) {Coins : Type} [SampleableType Coins]
    (X : ExtractorMap Coins (List K) Commit.Digest)
    (εr : (Coins → NodeStatement setup × Proof setup) → ℕ → ℝ≥0∞) : Prop :=
  ∀ A rank, rank < Compiled.count setup.base → ciRel setup A X rank ≤ εr A rank

/-- Accepted-root failure to recover valid executions and full child verification through any
depth has the exact path-wise compiled and batching CI budget, without a coverage boundary. -/
theorem executionTreeSoundness (setup : Setup) (guest : GuestInterface setup)
    (correct : GuestCorrect guest) (X : Extractors)
    (fallback : NodeStatement setup × Proof setup) {Coins : Type} [SampleableType Coins]
    (A : Coins → Statement setup × Proof setup) (depth fanout : ℕ)
    (fanoutBound : ∀ s w, (argument setup guest).Relation s w →
      ((argument setup guest).children w).length ≤ fanout) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      rootAccepted setup (A c).1 (A c).2 ∧
      ¬ Generic.Deep (fullArgument setup guest) depth (rootAdversary setup A c).1
        (Generic.treeExtractor (knowledgeBound setup guest correct X) fallback depth
          (rootAdversary setup A) c)] ≤
    (∑ path ∈ Generic.paths fanout depth,
      oneLevelError setup (Generic.derivedAdversary (knowledgeBound setup guest correct X)
        fallback (rootAdversary setup A) path) X) +
    ∑ path ∈ Generic.paths fanout depth,
      Batch.ciError setup (batchAdversary setup guest
        (Generic.derivedAdversary (knowledgeBound setup guest correct X)
          fallback (rootAdversary setup A) path) X) := by
  sorry

/-- Unconditional recursive aggregation bound at explicitly derived adversaries. Closed-frontier
coverage is needed because an arbitrary truncation may omit a legitimate deeper signature check. -/
theorem knowledgeSoundness (setup : Setup) (guest : GuestInterface setup)
    (correct : GuestCorrect guest) (X : Extractors)
    (fallback : NodeStatement setup × Proof setup) {Coins : Type} [SampleableType Coins]
    (A : Coins → Statement setup × Proof setup) (depth fanout : ℕ)
    (fanoutBound : ∀ s w, (argument setup guest).Relation s w →
      ((argument setup guest).children w).length ≤ fanout)
    (frontier : ∀ c,
      rootAccepted setup (A c).1 (A c).2 →
      Generic.Deep (fullArgument setup guest) depth (rootAdversary setup A c).1
        (Generic.treeExtractor (knowledgeBound setup guest correct X) fallback depth
          (rootAdversary setup A) c) →
      FrontierClosed setup guest depth (rootAdversary setup A c).1
        (Generic.treeExtractor (knowledgeBound setup guest correct X) fallback depth
          (rootAdversary setup A) c)) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      rootAccepted setup (A c).1 (A c).2 ∧
      ¬ TreeGood setup guest depth (rootAdversary setup A c).1
        (Generic.treeExtractor (knowledgeBound setup guest correct X) fallback depth
          (rootAdversary setup A) c)] ≤
    (∑ path ∈ Generic.paths fanout depth,
      oneLevelError setup (Generic.derivedAdversary (knowledgeBound setup guest correct X)
        fallback (rootAdversary setup A) path) X) +
    ∑ path ∈ Generic.paths fanout depth,
      Batch.ciError setup (batchAdversary setup guest
        (Generic.derivedAdversary (knowledgeBound setup guest correct X)
          fallback (rootAdversary setup A) path) X) := by
  sorry

/-- The three named cryptographic assumptions replace every exact probability by its budget,
with node, compiled-rank and extracted-batching adversaries retained explicitly. -/
theorem knowledgeSoundness_of_assumptions (setup : Setup) (guest : GuestInterface setup)
    (correct : GuestCorrect guest) (X : Extractors)
    (fallback : NodeStatement setup × Proof setup) {Coins : Type} [SampleableType Coins]
    (A : Coins → Statement setup × Proof setup) (depth fanout : ℕ)
    (fanoutBound : ∀ s w, (argument setup guest).Relation s w →
      ((argument setup guest).children w).length ≤ fanout)
    (frontier : ∀ c,
      rootAccepted setup (A c).1 (A c).2 →
      Generic.Deep (fullArgument setup guest) depth (rootAdversary setup A c).1
        (Generic.treeExtractor (knowledgeBound setup guest correct X) fallback depth
          (rootAdversary setup A) c) →
      FrontierClosed setup guest depth (rootAdversary setup A c).1
        (Generic.treeExtractor (knowledgeBound setup guest correct X) fallback depth
          (rootAdversary setup A) c))
    (ε : NodeAdversary Coins (List K) Commit.Digest → ℝ≥0∞)
    (εr : (Coins → NodeStatement setup × Proof setup) → ℕ → ℝ≥0∞)
    (εb : (Coins → Batch.Transcript setup) → ℝ≥0∞)
    (nodes : Compiled.KeccakNodeExtractable X ε)
    (ci : LeanVmCIRel setup X εr) (batch : Batch.BatchCI setup εb) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      rootAccepted setup (A c).1 (A c).2 ∧
      ¬ TreeGood setup guest depth (rootAdversary setup A c).1
        (Generic.treeExtractor (knowledgeBound setup guest correct X) fallback depth
          (rootAdversary setup A) c)] ≤
    (∑ path ∈ Generic.paths fanout depth,
      let Ap := Generic.derivedAdversary (knowledgeBound setup guest correct X)
        fallback (rootAdversary setup A) path
      (∑ position ∈ Compiled.merklePositions setup.base.schedule,
        ε (Compiled.nodeAdversary setup.base (fun c => (Ap c).2.compiled) X position)) +
      ∑ rank ∈ Finset.range (Compiled.count setup.base), εr Ap rank) +
    ∑ path ∈ Generic.paths fanout depth,
      εb (batchAdversary setup guest
        (Generic.derivedAdversary (knowledgeBound setup guest correct X)
          fallback (rootAdversary setup A) path) X) := by
  sorry

end
end LeanVmSecurity.Recursion
