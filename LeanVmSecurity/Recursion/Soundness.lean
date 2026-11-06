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
  (ExtractorFamily KnowledgeBound WitnessTree Deep paths derivedAdversary treeExtractor)
end Generic


/-- ArkLib's uniform extractor interface must be available for every explicit coin carrier. -/
abbrev Extractors :=
  {Coins : Type} → ExtractorMap Coins (List K) Commit.Digest

/-- Public-input-dependent input relation for the uniform compiled certificate. -/
def inputState (setup : Setup) (statement : NodeStatement setup) : KnowledgeState :=
  Compose.inputState (setup.params statement.public.publicInput)

/-- The compiled protocol shape is shared by all aggregation statements. -/
def coin (setup : Setup) (_statement : NodeStatement setup) := Compiled.coin setup.base

/-- The composed compiled certificate retains the exact physical stack at each statement. -/
noncomputable def certificate (setup : Setup) (statement : NodeStatement setup) :=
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
  Compiled.terminalWitness (setup.params (A c).1.public.publicInput)
    (fun c => (A c).2.compiled) X c

/-- Same-coins statement and wire-body adversary for the uniform compiled theorem. -/
def compiledAdversary (setup : Setup) {Coins : Type}
    (A : Coins → NodeStatement setup × Proof setup) (c : Coins) :
    NodeStatement setup × Compiled.ProofBody setup.base :=
  ((A c).1, (A c).2.body)

/-- The identical physical-stack composite extractor under a statement-uniform certificate. -/
def compositeExtractor (setup : Setup) {Coins : Type}
    (A : Coins → NodeStatement setup × Proof setup)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) : Whir.Table K setup.stackLog :=
  Compiled.compositeExtractor setup.base (fun statement => statement.public.publicInput)
    (compiledAdversary setup A) X c

/-- The compiled Merkle error at the explicit wire-body adversary. -/
noncomputable def merkleError (setup : Setup) {Coins : Type} [SampleableType Coins]
    (A : Coins → NodeStatement setup × Proof setup)
    (X : ExtractorMap Coins (List K) Commit.Digest) : ℝ≥0∞ :=
  Compiled.merkleError setup.base (fun c => (A c).2.compiled) X

/-- Exact rank-local compiled CI with the statement-dependent relation and statement-seeded table. -/
noncomputable def ciRel (setup : Setup) {Coins : Type} [SampleableType Coins]
    (A : Coins → NodeStatement setup × Proof setup)
    (X : ExtractorMap Coins (List K) Commit.Digest) (rank : ℕ) : ℝ≥0∞ :=
  Compiled.ciRel setup.base (fun statement => statement.public.publicInput) setup.bytecode
    (compiledAdversary setup A) X rank

/-- The one-level extraction budget; every summand names the actual proof-body adversary. -/
noncomputable def oneLevelError (setup : Setup) {Coins : Type} [SampleableType Coins]
    (A : Coins → NodeStatement setup × Proof setup)
    (X : ExtractorMap Coins (List K) Commit.Digest) : ℝ≥0∞ :=
  merkleError setup A X + ∑ r ∈ Finset.range (Compiled.count setup.base), ciRel setup A X r

/-- Keep the physical stack, stopping the abstract traversal precisely when its emitted debt is false. -/
def extractWitness (setup : Setup) {Coins : Type}
    (A : Coins → NodeStatement setup × Proof setup)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) : Witness setup :=
  ⟨compositeExtractor setup A X c, decide (¬ (A c).1.emitted.True)⟩

/-- Uniform executable same-coins witness extraction for every coin carrier. -/
def extractorFamily (setup : Setup) (X : Extractors) :
    Generic.ExtractorFamily (NodeStatement setup) (Proof setup) (Witness setup) :=
  fun A c => extractWitness setup A X c

/-- Valid knowledge of the physical stack exposes the guest's exact decoded checks. -/
theorem stack_guestChecks (setup : Setup) (guest : GuestInterface setup)
    (correct : GuestCorrect guest) (statement : Statement setup) (stack : Whir.Table K setup.stackLog)
    (known : (Compose.inputState (setup.params statement.publicInput)).holds stack) :
    GuestChecks guest statement (setup.base.stack.interpret stack) := by
  obtain ⟨result, _, correctResult⟩ := Arithmetization.recoverExecution_complete setup.wellFormed
    (Compose.stackValid_satisfiedBy setup.base.stack statement.publicInput _
      ((Compose.inputState_iff (setup.params statement.publicInput) _).mp known))
  exact correct statement _ result.trace correctResult.valid correctResult.represents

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
  classical
  refine (prEvent_mono ($ᵗ Coins : ProbComp Coins) _ _ ?_).trans
    (Compiled.knowledgeSoundness setup.base (fun statement : NodeStatement setup => statement.public.publicInput)
      setup.bytecode (compiledAdversary setup A) X)
  intro c bad
  by_cases truth : (A c).1.emitted.True
  · refine ⟨((verifyDeferred_iff setup (A c).1.public (A c).2).mpr ⟨_, bad.1, truth⟩).1, ?_⟩
    intro known
    have checks := stack_guestChecks setup guest correct (A c).1.public _ known
    apply bad.2
    have debt : (extractWitness setup A X c).debt = false := by
      simp only [extractWitness, truth, not_true_eq_false, decide_false]
    refine ⟨?_, ?_⟩
    · change (if (extractWitness setup A X c).debt then _ else _)
      rw [debt]
      exact ⟨known, checks⟩
    · change ∀ child ∈ (if (extractWitness setup A X c).debt then [] else _), _
      rw [debt]
      simpa only [Bool.false_eq_true, ↓reduceIte, childPairs, List.forall_mem_map, argument, extractWitness, compositeExtractor] using checks.1
  · exfalso
    apply bad.2
    have debt : (extractWitness setup A X c).debt = true := by
      simp only [extractWitness, truth, not_false_eq_true, decide_true]
    refine ⟨?_, ?_⟩
    · change (if (extractWitness setup A X c).debt then _ else _)
      rw [debt]
      exact truth
    · change ∀ child ∈ (if (extractWitness setup A X c).debt then [] else _), _
      rw [debt]
      exact fun _ member => (List.not_mem_nil member).elim

/-- The concrete uniform bound supplied to ArkLib's generic recursion theorem. -/
noncomputable def knowledgeBound (setup : Setup) (guest : GuestInterface setup) (correct : GuestCorrect guest)
    (X : Extractors) : Generic.KnowledgeBound (argument setup guest) (extractorFamily setup X) where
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
  classical
  let proof := nativeProof setup (A c).2
  have hint : ∀ point, emittedPoint setup proof.body = some point →
      setup.bytecodeMle point = proof.bytecodeValue := by
    intro point hp
    simp only [proof, nativeProof] at *
    rw [hp]
  have checks := (deferredChecks_iff setup (A c).1 proof hint).mpr accepted.1
  obtain ⟨point, hp⟩ := emittedPoint_exists setup (A c).1 proof checks
  have emitted : emittedClaim setup proof = some ⟨point, proof.bytecodeValue⟩ := by
    simp only [emittedClaim, hp, Option.map_some]
  change verifyDeferred setup (A c).1 proof = some ((emittedClaim setup proof).getD _) ∧
    ((emittedClaim setup proof).getD _).True ∧ (A c).1.carried.True
  rw [emitted, Option.getD_some]
  exact ⟨by simp only [verifyDeferred, ite_eq_left checks]; exact emitted, hint point hp, accepted.2⟩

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

/-- A checked batch with a true carried claim has true inputs unless its explicit path escapes. -/
theorem batch_inputs_true (setup : Setup) (guest : GuestInterface setup)
    (statement : Statement setup) (stack : Stack setup.program)
    (checks : GuestChecks guest statement stack) (carried : statement.carried.True)
    (noEscape : ¬ BatchEscape setup ⟨(guest.read stack).batchInputs, (guest.read stack).batch⟩) :
    Batch.AllTrue (guest.read stack).batchInputs := by
  classical
  let data := guest.read stack
  cases children : data.children with
  | nil =>
      change ∀ claim ∈ Batch.claims data.batchInputs, claim.True
      simp only [GuestData.batchInputs, children, List.map_nil, Batch.claims, List.flatMap_nil,
        List.not_mem_nil, false_implies, implies_true]
  | cons child rest =>
      have batching := checks.2.2.2.2.2.1
      change (if data.children.isEmpty then _ else _) at batching
      rw [children] at batching
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at batching
      by_contra falseInputs
      apply noEscape
      have outputTrue : (Batch.outputClaim data.batchInputs data.batch).True := batching.2 ▸ carried
      exact CorrelationIntractable.exists_bad_selectedKey (Batch.coin setup) (Batch.challengeTable setup)
        Batch.AllTrue Batch.successfulOutput (Batch.certificate setup) (Batch.rank setup)
        (setup.variables + 1) (Batch.challenge_schedule setup).1 (Batch.challenge_schedule setup).2
        ⟨data.batchInputs, data.batch⟩ ⟨batching.1.1, batching.1.2, outputTrue⟩ falseInputs

/-- True fresh debt makes a deferred relation live and exposes its unchanged physical stack. -/
theorem live_relation (setup : Setup) (guest : GuestInterface setup)
    (statement : NodeStatement setup) (witness : Witness setup)
    (known : (argument setup guest).Relation statement witness) (fresh : statement.emitted.True) :
    witness.debt = false ∧
      (Compose.inputState (setup.params statement.public.publicInput)).holds witness.stack ∧
      GuestChecks guest statement.public (setup.base.stack.interpret witness.stack) := by
  have localCheck := known.1
  change (if witness.debt then _ else _) at localCheck
  cases debt : witness.debt with
  | false => exact ⟨rfl, by simpa only [debt, Bool.false_eq_true, ↓reduceIte] using localCheck⟩
  | true =>
      have bad : ¬ statement.emitted.True := by simpa only [debt, ↓reduceIte] using localCheck
      exact (bad fresh).elim

/-- Accumulation turns one live deferred step into the full step, including all child claims. -/
theorem full_relation (setup : Setup) (guest : GuestInterface setup)
    (statement : NodeStatement setup) (witness : Witness setup)
    (known : (argument setup guest).Relation statement witness)
    (fresh : statement.emitted.True) (carried : statement.public.carried.True)
    (noEscape : ¬ BatchEscape setup
      ⟨(guest.read (setup.base.stack.interpret witness.stack)).batchInputs,
        (guest.read (setup.base.stack.interpret witness.stack)).batch⟩) :
    (fullArgument setup guest).Relation statement witness := by
  obtain ⟨debt, stack, checks⟩ := live_relation setup guest statement witness known fresh
  have inputs := batch_inputs_true setup guest statement.public _ checks carried noEscape
  refine ⟨⟨fresh, carried, debt, stack, checks⟩, ?_⟩
  intro pair member
  obtain ⟨child, childMember, rfl⟩ := List.mem_map.mp member
  have freshMember : child.emitted ∈ Batch.claims
      (guest.read (setup.base.stack.interpret witness.stack)).batchInputs := by
    apply List.mem_flatMap.mpr
    exact ⟨⟨child.statement, child.emitted⟩, List.mem_map.mpr ⟨child, childMember, rfl⟩,
      List.mem_cons_self⟩
  have carriedMember : child.statement.carried ∈ Batch.claims
      (guest.read (setup.base.stack.interpret witness.stack)).batchInputs := by
    apply List.mem_flatMap.mpr
    exact ⟨⟨child.statement, child.emitted⟩, List.mem_map.mpr ⟨child, childMember, rfl⟩,
      List.mem_cons_of_mem _ List.mem_cons_self⟩
  exact ⟨checks.1 child childMember, inputs _ freshMember, inputs _ carriedMember⟩

/-- The exact selected-key batching CI sum bounds any escape on the produced path. -/
theorem batchEscape_bound (setup : Setup) {Coins : Type} [SampleableType Coins]
    (A : Coins → Batch.Transcript setup) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[BatchEscape setup (A c)] ≤ Batch.ciError setup A := by
  refine (prEvent_exists_finset_le (Finset.range (setup.variables + 1))
    ($ᵗ Coins : ProbComp Coins) _).trans ?_
  unfold Batch.ciError
  apply Finset.sum_le_sum
  intro rank _
  rw [CorrelationIntractable.reductionAdversary_winProb, prEvent_map]

/-- Every bounded derived adversary avoids its batching escape at these same explicit coins. -/
def NoBatchEscape (setup : Setup) (guest : GuestInterface setup)
    (X : Extractors) (fallback : NodeStatement setup × Proof setup) {Coins : Type}
    [SampleableType Coins] (A : Coins → NodeStatement setup × Proof setup)
    (depth fanout : ℕ) (c : Coins) : Prop :=
  ∀ path ∈ Generic.paths fanout depth,
    ¬ BatchEscape setup (batchAdversary setup guest
      (Generic.derivedAdversary (argument setup guest) (extractorFamily setup X) fallback A path) X c)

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
          (Generic.treeExtractor (argument setup guest) (extractorFamily setup X) fallback depth A c)] ≤
      ∑ path ∈ Generic.paths fanout depth,
        oneLevelError setup
          (Generic.derivedAdversary (argument setup guest) (extractorFamily setup X) fallback A path) X := by
  exact Interaction.Oracle.Security.Recursion.knowledgeSoundness
    (extractorFamily setup X) (knowledgeBound setup guest correct X) fallback A depth fanout fanoutBound

set_option smartUnfolding true

/-- Pairing a list with its indexed map checks each original occurrence in order. -/
theorem forall₂_zipIdx_map {α β : Type} (relation : α → β → Prop) (xs : List α)
    (f : α × ℕ → β) : List.Forall₂ relation xs (xs.zipIdx.map f) ↔
      ∀ x ∈ xs.zipIdx, relation x.1 (f x) := by
  calc
    _ ↔ List.Forall₂ relation (xs.zipIdx.map Prod.fst) (xs.zipIdx.map f) := by
      rw [List.zipIdx_map_fst]
    _ ↔ _ := by rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]

/-- True root claims discharge a deferred extracted tree using only its one-level relations and
absence of batching escapes at the actual derived witnesses. -/
theorem accumulation_deep (setup : Setup) (guest : GuestInterface setup)
    (ext : Generic.ExtractorFamily (NodeStatement setup) (Proof setup) (Witness setup))
    (fallback : NodeStatement setup × Proof setup) {Coins : Type} [SampleableType Coins]
    (A : Coins → NodeStatement setup × Proof setup) (depth fanout : ℕ) (c : Coins)
    (fanoutBound : ∀ s w, (argument setup guest).Relation s w →
      ((argument setup guest).children w).length ≤ fanout)
    (deep : Generic.Deep (argument setup guest) depth (A c).1
      (Generic.treeExtractor (argument setup guest) ext fallback depth A c))
    (fresh : (A c).1.emitted.True) (carried : (A c).1.public.carried.True)
    (noEscape : ∀ path ∈ Generic.paths fanout depth,
      let witness := ext (Generic.derivedAdversary (argument setup guest) ext fallback A path) c
      ¬ BatchEscape setup ⟨(guest.read (setup.base.stack.interpret witness.stack)).batchInputs,
        (guest.read (setup.base.stack.interpret witness.stack)).batch⟩) :
    Generic.Deep (fullArgument setup guest) depth (A c).1
      (Generic.treeExtractor (argument setup guest) ext fallback depth A c) := by
  classical
  induction depth generalizing A with
  | zero =>
      change (argument setup guest).Relation (A c).1 (ext A c) at deep
      change (fullArgument setup guest).Relation (A c).1 (ext A c)
      exact full_relation setup guest (A c).1 (ext A c) deep fresh carried
        (noEscape [] (Interaction.Oracle.Security.Recursion.nil_mem_paths fanout 0))
  | succ depth ih =>
      obtain ⟨known, childrenDeep⟩ :=
        (Interaction.Oracle.Security.Recursion.deep_succ_treeExtractor (argument := argument setup guest) ext fallback depth A c).mp deep
      have full := full_relation setup guest (A c).1 (ext A c) known fresh carried
        (noEscape [] (Interaction.Oracle.Security.Recursion.nil_mem_paths fanout (depth + 1)))
      have sameChildren : (fullArgument setup guest).children (ext A c) =
          (argument setup guest).children (ext A c) := by
        change _ = if (ext A c).debt then [] else _
        rw [full.1.2.2.1]
        rfl
      change (fullArgument setup guest).Relation (A c).1 (ext A c) ∧ _
      refine ⟨full, ?_⟩
      rw [sameChildren]
      apply (forall₂_zipIdx_map _ _ _).mpr
      intro child member
      refine ⟨rfl, ?_⟩
      have selected := Interaction.Oracle.Security.Recursion.childAdversary_of_mem_zipIdx
        (argument := argument setup guest) ext fallback A c child member
      have childFull := full.2 child.1 (sameChildren.symm ▸ List.fst_mem_of_mem_zipIdx member)
      rw [← selected] at childFull ⊢
      apply ih (Interaction.Oracle.Security.Recursion.childAdversary (argument setup guest) ext fallback A child.2)
        (by simpa only [selected] using childrenDeep child member) childFull.2.1 childFull.2.2
      intro path pathMember
      have index : child.2 < fanout := (List.snd_lt_of_mem_zipIdx member).trans_le
        (fanoutBound _ _ known)
      exact noEscape (child.2 :: path)
        (Interaction.Oracle.Security.Recursion.cons_mem_paths index pathMember)


set_option smartUnfolding false

/-- Root truth and the absence of batching escapes discharge every live node's carried and fresh
claims, remove all debt stops, and give full child verification, including at depth-zero leaves. -/
theorem accumulation_tree (setup : Setup) (guest : GuestInterface setup) (X : Extractors)
    (fallback : NodeStatement setup × Proof setup) {Coins : Type} [SampleableType Coins]
    (A : Coins → NodeStatement setup × Proof setup) (depth fanout : ℕ) (c : Coins)
    (fanoutBound : ∀ s w, (argument setup guest).Relation s w →
      ((argument setup guest).children w).length ≤ fanout)
    (deep : Generic.Deep (argument setup guest) depth (A c).1
      (Generic.treeExtractor (argument setup guest) (extractorFamily setup X) fallback depth A c))
    (fresh : (A c).1.emitted.True) (carried : (A c).1.public.carried.True)
    (noEscape : NoBatchEscape setup guest X fallback A depth fanout c) :
    Generic.Deep (fullArgument setup guest) depth (A c).1
      (Generic.treeExtractor (argument setup guest) (extractorFamily setup X) fallback depth A c) := by
  refine accumulation_deep setup guest (extractorFamily setup X) fallback A
    depth fanout c fanoutBound deep fresh carried ?_
  intro path member
  simpa only [extractorFamily, extractWitness, batchAdversary] using noEscape path member

set_option smartUnfolding false

/-- A checked deferred proof with a true emitted claim passes the original compiled verifier. -/
theorem deferred_true_full (setup : Setup) (statement : Statement setup) (proof : Proof setup)
    (claim : Claim setup) (checked : verifyDeferred setup statement proof = some claim)
    (truth : claim.True) :
    Compiled.verify (setup.params statement.publicInput) setup.bytecode proof.compiled := by
  exact ((verifyDeferred_iff setup statement proof).mpr ⟨claim, checked, truth⟩).1

/-- A live full-relation node represents a valid execution of this same physical stack. -/
theorem fullNode_execution (setup : Setup) (guest : GuestInterface setup)
    (statement : NodeStatement setup) (witness : Witness setup)
    (known : (fullArgument setup guest).Relation statement witness) :
    ∃ trace : Trace setup.program,
      ValidExecution setup.program statement.public.publicInput trace ∧
      Arithmetization.AssignmentRepresents
        (setup.base.stack.interpret witness.stack).execution trace := by
  exact Arithmetization.constraints_to_execution setup.wellFormed
    (Compose.stackValid_satisfiedBy setup.base.stack statement.public.publicInput _
      ((Compose.inputState_iff (setup.params statement.public.publicInput) _).mp known.1.2.2.2.1))

set_option smartUnfolding true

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

/-- Every published slot is filled by a matching supporting occurrence. -/
theorem CoverageTable.published_mem (table : CoverageTable) (published support : List SignatureClaim)
    (valid : table.Valid published support) (claim : SignatureClaim) (member : claim ∈ published) :
    claim ∈ support := by
  obtain ⟨slot, bound, equal⟩ := List.mem_iff_getElem.mp member
  have assigned := valid.2.2.2 slot (by simp only [List.length_append]; omega)
  obtain ⟨i, index, value⟩ := List.mem_iff_getElem.mp assigned
  obtain ⟨chosen, selected, matching⟩ := valid.2.2.1 i (by rw [← valid.1]; exact index)
  have same : chosen = slot := by
    simpa only [List.getElem?_eq_getElem index, value, Option.some.injEq] using selected.symm
  subst chosen
  have publicSlot : (published ++ table.extras)[slot]? = some claim := by
    rw [List.getElem?_append_left bound, List.getElem?_eq_getElem bound, equal]
  have supporting : support[i]? = some claim := matching.symm.trans publicSlot
  exact List.mem_of_getElem? supporting

/-- A paired occurrence has a related occurrence on the other side. -/
theorem paired_member {α β : Type} {relation : α → β → Prop} {xs : List α} {ys : List β}
    (paired : List.Forall₂ relation xs ys) (x : α) (member : x ∈ xs) :
    ∃ y ∈ ys, relation x y := by
  induction paired with
  | nil => exact (List.not_mem_nil member).elim
  | cons related paired ih =>
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨_, List.mem_cons_self, related⟩
      · obtain ⟨y, hy, related⟩ := ih member
        exact ⟨y, List.mem_cons_of_mem _ hy, related⟩

/-- Supporting occurrences justify a parent's publications through paired covered child trees. -/
theorem support_covered (setup : Setup) (guest : GuestInterface setup)
    (published : Statement setup → List SignatureClaim) (raw : GuestData setup → List RawSignature)
    (valid : SignatureClaim → ByteArray → Prop) (depth : ℕ) (statement : NodeStatement setup)
    (witness : Witness setup) (subtrees : List (NodeStatement setup × Generic.WitnessTree (NodeStatement setup) (Witness setup)))
    (rawValid : ∀ signature ∈ raw (guest.read (setup.base.stack.interpret witness.stack)),
      valid signature.claim signature.bytes)
    (support : ∀ claim ∈ published statement.public,
      claim ∈ (raw (guest.read (setup.base.stack.interpret witness.stack))).map RawSignature.claim ++
        (guest.read (setup.base.stack.interpret witness.stack)).children.flatMap (fun child => published child.statement))
    (paired : List.Forall₂ (fun child subtree => child.1 = subtree.1 ∧
      Generic.Deep (fullArgument setup guest) depth child.1 subtree.2)
      (childPairs (guest.read (setup.base.stack.interpret witness.stack))) subtrees)
    (childrenCovered : ∀ subtree ∈ subtrees, ∀ claim ∈ published subtree.1.public,
      Covered setup guest published raw valid depth subtree.2 claim) :
    ∀ claim ∈ published statement.public,
      Covered setup guest published raw valid (depth + 1) (.node witness subtrees) claim := by
  intro claim member
  rcases List.mem_append.mp (support claim member) with direct | child
  · obtain ⟨signature, signatureMember, same⟩ := List.mem_map.mp direct
    exact Or.inl ⟨signature, signatureMember, same, same ▸ rawValid signature signatureMember⟩
  · obtain ⟨child, childMember, claimMember⟩ := List.mem_flatMap.mp child
    obtain ⟨subtree, subtreeMember, same, _⟩ := paired_member paired
      (⟨⟨child.statement, child.emitted⟩, child.proof⟩)
      (List.mem_map.mpr ⟨child, childMember, rfl⟩)
    have publishedMember : claim ∈ published subtree.1.public := same ▸ claimMember
    exact Or.inr ⟨subtree, subtreeMember, publishedMember,
      childrenCovered subtree subtreeMember claim publishedMember⟩

/-- Occurrence-slot coverage propagates through the fully verified tree to a closed frontier. -/
theorem coverage_propagates (setup : Setup) (guest : GuestInterface setup) (depth : ℕ)
    (statement : NodeStatement setup)
    (tree : Generic.WitnessTree (NodeStatement setup) (Witness setup))
    (deep : Generic.Deep (fullArgument setup guest) depth statement tree)
    (closed : FrontierClosed setup guest depth statement tree) :
    TreeGood setup guest depth statement tree := by
  refine ⟨deep, ?_⟩
  induction depth generalizing statement tree with
  | zero =>
      cases tree with
      | node witness subtrees =>
          have checks := deep.1.2.2.2.2
          refine ⟨?_, ?_, trivial⟩
          · intro claim member
            obtain ⟨signature, signatureMember, same⟩ := List.mem_map.mp (closed.1 claim member)
            exact Or.inl ⟨signature, signatureMember, same, same ▸ checks.2.1 signature signatureMember⟩
          · intro claim member
            obtain ⟨signature, signatureMember, same⟩ := List.mem_map.mp (closed.2 claim member)
            exact Or.inl ⟨signature, signatureMember, same, same ▸ checks.2.2.1 signature signatureMember⟩
  | succ depth ih =>
      cases tree with
      | node witness subtrees =>
          have checks := deep.1.1.2.2.2.2
          have childCoverage : ∀ subtree ∈ subtrees,
              PublicationsCovered setup guest depth subtree.1 subtree.2 := by
            intro subtree member
            obtain ⟨child, _, same, childDeep⟩ := paired_member deep.2.flip subtree member
            exact ih subtree.1 subtree.2 (same ▸ childDeep) (closed subtree member)
          refine ⟨?_, ?_, childCoverage⟩
          · exact support_covered setup guest Statement.xmss GuestData.xmss guest.XmssValid
              depth statement witness subtrees checks.2.1
              (fun claim member => CoverageTable.published_mem _ _ _ checks.2.2.2.1 claim member) deep.2
              (fun subtree member => by
                rcases subtree with ⟨s, tree⟩
                cases tree with
                | node w trees =>
                    have covered := childCoverage (s, .node w trees) member
                    rw [PublicationsCovered.eq_def] at covered
                    exact covered.1)
          · exact support_covered setup guest Statement.sphincs GuestData.sphincs guest.SphincsValid
              depth statement witness subtrees checks.2.2.1
              (fun claim member => CoverageTable.published_mem _ _ _ checks.2.2.2.2.1 claim member) deep.2
              (fun subtree member => by
                rcases subtree with ⟨s, tree⟩
                cases tree with
                | node w trees =>
                    have covered := childCoverage (s, .node w trees) member
                    rw [PublicationsCovered.eq_def] at covered
                    exact covered.2.1)

set_option smartUnfolding false

/-- Compiled statement-uniform CI on the recursive statement/proof carrier.
The bound depends on the complete derived adversary, including its evaluation hint. -/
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
        (Generic.treeExtractor (argument setup guest) (extractorFamily setup X) fallback depth
          (rootAdversary setup A) c)] ≤
    (∑ path ∈ Generic.paths fanout depth,
      oneLevelError setup (Generic.derivedAdversary (argument setup guest) (extractorFamily setup X)
        fallback (rootAdversary setup A) path) X) +
    ∑ path ∈ Generic.paths fanout depth,
      Batch.ciError setup (batchAdversary setup guest
        (Generic.derivedAdversary (argument setup guest) (extractorFamily setup X)
          fallback (rootAdversary setup A) path) X) := by
  classical
  let root := rootAdversary setup A
  let ext : Generic.ExtractorFamily (NodeStatement setup) (Proof setup) (Witness setup) :=
    extractorFamily setup X
  let deferredBad := fun c => (argument setup guest).verify (root c).1 (root c).2 ∧
    ¬ Generic.Deep (argument setup guest) depth (root c).1
      (Generic.treeExtractor (argument setup guest) ext fallback depth root c)
  let batchBad := fun c => ∃ path ∈ Generic.paths fanout depth,
    BatchEscape setup (batchAdversary setup guest
      (Generic.derivedAdversary (argument setup guest) ext fallback root path) X c)
  refine (prEvent_mono ($ᵗ Coins : ProbComp Coins) _ (fun c => deferredBad c ∨ batchBad c) ?_).trans
    ((prEvent_or_le _ _ _).trans (add_le_add
      (deferredTreeSoundness setup guest correct X fallback root depth fanout fanoutBound) ?_))
  · intro c bad
    obtain ⟨verified, fresh, carried⟩ := rootAdversary_verifies setup guest A c bad.1
    by_cases deep : Generic.Deep (argument setup guest) depth (root c).1
        (Generic.treeExtractor (argument setup guest) ext fallback depth root c)
    · right
      by_contra noBatch
      exact bad.2 (accumulation_tree setup guest X fallback root depth fanout c
        fanoutBound deep fresh carried (fun path member escape => noBatch ⟨path, member, escape⟩))
    · exact Or.inl ⟨verified, deep⟩
  · exact (prEvent_exists_finset_le (Generic.paths fanout depth) ($ᵗ Coins : ProbComp Coins) _).trans
      (Finset.sum_le_sum fun path _ => batchEscape_bound setup
        (batchAdversary setup guest (Generic.derivedAdversary (argument setup guest) ext fallback root path) X))

/-- Unconditional recursive aggregation bound at explicitly derived adversaries. Closed-frontier
coverage is needed because an arbitrary truncation may omit a legitimate deeper signature check. -/
theorem knowledgeSoundness (setup : Setup) (guest : GuestInterface setup)
    (correct : GuestCorrect guest) (X : Extractors)
    (fallback : NodeStatement setup × Proof setup) {Coins : Type} [SampleableType Coins]
    (A : Coins → Statement setup × Proof setup) (depth fanout : ℕ)
    (fanoutBound : ∀ s w, (argument setup guest).Relation s w →
      ((argument setup guest).children w).length ≤ fanout) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      rootAccepted setup (A c).1 (A c).2 ∧
      ¬ (Generic.Deep (fullArgument setup guest) depth (rootAdversary setup A c).1
        (Generic.treeExtractor (argument setup guest) (extractorFamily setup X) fallback depth
          (rootAdversary setup A) c) ∧
        (FrontierClosed setup guest depth (rootAdversary setup A c).1
          (Generic.treeExtractor (argument setup guest) (extractorFamily setup X) fallback depth
            (rootAdversary setup A) c) →
          PublicationsCovered setup guest depth (rootAdversary setup A c).1
            (Generic.treeExtractor (argument setup guest) (extractorFamily setup X) fallback depth
              (rootAdversary setup A) c)))] ≤
    (∑ path ∈ Generic.paths fanout depth,
      oneLevelError setup (Generic.derivedAdversary (argument setup guest) (extractorFamily setup X)
        fallback (rootAdversary setup A) path) X) +
    ∑ path ∈ Generic.paths fanout depth,
      Batch.ciError setup (batchAdversary setup guest
        (Generic.derivedAdversary (argument setup guest) (extractorFamily setup X)
          fallback (rootAdversary setup A) path) X) := by
  refine (prEvent_mono ($ᵗ Coins : ProbComp Coins) _ _ ?_).trans
    (executionTreeSoundness setup guest correct X fallback A depth fanout fanoutBound)
  intro c bad
  refine ⟨bad.1, fun deep => bad.2 ⟨deep, ?_⟩⟩
  intro closed
  exact (coverage_propagates setup guest depth _ _ deep closed).2

/-- The three named cryptographic assumptions replace every exact probability by its budget,
with node, compiled-rank and extracted-batching adversaries retained explicitly. -/
theorem knowledgeSoundness_of_assumptions (setup : Setup) (guest : GuestInterface setup)
    (correct : GuestCorrect guest) (X : Extractors)
    (fallback : NodeStatement setup × Proof setup) {Coins : Type} [SampleableType Coins]
    (A : Coins → Statement setup × Proof setup) (depth fanout : ℕ)
    (fanoutBound : ∀ s w, (argument setup guest).Relation s w →
      ((argument setup guest).children w).length ≤ fanout)
    (ε : NodeAdversary Coins (List K) Commit.Digest → ℝ≥0∞)
    (εr : (Coins → NodeStatement setup × Proof setup) → ℕ → ℝ≥0∞)
    (εb : (Coins → Batch.Transcript setup) → ℝ≥0∞)
    (nodes : Compiled.KeccakNodeExtractable X ε)
    (ci : LeanVmCIRel setup X εr) (batch : Batch.BatchCI setup εb) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      rootAccepted setup (A c).1 (A c).2 ∧
      ¬ (Generic.Deep (fullArgument setup guest) depth (rootAdversary setup A c).1
        (Generic.treeExtractor (argument setup guest) (extractorFamily setup X) fallback depth
          (rootAdversary setup A) c) ∧
        (FrontierClosed setup guest depth (rootAdversary setup A c).1
          (Generic.treeExtractor (argument setup guest) (extractorFamily setup X) fallback depth
            (rootAdversary setup A) c) →
          PublicationsCovered setup guest depth (rootAdversary setup A c).1
            (Generic.treeExtractor (argument setup guest) (extractorFamily setup X) fallback depth
              (rootAdversary setup A) c)))] ≤
    (∑ path ∈ Generic.paths fanout depth,
      let Ap := Generic.derivedAdversary (argument setup guest) (extractorFamily setup X)
        fallback (rootAdversary setup A) path
      (∑ position ∈ Compiled.merklePositions setup.base.schedule setup.base.initialRowWords,
        ε (Compiled.nodeAdversary setup.base (fun c => (Ap c).2.compiled) X position)) +
      ∑ rank ∈ Finset.range (Compiled.count setup.base), εr Ap rank) +
    ∑ path ∈ Generic.paths fanout depth,
      εb (batchAdversary setup guest
        (Generic.derivedAdversary (argument setup guest) (extractorFamily setup X)
          fallback (rootAdversary setup A) path) X) := by
  refine (knowledgeSoundness setup guest correct X fallback A depth fanout fanoutBound).trans
    (add_le_add (Finset.sum_le_sum fun path _ => ?_) (Finset.sum_le_sum fun path _ => batch _))
  apply add_le_add
  · exact Finset.sum_le_sum fun position _ => nodes _
  · exact Finset.sum_le_sum fun rank member => ci _ rank (Finset.mem_range.mp member)

end LeanVmSecurity.Recursion
