/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.Transcript
public import ArkLib.Interaction.Oracle.Security.Recursion

/-! Standard-model knowledge soundness of the typed Keccak-Merkle compilation. The exact
node and extractor-relative CI probabilities appear in the unconditional bound. Separate named
predicates express the cryptographic assumptions used to bound those probabilities. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

@[expose] public section
namespace LeanVmSecurity.Compiled

open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Arithmetization
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp
open MixedMerkleTree.Knowledge (ExtractorMap NodeAdversary nodeFail)
open scoped ENNReal

noncomputable section

/-- The compiled certificate retains the physical stack and every composed backward map. -/
def certificate {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) :=
  (presentation params).certificate (Compose.certificate params)

/-- The ideal execution selected by the same-coins Merkle word extractor. -/
def extractedPath {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) :=
  StandardBcs.extractedPath (coin params) (A c).2.1 (messages params A X c)

/-- Every terminal carrier is inhabited independently of whether the proof verifies. -/
theorem terminal_nonempty {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p)
    (path : (presentation params).protocol.tree.ExecutionPath) :
    Nonempty (((certificate params).extractor.terminalState path).Witness) := by
  sorry

/-- Terminal truth checks the public equations and WHIR acceptance, independently of the
terminal inhabitant; WHIR's closing carrier is a singleton. -/
theorem terminal_holds_iff {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p)
    (path : (presentation params).protocol.tree.ExecutionPath)
    (witness : ((certificate params).extractor.terminalState path).Witness) :
    ((certificate params).extractor.terminalState path).holds witness ↔
      Compose.Accepts params ((presentation params).originalPath path) := by
  sorry

/-- Choose an arbitrary terminal inhabitant, without inspecting or requiring its knowledge predicate. -/
def terminalWitness {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) :
    ((certificate params).extractor.terminalState (extractedPath params A X c)).Witness :=
  Classical.choice (terminal_nonempty params (extractedPath params A X c))

/-- Without Merkle disagreement, the openings give exactly the extracted word's answers at
all WHIR queried columns, so its parsed composed execution accepts. -/
theorem acceptance_transfer {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins)
    (accepted : openingAccept params (A c)) (agreement : ¬ Disagree params A X c) :
    Compose.Accepts params ((presentation params).originalPath (extractedPath params A X c)) := by
  sorry

/-- The non-interactive verifier checks the statement-seeded duplex table and the authenticated
opening-based verifier predicate. -/
def verify {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (bytecode : ByteArray) (proof : Proof params) : Prop :=
  StandardBcs.verify (fun _ => coin params) (challengeTable params bytecode) (accept params bytecode) proof

/-- The acceptance-transfer hypothesis required by StandardBcs, with its supplied terminal witness. -/
theorem transfer {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (bytecode : ByteArray) {Coins : Type}
    (A : Coins → Proof params) (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins)
    (accepted : verify params bytecode (A c)) (agreement : ¬ Disagree params A X c) :
    ((certificate params).extractor.terminalState (extractedPath params A X c)).holds
      (terminalWitness params A X c) := by
  sorry

/-- The maximum rank is the authored ordered challenge table's length, including grouped
bus fingerprints, OOD vectors and column-query vectors as one move each. -/
def count {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) : ℕ :=
  (Compose.errorTable prog params.layout p params.schedule params.security Compose.openingClaimBound).length

/-- Every normalized compiled path has at most the authored number of challenge moves. -/
theorem challenge_bound {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) :
    StandardBcs.ChallengeBound (Com := Commit.Digest) (fun _ : PUnit => coin params) (count params) := by
  sorry

/-- The exact rank-local CI probability for the fixed duplex table and Merkle message extractor. -/
def ciRel {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (bytecode : ByteArray) {Coins : Type}
    [SampleableType Coins] (A : Coins → Proof params)
    (X : ExtractorMap Coins (List K) Commit.Digest) (rank : ℕ) : ℝ≥0∞ :=
  StandardBcs.ciRel (fun _ => coin params) (fun _ => Compose.inputState params)
    (fun _ => certificate params) A (messages params A X) (challengeTable params bytecode) rank

/-- The composite extractor decodes Merkle words and runs the composed certificate backward. -/
def compositeExtractor {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) : Whir.Table K M :=
  StandardBcs.compositeExtractor (fun _ => coin params) (fun _ => Compose.inputState params)
    (fun _ => certificate params) A (messages params A X) (terminalWitness params A X) c

/-- The unconditional compiled knowledge bound: exact Keccak node failures plus exact
extractor-relative CI escape probabilities. No node-extractability or CI premise is assumed. -/
theorem knowledgeSoundness {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (bytecode : ByteArray) {Coins : Type}
    [SampleableType Coins] (A : Coins → Proof params)
    (X : ExtractorMap Coins (List K) Commit.Digest) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      verify params bytecode (A c) ∧
        ¬ (Compose.inputState params).holds (compositeExtractor params A X c)] ≤
      merkleError params A X + ∑ rank ∈ Finset.range (count params), ciRel params bytecode A X rank := by
  sorry

/-- Node extractability of the fixed Keccak leaf/node primitive for the chosen same-coins
extractor assignment, with an explicit bound for each node adversary. -/
def KeccakNodeExtractable {Coins : Type} [SampleableType Coins]
    (X : ExtractorMap Coins (List K) Commit.Digest)
    (ε : NodeAdversary Coins (List K) Commit.Digest → ℝ≥0∞) : Prop :=
  ∀ B, nodeFail Commit.answer B (X B) ≤ ε B

/-- Extractor-relative CI for leanVM's fixed duplex table, uniformly over explicit-coins proof
producers and every challenge rank below the public setup's count. -/
def LeanVmCIRel {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (bytecode : ByteArray) {Coins : Type}
    [SampleableType Coins] (X : ExtractorMap Coins (List K) Commit.Digest) (εr : ℕ → ℝ≥0∞) : Prop :=
  ∀ (A : Coins → Proof params) rank, rank < count params → ciRel params bytecode A X rank ≤ εr rank

/-- The assumed node and CI bounds yield the sum of their explicit error budgets. -/
theorem knowledgeSoundness_of_assumptions {prog : Semantics.Program} {input : Semantics.PublicInput}
    {M p : ℕ} (params : Compose.Parameters prog input M p) (bytecode : ByteArray) {Coins : Type}
    [SampleableType Coins] (A : Coins → Proof params) (X : ExtractorMap Coins (List K) Commit.Digest)
    (ε : NodeAdversary Coins (List K) Commit.Digest → ℝ≥0∞) (εr : ℕ → ℝ≥0∞)
    (nodes : KeccakNodeExtractable X ε) (ci : LeanVmCIRel params bytecode X εr) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      verify params bytecode (A c) ∧
        ¬ (Compose.inputState params).holds (compositeExtractor params A X c)] ≤
      (∑ position ∈ merklePositions params.schedule, ε (nodeAdversary params A X position)) +
        ∑ rank ∈ Finset.range (count params), εr rank := by
  sorry

/-- Valid knowledge of the composite-extracted physical stack yields a valid execution
represented by the interpretation of that identical stack. -/
theorem extracted_execution {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (wellFormed : WellFormedBytecode prog)
    {Coins : Type} (A : Coins → Proof params) (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins)
    (known : (Compose.inputState params).holds (compositeExtractor params A X c)) :
    ∃ trace : Semantics.Trace prog, Semantics.ValidExecution prog input trace ∧
      AssignmentRepresents (params.stack.interpret (compositeExtractor params A X c)).execution trace := by
  sorry

/-- Acceptance without a represented valid execution has the same unconditional error bound. -/
theorem executionSoundness {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (bytecode : ByteArray)
    (wellFormed : WellFormedBytecode prog) {Coins : Type} [SampleableType Coins]
    (A : Coins → Proof params) (X : ExtractorMap Coins (List K) Commit.Digest) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      verify params bytecode (A c) ∧ ¬ ∃ trace : Semantics.Trace prog,
        Semantics.ValidExecution prog input trace ∧
          AssignmentRepresents (params.stack.interpret (compositeExtractor params A X c)).execution trace] ≤
      merkleError params A X + ∑ rank ∈ Finset.range (count params), ciRel params bytecode A X rank := by
  sorry

/-- A single statement's proof body, separated from the unit statement for Recursion's product interface. -/
abbrev ProofBody {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) :=
  (StandardBcs.compile Commit.Digest (coin params)).tree.ExecutionPath × Openings

/-- Attach the fixed statement to its compiled proof body. -/
def toProof {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (pair : PUnit × ProofBody params) : Proof params :=
  ⟨pair.1, pair.2⟩

/-- The base argument's relation is valid extracted stack knowledge; it has no declared child
proofs. An aggregation guest must supply its own child-reading semantic refinement. -/
def argument {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (bytecode : ByteArray) :
    Recursion.RecursiveRelation PUnit (ProofBody params) (Whir.Table K M) where
  verify statement body := verify params bytecode ⟨statement, body⟩
  localCheck _ := (Compose.inputState params).holds
  children _ := []

/-- The normalized certificate expressed on the base recursive relation's exact input state. -/
def recursionCertificate {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (bytecode : ByteArray) (statement : PUnit) :=
  (certificate params).changeInputState ((argument params bytecode).knowledgeState statement)
    (Equiv.refl _) (by sorry)

/-- Transport the same terminal witness across the recursive input-state identification. -/
def recursionTerminalWitness {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (bytecode : ByteArray) {Coins : Type}
    (A : Coins → PUnit × ProofBody params) (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) :
    ((recursionCertificate params bytecode (A c).1).extractor.terminalState
      (extractedPath params (fun c => toProof params (A c)) X c)).Witness :=
  ((certificate params).extractor.terminalWitnessEquiv
    ((argument params bytecode).knowledgeState (A c).1) (Equiv.refl _)
      (extractedPath params (fun c => toProof params (A c)) X c)).symm
        (terminalWitness params (fun c => toProof params (A c)) X c)

/-- Uniform node extractor assignments provide a one-level KnowledgeBound through ArkLib's
StandardBcs adapter. Its error is disagreement probability plus the exact rank-local CI sum. -/
def knowledgeBound {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (bytecode : ByteArray)
    (X : {Coins : Type} → [SampleableType Coins] → ExtractorMap Coins (List K) Commit.Digest) :
    Recursion.KnowledgeBound (argument params bytecode) :=
  Recursion.KnowledgeBound.of_standardBcs (argument params bytecode) (fun _ => coin params)
    (recursionCertificate params bytecode) (challengeTable params bytecode) (accept params bytecode)
    (toProof params) (fun _ => rfl) (fun _ => Iff.rfl)
    (fun A c => messages params (fun c => toProof params (A c)) X c)
    (fun A c => recursionTerminalWitness params bytecode A X c)
    (fun A c => Disagree params (fun c => toProof params (A c)) X c)
    (by sorry) (count params) (challenge_bound params)

end
end LeanVmSecurity.Compiled
