/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Wire.Soundness
public import LeanVmSecurity.Recursion.Soundness

/-! Production root checks and same-coins recursive soundness for root proof bytes. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

@[expose] public section
namespace LeanVmSecurity.Wire.Recursive
open LeanVmSecurity LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Recursion
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp
open MixedMerkleTree.Knowledge (ExtractorMap NodeAdversary)
open scoped ENNReal

section

/-- Strictly increasing fixed-width claim keys, excluding every duplicate. -/
def claimsOrdered : List SignatureClaim → Bool
  | [] | [_] => true
  | first :: second :: rest => decide (first.orderKey < second.orderKey) &&
      claimsOrdered (second :: rest)

/-- The final verifier derives the DA challenge from the root and the membership label. -/
def daBound : Option DaClaim → Bool
  | none => true
  | some claim => claim.challenge ==
      (Transcript.squeeze (Transcript.seedDigests
        (Commit.hash "leanDA/rs-membership/v1".toUTF8) claim.root)).1

/-- Final native statement checks: bounded strict signer lists, DA binding and carried evaluation. -/
def nativeCheck (setup : Setup) (statement : Statement setup) : Bool :=
  decide (statement.xmss.length + statement.sphincs.length < 2 ^ 16) &&
    claimsOrdered statement.xmss && claimsOrdered statement.sphincs && daBound statement.da &&
    decide (setup.bytecodeMle statement.carried.point = statement.carried.value)

/-- Root verification uses the padded statement digest, the byte verifier and native claim check. -/
def verifyRootBytes (setup : Setup) (statement : Statement setup) (bytes : ProofBytes) : Bool :=
  nativeCheck setup statement &&
    verifyBytes (setupData setup.base) (setupBytes (setupData setup.base)) (publicInputBytes statement.publicInput)
      setup.bytecode bytes

end

/-- Total typed root parsing; the supplied fixed body only totalizes rejected proof bytes. -/
def parsedRoot (setup : Setup) (fallback : Proof setup) (statement : Statement setup)
    (bytes : ProofBytes) : Proof setup :=
  match parse (setupData setup.base) bytes with
  | none => fallback
  | some body => ⟨(compiled (setupData setup.base) setup.bytecode statement.publicInput body).2, 0⟩

/-- The byte adversary's root statement and proof on the identical explicit coins. -/
def parsedAdversary (setup : Setup) (fallback : Proof setup) {Coins : Type}
    (A : Coins → Statement setup × ProofBytes) : Coins → Statement setup × Proof setup :=
  fun c => ((A c).1, parsedRoot setup fallback (A c).1 (A c).2)

/-- Every accepted root byte proof passes typed root acceptance with its native carried claim. -/
theorem parsedAdversary_accepted (setup : Setup) (fallback : Proof setup) {Coins : Type}
    (A : Coins → Statement setup × ProofBytes) (c : Coins)
    (accepted : verifyRootBytes setup (A c).1 (A c).2 = true) :
    rootAccepted setup (parsedAdversary setup fallback A c).1
      (parsedAdversary setup fallback A c).2 := by
  have input := statementInput_of_parse (parsePublicInput_bytes (A c).1.publicInput)
  obtain ⟨native, wire⟩ := Bool.and_eq_true_iff.mp accepted
  have transfer := verifyBytes_acceptance setup.base (setupBytes (setupData setup.base))
    (publicInputBytes (A c).1.publicInput) setup.bytecode (A c).2 wire
  rw [input] at transfer
  obtain ⟨body, parsed, verified⟩ := transfer
  change Compiled.verify (setup.params (A c).1.publicInput) setup.bytecode
    (compiled (setupData setup.base) setup.bytecode (A c).1.publicInput body) at verified
  have eta : compiled (setupData setup.base) setup.bytecode (A c).1.publicInput body =
      ⟨PUnit.unit, (compiled (setupData setup.base) setup.bytecode (A c).1.publicInput body).2⟩ := by
    cases compiled (setupData setup.base) setup.bytecode (A c).1.publicInput body with
    | mk statement proof => cases statement; rfl
  rw [eta] at verified
  constructor
  · simpa only [parsedAdversary, parsedRoot, parsed, Proof.compiled] using verified
  · have claim : setup.bytecodeMle (A c).1.carried.point = (A c).1.carried.value :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp native).2
    exact claim

/-- One byte adversary runs once and charges additive extraction in the complete tree game. -/
theorem knowledgeSoundness (setup : Setup) (guest : GuestInterface setup)
    (correct : GuestCorrect guest) (X : Extractors)
    (fallback : NodeStatement setup × Proof setup) (parseFallback : Proof setup) {Coins : Type} [SampleableType Coins]
    (A : Coins → Statement setup × ProofBytes) (depth fanout : ℕ)
    (fanoutBound : ∀ s w, (argument setup guest).Relation s w →
      ((argument setup guest).children w).length ≤ fanout) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      verifyRootBytes setup (A c).1 (A c).2 = true ∧
      ¬ (Generic.Deep (fullArgument setup guest) depth (rootAdversary setup (parsedAdversary setup parseFallback A) c).1
        (Generic.treeExtractor (argument setup guest) (extractorFamily setup X) fallback depth
          (rootAdversary setup (parsedAdversary setup parseFallback A)) c) ∧
        (FrontierClosed setup guest depth (rootAdversary setup (parsedAdversary setup parseFallback A) c).1
          (Generic.treeExtractor (argument setup guest) (extractorFamily setup X) fallback depth
            (rootAdversary setup (parsedAdversary setup parseFallback A)) c) →
          PublicationsCovered setup guest depth (rootAdversary setup (parsedAdversary setup parseFallback A) c).1
            (Generic.treeExtractor (argument setup guest) (extractorFamily setup X) fallback depth
              (rootAdversary setup (parsedAdversary setup parseFallback A)) c)))] ≤
    treeError setup (treeAdversary setup guest X fallback
      (parsedAdversary setup parseFallback A) depth fanout) := by
  refine (prEvent_mono ($ᵗ Coins : ProbComp Coins) _ _ ?_).trans
    (Recursion.knowledgeSoundness setup guest correct X fallback
      (parsedAdversary setup parseFallback A) depth fanout fanoutBound)
  intro c bad
  exact ⟨parsedAdversary_accepted setup parseFallback A c bad.1, bad.2⟩

/-- Three tree assumptions charge one byte adversary and additive extraction without path sums. -/
theorem knowledgeSoundness_of_assumptions (setup : Setup) (guest : GuestInterface setup)
    (correct : GuestCorrect guest) (X : Extractors)
    (fallback : NodeStatement setup × Proof setup) (parseFallback : Proof setup) {Coins : Type} [SampleableType Coins]
    (A : Coins → Statement setup × ProofBytes) (depth fanout : ℕ)
    (fanoutBound : ∀ s w, (argument setup guest).Relation s w →
      ((argument setup guest).children w).length ≤ fanout)
    (ε_node ε_ci ε_batch : TreeAdversary setup Coins → ℝ≥0∞)
    (nodes : TreeNodeExtractable setup guest X fallback ε_node)
    (ci : TreeCIRel setup guest X fallback ε_ci)
    (batch : TreeBatchCI setup guest X fallback ε_batch) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      verifyRootBytes setup (A c).1 (A c).2 = true ∧
      ¬ (Generic.Deep (fullArgument setup guest) depth (rootAdversary setup (parsedAdversary setup parseFallback A) c).1
        (Generic.treeExtractor (argument setup guest) (extractorFamily setup X) fallback depth
          (rootAdversary setup (parsedAdversary setup parseFallback A)) c) ∧
        (FrontierClosed setup guest depth (rootAdversary setup (parsedAdversary setup parseFallback A) c).1
          (Generic.treeExtractor (argument setup guest) (extractorFamily setup X) fallback depth
            (rootAdversary setup (parsedAdversary setup parseFallback A)) c) →
          PublicationsCovered setup guest depth (rootAdversary setup (parsedAdversary setup parseFallback A) c).1
            (Generic.treeExtractor (argument setup guest) (extractorFamily setup X) fallback depth
              (rootAdversary setup (parsedAdversary setup parseFallback A)) c)))] ≤
    let B := treeAdversary setup guest X fallback
      (parsedAdversary setup parseFallback A) depth fanout
    ε_node B + ε_ci B + ε_batch B := by
  refine (prEvent_mono ($ᵗ Coins : ProbComp Coins) _ _ ?_).trans
    (Recursion.knowledgeSoundness_of_assumptions setup guest correct X fallback
      (parsedAdversary setup parseFallback A) depth fanout fanoutBound ε_node ε_ci ε_batch nodes ci batch)
  intro c bad
  exact ⟨parsedAdversary_accepted setup parseFallback A c bad.1, bad.2⟩

/-- Byte-level per-path comparison follows from the tree game by the finite union bound. -/
theorem knowledgeSoundness_per_path (setup : Setup) (guest : GuestInterface setup)
    (correct : GuestCorrect guest) (X : Extractors)
    (fallback : NodeStatement setup × Proof setup) (parseFallback : Proof setup) {Coins : Type} [SampleableType Coins]
    (A : Coins → Statement setup × ProofBytes) (depth fanout : ℕ)
    (fanoutBound : ∀ s w, (argument setup guest).Relation s w →
      ((argument setup guest).children w).length ≤ fanout) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      verifyRootBytes setup (A c).1 (A c).2 = true ∧
      ¬ (Generic.Deep (fullArgument setup guest) depth (rootAdversary setup (parsedAdversary setup parseFallback A) c).1
        (Generic.treeExtractor (argument setup guest) (extractorFamily setup X) fallback depth
          (rootAdversary setup (parsedAdversary setup parseFallback A)) c) ∧
        (FrontierClosed setup guest depth (rootAdversary setup (parsedAdversary setup parseFallback A) c).1
          (Generic.treeExtractor (argument setup guest) (extractorFamily setup X) fallback depth
            (rootAdversary setup (parsedAdversary setup parseFallback A)) c) →
          PublicationsCovered setup guest depth (rootAdversary setup (parsedAdversary setup parseFallback A) c).1
            (Generic.treeExtractor (argument setup guest) (extractorFamily setup X) fallback depth
              (rootAdversary setup (parsedAdversary setup parseFallback A)) c)))] ≤
    (∑ path ∈ Generic.paths fanout depth,
      oneLevelError setup (Generic.derivedAdversary (argument setup guest) (extractorFamily setup X)
        fallback (rootAdversary setup (parsedAdversary setup parseFallback A)) path) X) +
    ∑ path ∈ Generic.paths fanout depth,
      Batch.ciError setup (batchAdversary setup guest
        (Generic.derivedAdversary (argument setup guest) (extractorFamily setup X)
          fallback (rootAdversary setup (parsedAdversary setup parseFallback A)) path) X) := by
  refine (prEvent_mono ($ᵗ Coins : ProbComp Coins) _ _ ?_).trans
    (Recursion.knowledgeSoundness_per_path setup guest correct X fallback
      (parsedAdversary setup parseFallback A) depth fanout fanoutBound)
  intro c bad
  exact ⟨parsedAdversary_accepted setup parseFallback A c bad.1, bad.2⟩

/-- Per-node assumptions bound the byte-level per-path comparison. -/
theorem knowledgeSoundness_per_path_of_assumptions (setup : Setup) (guest : GuestInterface setup)
    (correct : GuestCorrect guest) (X : Extractors)
    (fallback : NodeStatement setup × Proof setup) (parseFallback : Proof setup) {Coins : Type} [SampleableType Coins]
    (A : Coins → Statement setup × ProofBytes) (depth fanout : ℕ)
    (fanoutBound : ∀ s w, (argument setup guest).Relation s w →
      ((argument setup guest).children w).length ≤ fanout)
    (ε : NodeAdversary Coins (List K) Commit.Digest → ℝ≥0∞)
    (εr : (Coins → NodeStatement setup × Proof setup) → ℕ → ℝ≥0∞)
    (εb : (Coins → Batch.Transcript setup) → ℝ≥0∞)
    (nodes : Compiled.KeccakNodeExtractable X ε)
    (ci : LeanVmCIRel setup X εr) (batch : Batch.BatchCI setup εb) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      verifyRootBytes setup (A c).1 (A c).2 = true ∧
      ¬ (Generic.Deep (fullArgument setup guest) depth (rootAdversary setup (parsedAdversary setup parseFallback A) c).1
        (Generic.treeExtractor (argument setup guest) (extractorFamily setup X) fallback depth
          (rootAdversary setup (parsedAdversary setup parseFallback A)) c) ∧
        (FrontierClosed setup guest depth (rootAdversary setup (parsedAdversary setup parseFallback A) c).1
          (Generic.treeExtractor (argument setup guest) (extractorFamily setup X) fallback depth
            (rootAdversary setup (parsedAdversary setup parseFallback A)) c) →
          PublicationsCovered setup guest depth (rootAdversary setup (parsedAdversary setup parseFallback A) c).1
            (Generic.treeExtractor (argument setup guest) (extractorFamily setup X) fallback depth
              (rootAdversary setup (parsedAdversary setup parseFallback A)) c)))] ≤
    (∑ path ∈ Generic.paths fanout depth,
      let Ap := Generic.derivedAdversary (argument setup guest) (extractorFamily setup X)
        fallback (rootAdversary setup (parsedAdversary setup parseFallback A)) path
      (∑ position ∈ Compiled.merklePositions setup.base.schedule setup.base.initialRowWords,
        ε (Compiled.nodeAdversary setup.base (fun c => (Ap c).2.compiled) X position)) +
      ∑ rank ∈ Finset.range (Compiled.count setup.base), εr Ap rank) +
    ∑ path ∈ Generic.paths fanout depth,
      εb (batchAdversary setup guest
        (Generic.derivedAdversary (argument setup guest) (extractorFamily setup X)
          fallback (rootAdversary setup (parsedAdversary setup parseFallback A)) path) X) := by
  refine (prEvent_mono ($ᵗ Coins : ProbComp Coins) _ _ ?_).trans
    (Recursion.knowledgeSoundness_per_path_of_assumptions setup guest correct X fallback
      (parsedAdversary setup parseFallback A) depth fanout fanoutBound ε εr εb nodes ci batch)
  intro c bad
  exact ⟨parsedAdversary_accepted setup parseFallback A c bad.1, bad.2⟩

end LeanVmSecurity.Wire.Recursive
