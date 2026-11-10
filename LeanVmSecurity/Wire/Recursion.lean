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
def daBound : DaPublication → Bool
  | .none => true
  | .digest _ => false
  | .some claim => claim.challenge ==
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
    match parseAnnounced setup.program setup.choices bytes with
    | none => false
    | some parsed =>
      decide (statement.announcement = parsed.announcement.val) &&
        check (setupData (parsed.announcement.params setup.choices ⟨fun _ => 0⟩))
          setup.bytecode statement.publicInput parsed.body

end

/-- Total typed root parsing; the supplied fixed body only totalizes rejected proof bytes. -/
def parsedRoot (setup : Setup) (fallback : Proof setup) (statement : Statement setup)
    (bytes : ProofBytes) : Proof setup :=
  match parseAnnounced setup.program setup.choices bytes with
  | none => fallback
  | some parsed =>
    ⟨parsed.announcement, ⟨
      (compiled (setupData (parsed.announcement.params setup.choices ⟨fun _ => 0⟩))
        setup.bytecode statement.publicInput parsed.body).2, 0⟩⟩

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
  obtain ⟨native, wire⟩ := Bool.and_eq_true_iff.mp accepted
  cases parsedEq : parseAnnounced setup.program setup.choices (A c).2 with
  | none => simp only [verifyRootBytes, parsedEq, Bool.and_false, Bool.false_eq_true] at accepted
  | some parsed =>
    have checks : (A c).1.announcement = parsed.announcement.val ∧
        check (setupData (parsed.announcement.params setup.choices ⟨fun _ => 0⟩))
          setup.bytecode (A c).1.publicInput parsed.body = true := by
      simpa only [parsedEq, Bool.and_eq_true, decide_eq_true_eq] using wire
    have verified := (check_iff (parsed.announcement.params setup.choices (A c).1.publicInput)
      setup.bytecode parsed.body).mp checks.2
    have eta : compiled (setupData (parsed.announcement.params setup.choices (A c).1.publicInput))
        setup.bytecode (A c).1.publicInput parsed.body =
      ⟨PUnit.unit, (compiled (setupData (parsed.announcement.params setup.choices (A c).1.publicInput))
        setup.bytecode (A c).1.publicInput parsed.body).2⟩ := by
      cases compiled (setupData (parsed.announcement.params setup.choices (A c).1.publicInput))
        setup.bytecode (A c).1.publicInput parsed.body with
      | mk statement proof => cases statement; rfl
    rw [eta] at verified
    simp only [parsedAdversary, parsedRoot, parsedEq]
    change (A c).1.announcement = parsed.announcement.val ∧
      Compiled.verify (parsed.announcement.params setup.choices (A c).1.publicInput) setup.bytecode
        ⟨PUnit.unit, (compiled (setupData (parsed.announcement.params setup.choices ⟨fun _ => 0⟩))
          setup.bytecode (A c).1.publicInput parsed.body).2⟩ ∧ _
    exact ⟨checks.1, verified, of_decide_eq_true (Bool.and_eq_true_iff.mp native).2⟩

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

/-- Four tree assumptions charge one byte adversary and additive extraction without path sums. -/
theorem knowledgeSoundness_of_assumptions (setup : Setup) (guest : GuestInterface setup)
    (correct : GuestCorrect guest) (X : Extractors)
    (fallback : NodeStatement setup × Proof setup) (parseFallback : Proof setup) {Coins : Type} [SampleableType Coins]
    (A : Coins → Statement setup × ProofBytes) (depth fanout : ℕ)
    (fanoutBound : ∀ s w, (argument setup guest).Relation s w →
      ((argument setup guest).children w).length ≤ fanout)
    (ε_node ε_witness ε_query ε_batch : TreeAdversary setup Coins → ℝ≥0∞)
    (nodes : TreeNodeExtractable setup guest X fallback ε_node)
    (ci : TreeWitnessCI setup guest X fallback ε_witness)
    (query : TreeQueryRel setup guest X fallback ε_query)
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
    ε_node B + ε_witness B + ε_query B + ε_batch B := by
  refine (prEvent_mono ($ᵗ Coins : ProbComp Coins) _ _ ?_).trans
    (Recursion.knowledgeSoundness_of_assumptions setup guest correct X fallback
      (parsedAdversary setup parseFallback A) depth fanout fanoutBound ε_node ε_witness ε_query ε_batch nodes ci query batch)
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
    (εw εq : (Coins → NodeStatement setup × Proof setup) → ℕ → ℝ≥0∞)
    (εb : (Coins → Batch.Transcript setup) → ℝ≥0∞)
    (nodes : Compiled.KeccakNodeExtractable X ε)
    (ci : LeanVmWitnessCI setup X εw) (query : LeanVmQueryRel setup X εq) (batch : Batch.BatchCI setup εb) :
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
      (∑' position : Compiled.Indexed.PositionIndex (compiledFamily setup) (compiledAdversary setup Ap),
        ε (Compiled.Indexed.nodeAdversary (compiledFamily setup) (compiledAdversary setup Ap) X position.val.1 position.val.2)) +
      (∑' rank : Compiled.Indexed.RankIndex (compiledFamily setup) (compiledAdversary setup Ap), εw Ap rank.val) +
      ∑' rank : Compiled.Indexed.RankIndex (compiledFamily setup) (compiledAdversary setup Ap), εq Ap rank.val) +
    ∑ path ∈ Generic.paths fanout depth,
      εb (batchAdversary setup guest
        (Generic.derivedAdversary (argument setup guest) (extractorFamily setup X)
          fallback (rootAdversary setup (parsedAdversary setup parseFallback A)) path) X) := by
  refine (prEvent_mono ($ᵗ Coins : ProbComp Coins) _ _ ?_).trans
    (Recursion.knowledgeSoundness_per_path_of_assumptions setup guest correct X fallback
      (parsedAdversary setup parseFallback A) depth fanout fanoutBound ε εw εq εb nodes ci query batch)
  intro c bad
  exact ⟨parsedAdversary_accepted setup parseFallback A c bad.1, bad.2⟩

end LeanVmSecurity.Wire.Recursive
