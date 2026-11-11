/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Wire.Announcement
public import LeanVmSecurity.Compiled.IndexedWitness

/-! Same-coins byte extraction with adversarial announcement and public-input selection. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

@[expose] public section
namespace LeanVmSecurity.Wire
open LeanVmSecurity.Field LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp
open MixedMerkleTree.Knowledge (ExtractorMap)
open scoped ENNReal

/-- The typed byte statement retains its proof's setup announcement and exact public-input bytes. -/
abbrev ByteStatement (prog : Semantics.Program) := Compiled.CheckedAnnouncement prog × ByteArray

/-- The compiled byte family derives all dimensions from the selected announcement. -/
def byteFamily (prog : Semantics.Program) (choices : Instance.JohnsonChoices) :
    Compiled.Indexed.Family (ByteStatement prog) where
  program := prog
  publicInput statement := statementInput statement.2
  parameters statement := ⟨Instance.stackVars prog statement.1.val.layout, Instance.packs statement.1.val.layout,
    statement.1.params choices (statementInput statement.2)⟩

/-- Parsing retains the announcement from the proof; the supplied proof only totalizes rejection. -/
def parsedAdversary (prog : Semantics.Program) (choices : Instance.JohnsonChoices)
    (fallback : Compiled.Indexed.Proof (byteFamily prog choices)) (bytecode : ByteArray)
    {Coins : Type} (A : Coins → ByteArray × ProofBytes) :
    Coins → Compiled.Indexed.Proof (byteFamily prog choices) := fun c =>
  match parseAnnounced prog choices (A c).2 with
  | none => fallback
  | some parsed =>
    ⟨(parsed.announcement, (A c).1),
      (compiled (setupData (parsed.announcement.params choices ⟨fun _ => 0⟩))
        bytecode (statementInput (A c).1) parsed.body).2⟩

/-- Accepted bytes verify at the announcement discovered in that same proof. -/
theorem parsedAdversary_verifies (prog : Semantics.Program) (choices : Instance.JohnsonChoices)
    (fallback : Compiled.Indexed.Proof (byteFamily prog choices)) (bytecode : ByteArray)
    {Coins : Type} (A : Coins → ByteArray × ProofBytes) (c : Coins)
    (accepted : verifyAnnouncedBytes prog choices (A c).1 bytecode (A c).2 = true) :
    Compiled.Indexed.verify Commit.hash (byteFamily prog choices)
      (Compiled.Indexed.challengeTable (byteFamily prog choices) bytecode) bytecode
      (parsedAdversary prog choices fallback bytecode A c) := by
  cases inputEq : parsePublicInput (A c).1 with
  | none => simp only [verifyAnnouncedBytes, inputEq, Bool.false_eq_true] at accepted
  | some input =>
    have projection := statementInput_of_parse inputEq
    cases parsedEq : parseAnnounced prog choices (A c).2 with
    | none => simp only [verifyAnnouncedBytes, inputEq, parsedEq, Bool.false_eq_true] at accepted
    | some parsed =>
      have checked : check (setupData (parsed.announcement.params choices input)) bytecode input parsed.body = true := by
        change check (setupData (parsed.announcement.params choices ⟨fun _ => 0⟩)) bytecode input parsed.body = true
        simpa only [verifyAnnouncedBytes, inputEq, parsedEq] using accepted
      have verified := (check_iff (parsed.announcement.params choices input) bytecode parsed.body).mp checked
      have eta : compiled (setupData (parsed.announcement.params choices input)) bytecode input parsed.body =
          ⟨PUnit.unit, (compiled (setupData (parsed.announcement.params choices input)) bytecode input parsed.body).2⟩ := by
        cases compiled (setupData (parsed.announcement.params choices input)) bytecode input parsed.body with
        | mk statement proof => cases statement; rfl
      rw [eta] at verified
      simp only [parsedAdversary, parsedEq]
      apply (Compiled.Indexed.verify_iff (byteFamily prog choices) bytecode _).mpr
      change Compiled.verify (parsed.announcement.params choices (statementInput (A c).1)) bytecode
        ⟨PUnit.unit, (compiled (setupData (parsed.announcement.params choices ⟨fun _ => 0⟩))
          bytecode (statementInput (A c).1) parsed.body).2⟩
      rw [projection]
      exact verified

/-- Byte-level knowledge soundness covers adversarial setup bytes and varying stack dimensions. -/
theorem knowledgeSoundness (prog : Semantics.Program) (choices : Instance.JohnsonChoices)
    (fallback : Compiled.Indexed.Proof (byteFamily prog choices)) (bytecode : ByteArray)
    {Coins : Type} [SampleableType Coins] (A : Coins → ByteArray × ProofBytes)
    (X : ExtractorMap Coins (List K) Commit.Digest) :
    let family := byteFamily prog choices
    let parsed := parsedAdversary prog choices fallback bytecode A
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      verifyAnnouncedBytes prog choices (A c).1 bytecode (A c).2 = true ∧
        ¬ (Compose.inputState (family.params (parsed c).1)).holds
          (Compiled.Indexed.compositeExtractor Commit.hash family parsed X c)] ≤
      Compiled.Indexed.merkleError family parsed X +
      Compiled.Indexed.witnessError family bytecode parsed X + Compiled.Indexed.queryError family bytecode parsed X := by
  dsimp only
  refine (prEvent_mono ($ᵗ Coins : ProbComp Coins) _ _ ?_).trans
    (Compiled.Indexed.knowledgeSoundness_witness (byteFamily prog choices) bytecode
      (parsedAdversary prog choices fallback bytecode A) X)
  intro c bad
  exact ⟨parsedAdversary_verifies prog choices fallback bytecode A c bad.1, bad.2⟩

/-- Named node and indexed-CI assumptions bound the same announcement-parsing byte adversary. -/
theorem knowledgeSoundness_of_assumptions (prog : Semantics.Program) (choices : Instance.JohnsonChoices)
    (fallback : Compiled.Indexed.Proof (byteFamily prog choices)) (bytecode : ByteArray)
    {Coins : Type} [SampleableType Coins] (A : Coins → ByteArray × ProofBytes)
    (X : ExtractorMap Coins (List K) Commit.Digest)
    (ε : MixedMerkleTree.Knowledge.NodeAdversary Coins (List K) Commit.Digest → ℝ≥0∞)
    (εw εq : (Coins → Compiled.Indexed.Proof (byteFamily prog choices)) → ℕ → ℝ≥0∞)
    (nodes : Compiled.KeccakNodeExtractable X ε)
    (ci : Compiled.Indexed.LeanVmWitnessCI (byteFamily prog choices) bytecode X εw)
    (query : Compiled.Indexed.LeanVmQueryRel (byteFamily prog choices) bytecode X εq) :
    let family := byteFamily prog choices
    let parsed := parsedAdversary prog choices fallback bytecode A
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      verifyAnnouncedBytes prog choices (A c).1 bytecode (A c).2 = true ∧
        ¬ (Compose.inputState (family.params (parsed c).1)).holds
          (Compiled.Indexed.compositeExtractor Commit.hash family parsed X c)] ≤
      (∑' position : Compiled.Indexed.PositionIndex family parsed,
        ε (Compiled.Indexed.nodeAdversary Commit.hash family parsed X position.val.1 position.val.2)) +
        (∑' rank : Compiled.Indexed.RankIndex family parsed, εw parsed rank.val) +
        ∑' rank : Compiled.Indexed.RankIndex family parsed, εq parsed rank.val := by
  dsimp only
  refine (prEvent_mono ($ᵗ Coins : ProbComp Coins) _ _ ?_).trans
    (Compiled.Indexed.knowledgeSoundness_witness_of_assumptions (byteFamily prog choices) bytecode
      (parsedAdversary prog choices fallback bytecode A) X ε εw εq nodes ci query)
  intro c bad
  exact ⟨parsedAdversary_verifies prog choices fallback bytecode A c bad.1, bad.2⟩

end LeanVmSecurity.Wire
