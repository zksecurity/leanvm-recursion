/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.WitnessCertificate

/-! Compiled soundness separates authenticated algebraic CI from query-round extraction. -/

set_option Elab.async false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

@[expose] public section
namespace LeanVmSecurity.Compiled
open LeanVmSecurity.Field LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp StandardBcs
open Interaction.Oracle.Security.StateRestoration
open MixedMerkleTree.Knowledge (ExtractorMap)
open scoped ENNReal

/-- The statement-uniform refinement authenticates the initial mask in the same strict prefix as later words. -/
def witnessRefinement {S : Type} {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (publicInput : S → Semantics.PublicInput) :
    WitnessKnowledgeCertificate (Com := Commit.Digest) (fun _ : S => coin params)
      (fun s => Compose.inputState (paramsFor params (publicInput s)))
      (fun s => certificate (paramsFor params (publicInput s))) where
  toWitnessCIRelation := BadAnnotation.relation (fun _ => coin params)
    (fun s => Compose.inputState (paramsFor params (publicInput s)))
    (fun s => extractor (paramsFor params (publicInput s)))
    (fun s => composedSchemas (paramsFor params (publicInput s)))
    (fun s => composedAnnotation (paramsFor params (publicInput s)))
    (fun key => (presentation params).PrefixAuthentication key.2)
    (fun key words auth => (presentation params).authenticatePrefix key.2 words auth)
  escape_subset s path messages table rank selected hs hq escape := by
    rw [certificate_extractor] at escape
    exact annotated_escape_subset (coin params) (composedSchemas (paramsFor params (publicInput s))) _
      (composedAnnotation (paramsFor params (publicInput s))) path messages table rank selected hs hq escape

/-- The reduction outputs the VCVio operations that authenticate the maximal extracted mask. -/
def witnessAuthentication {S Coins : Type} {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (A : Coins → S × ProofBody params)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins)
    (pre : Prefix PUnit (compiledCoin Commit.Digest (coin params))) :
    (presentation params).PrefixAuthentication pre :=
  (presentation params).prefixAuthentication pre
    (authenticationOperations params (fun c => wireProof params (A c)) X c) 0

/-- A selected algebraic rank produces its key, masked prefix and concrete Keccak authentication. -/
def witnessAdversary {S Coins : Type} {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (publicInput : S → Semantics.PublicInput)
    (A : Coins → S × ProofBody params) (X : ExtractorMap Coins (List K) Commit.Digest) (rank : ℕ) :
    Coins → Option (WitnessCIOutput (witnessRefinement params publicInput).toWitnessCIRelation) :=
  reductionAdversary (witnessRefinement params publicInput).toWitnessCIRelation (fun c => toProof params (A c))
    (messages params (fun c => wireProof params (A c)) X) (witnessAuthentication params A X) rank

/-- The falsifiable algebraic contribution is the actual authenticated witness-CI game. -/
noncomputable def witnessCI {S Coins : Type} [SampleableType Coins]
    {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (publicInput : S → Semantics.PublicInput) (bytecode : ByteArray)
    (A : Coins → S × ProofBody params) (X : ExtractorMap Coins (List K) Commit.Digest) (rank : ℕ) : ℝ≥0∞ :=
  StandardBcs.witnessCI (witnessRefinement params publicInput).toWitnessCIRelation
    (statementTable params publicInput bytecode) (witnessAdversary params publicInput A X rank)

/-- Only WHIR's column-query ranks retain the extractor-relative residual. -/
noncomputable def queryRel {S Coins : Type} [SampleableType Coins]
    {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (publicInput : S → Semantics.PublicInput) (bytecode : ByteArray)
    (A : Coins → S × ProofBody params) (X : ExtractorMap Coins (List K) Commit.Digest) (rank : ℕ) : ℝ≥0∞ :=
  StandardBcs.queryRel (witnessRefinement params publicInput).toWitnessCIRelation
    (fun s => Compose.inputState (paramsFor params (publicInput s)))
    (fun s => certificate (paramsFor params (publicInput s))) (fun c => toProof params (A c))
    (messages params (fun c => wireProof params (A c)) X) (statementTable params publicInput bytecode) rank

/-- The same-coins union contains only Merkle disagreement, authenticated algebraic wins and query escapes. -/
theorem knowledgeSoundness_witness_union {S Coins : Type} [SampleableType Coins]
    {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (publicInput : S → Semantics.PublicInput) (bytecode : ByteArray)
    (A : Coins → S × ProofBody params) (X : ExtractorMap Coins (List K) Commit.Digest) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      verify (paramsFor params (publicInput (A c).1)) bytecode (wireProof params (A c)) ∧
        ¬ (Compose.inputState (paramsFor params (publicInput (A c).1))).holds
          (compositeExtractor params publicInput A X c)] ≤
      Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
        Disagree params (fun c => wireProof params (A c)) X c ∨
        (∃ rank ∈ Finset.range (count params), witnessCheck
          (witnessRefinement params publicInput).toWitnessCIRelation (statementTable params publicInput bytecode)
          (witnessAdversary params publicInput A X rank c) = true) ∨
        ∃ rank ∈ Finset.range (count params), QueryEscape
          (witnessRefinement params publicInput).toWitnessCIRelation
          (fun s => Compose.inputState (paramsFor params (publicInput s)))
          (fun s => certificate (paramsFor params (publicInput s))) (fun c => toProof params (A c))
          (messages params (fun c => wireProof params (A c)) X)
          (statementTable params publicInput bytecode) rank c] := by
  have bound := StandardBcs.knowledgeSoundness_witness_union (fun _ : S => coin params)
    (fun s => Compose.inputState (paramsFor params (publicInput s)))
    (fun s => certificate (paramsFor params (publicInput s))) (witnessRefinement params publicInput)
    (fun c => toProof params (A c)) (messages params (fun c => wireProof params (A c)) X)
    (witnessAuthentication params A X) (statementTable params publicInput bytecode)
    (statementAccept params publicInput bytecode)
    (fun c => terminalWitness (paramsFor params (publicInput (A c).1)) (fun c => wireProof params (A c)) X c)
    (Disagree params (fun c => wireProof params (A c)) X)
    (fun c accepted agreement => transfer (paramsFor params (publicInput (A c).1)) bytecode
      (fun c => wireProof params (A c)) X c accepted agreement)
    (fun c rank selected hs => messages_authenticate params (fun c => wireProof params (A c)) X c rank selected hs)
    (count params) (fun _ path => challenge_bound params PUnit.unit path)
  simp only [← compositeExtractor_eq, statement_verify_iff, toProof_statement] at bound
  refine bound.trans (prEvent_mono _ _ _ ?_)
  intro c bad
  rcases bad with disagree | algebraic | query
  · exact Or.inl disagree
  · right; left
    obtain ⟨rank, member, output, selected, algebraic, consistent, authenticated, bad⟩ := algebraic
    refine ⟨rank, member, ?_⟩
    simp only [witnessAdversary, selected, witnessCheck, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨⟨⟨algebraic, consistent⟩, authenticated⟩,
      ((witnessRefinement params publicInput).check_iff _ _ _).mpr bad⟩
  · exact Or.inr (Or.inr query)

/-- Compiled knowledge failure is bounded by Merkle extraction, falsifiable algebraic CI and query CI. -/
theorem knowledgeSoundness_witness {S Coins : Type} [SampleableType Coins]
    {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (publicInput : S → Semantics.PublicInput) (bytecode : ByteArray)
    (A : Coins → S × ProofBody params) (X : ExtractorMap Coins (List K) Commit.Digest) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      verify (paramsFor params (publicInput (A c).1)) bytecode (wireProof params (A c)) ∧
        ¬ (Compose.inputState (paramsFor params (publicInput (A c).1))).holds
          (compositeExtractor params publicInput A X c)] ≤
      merkleError params (fun c => wireProof params (A c)) X +
        (∑ rank ∈ Finset.range (count params), witnessCI params publicInput bytecode A X rank) +
        ∑ rank ∈ Finset.range (count params), queryRel params publicInput bytecode A X rank := by
  have bound := StandardBcs.knowledgeSoundness_witness (fun _ : S => coin params)
    (fun s => Compose.inputState (paramsFor params (publicInput s)))
    (fun s => certificate (paramsFor params (publicInput s))) (witnessRefinement params publicInput)
    (fun c => toProof params (A c)) (messages params (fun c => wireProof params (A c)) X)
    (witnessAuthentication params A X) (statementTable params publicInput bytecode)
    (statementAccept params publicInput bytecode)
    (fun c => terminalWitness (paramsFor params (publicInput (A c).1)) (fun c => wireProof params (A c)) X c)
    (Disagree params (fun c => wireProof params (A c)) X)
    (fun c accepted agreement => transfer (paramsFor params (publicInput (A c).1)) bytecode
      (fun c => wireProof params (A c)) X c accepted agreement)
    (fun c rank selected hs => messages_authenticate params (fun c => wireProof params (A c)) X c rank selected hs)
    (count params) (fun _ path => challenge_bound params PUnit.unit path)
  simp only [← compositeExtractor_eq, statement_verify_iff, toProof_statement] at bound
  exact bound.trans (add_le_add (add_le_add (disagreement_bound params (fun c => wireProof params (A c)) X)
    le_rfl) le_rfl)

end LeanVmSecurity.Compiled
