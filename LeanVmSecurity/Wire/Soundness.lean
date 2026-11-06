/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Wire.Verifier

/-! Statement-byte and proof-byte adversaries reduce on the identical explicit coins to the
statement-uniform compiled theorem. Rejected parses use an explicit fixed typed fallback. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

@[expose] public section
namespace LeanVmSecurity.Wire
open LeanVmSecurity.Field LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp
open MixedMerkleTree.Knowledge (ExtractorMap NodeAdversary)
open scoped ENNReal

noncomputable section

/-- The typed proof for a parsed byte output; the fixed fallback only totalizes rejected parses. -/
def parsedBody {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (fallback : Compiled.ProofBody params)
    (bytecode statement : ByteArray) (bytes : ProofBytes) : Compiled.ProofBody params :=
  match parse (setupData params) bytes with
  | none => fallback
  | some body => (compiled (setupData params) bytecode (statementInput statement) body).2

/-- Parse the statement and proof on the adversary's identical explicit coins. -/
def parsedAdversary {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (fallback : Compiled.ProofBody params)
    (bytecode : ByteArray) {Coins : Type} (A : Coins → ByteArray × ProofBytes) :
    Coins → ByteArray × Compiled.ProofBody params := fun c =>
  ((A c).1, parsedBody params fallback bytecode (A c).1 (A c).2)

/-- Every accepted byte output makes its same-coins parsed adversary pass typed verification. -/
theorem parsedAdversary_verifies {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (fallback : Compiled.ProofBody params)
    (setup bytecode : ByteArray) {Coins : Type} (A : Coins → ByteArray × ProofBytes) (c : Coins)
    (accepted : verifyBytes (setupData params) setup (A c).1 bytecode (A c).2 = true) :
    Compiled.verify (Compiled.paramsFor params (statementInput (A c).1)) bytecode
      (Compiled.wireProof params (parsedAdversary params fallback bytecode A c)) := by
  obtain ⟨proof, parsed, verified⟩ := verifyBytes_acceptance params setup (A c).1 bytecode (A c).2 accepted
  have eta : compiled (setupData params) bytecode (statementInput (A c).1) proof =
      ⟨PUnit.unit, (compiled (setupData params) bytecode (statementInput (A c).1) proof).2⟩ := by
    cases compiled (setupData params) bytecode (statementInput (A c).1) proof with
    | mk statement body => cases statement; rfl
  rw [eta] at verified
  simpa only [parsedAdversary, parsedBody, parsed, Compiled.wireProof] using verified

/-- Unconditional byte-level knowledge soundness, with the exact compiled error terms at the
parsed statement/proof adversary and the identical explicit coin carrier. -/
theorem knowledgeSoundness {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (fallback : Compiled.ProofBody params)
    (setup bytecode : ByteArray) {Coins : Type} [SampleableType Coins]
    (A : Coins → ByteArray × ProofBytes) (X : ExtractorMap Coins (List K) Commit.Digest) :
    let parsed := parsedAdversary params fallback bytecode A
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      verifyBytes (setupData params) setup (A c).1 bytecode (A c).2 = true ∧
        ¬ (Compose.inputState (Compiled.paramsFor params (statementInput (A c).1))).holds
          (Compiled.compositeExtractor params statementInput parsed X c)] ≤
      Compiled.merkleError params (fun c => Compiled.wireProof params (parsed c)) X +
        ∑ rank ∈ Finset.range (Compiled.count params),
          Compiled.ciRel params statementInput bytecode parsed X rank := by
  dsimp only
  refine (prEvent_mono ($ᵗ Coins : ProbComp Coins) _ _ ?_).trans
    (Compiled.knowledgeSoundness params statementInput bytecode
      (parsedAdversary params fallback bytecode A) X)
  intro c bad
  exact ⟨parsedAdversary_verifies params fallback setup bytecode A c bad.1, bad.2⟩

/-- Named Keccak-node and statement-uniform CI assumptions bound the same parsed adversary. -/
theorem knowledgeSoundness_of_assumptions {prog : Semantics.Program}
    {input : Semantics.PublicInput} {M p : ℕ} (params : Compose.Parameters prog input M p)
    (fallback : Compiled.ProofBody params) (setup bytecode : ByteArray) {Coins : Type}
    [SampleableType Coins] (A : Coins → ByteArray × ProofBytes)
    (X : ExtractorMap Coins (List K) Commit.Digest)
    (ε : NodeAdversary Coins (List K) Commit.Digest → ℝ≥0∞)
    (εr : (Coins → ByteArray × Compiled.ProofBody params) → ℕ → ℝ≥0∞)
    (nodes : Compiled.KeccakNodeExtractable X ε)
    (ci : Compiled.LeanVmCIRel params statementInput bytecode X εr) :
    let parsed := parsedAdversary params fallback bytecode A
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      verifyBytes (setupData params) setup (A c).1 bytecode (A c).2 = true ∧
        ¬ (Compose.inputState (Compiled.paramsFor params (statementInput (A c).1))).holds
          (Compiled.compositeExtractor params statementInput parsed X c)] ≤
      (∑ position ∈ Compiled.merklePositions params.schedule params.initialRowWords,
        ε (Compiled.nodeAdversary params (fun c => Compiled.wireProof params (parsed c)) X position)) +
        ∑ rank ∈ Finset.range (Compiled.count params), εr parsed rank := by
  dsimp only
  refine (prEvent_mono ($ᵗ Coins : ProbComp Coins) _ _ ?_).trans
    (Compiled.knowledgeSoundness_of_assumptions params statementInput bytecode
      (parsedAdversary params fallback bytecode A) X ε εr nodes ci)
  intro c bad
  exact ⟨parsedAdversary_verifies params fallback setup bytecode A c bad.1, bad.2⟩

end
end LeanVmSecurity.Wire
