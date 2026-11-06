/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Application.Digest
public import LeanVmSecurity.Signatures.Xmss.Security
public import LeanVmSecurity.Signatures.Sphincs.Security
public import LeanVmSecurity.Wire.Recursion

/-! Application-level extraction from recursive leanVM proof bytes. The closed-frontier premise
stays inside the good event; the bound does not assume it holds for the extractor's output.
The imported SUF-CMA statements concern the random-oracle games, while the extracted signatures
are checked with actual Keccak-256. They do not add an unforgeability assumption to extraction. -/

set_option autoImplicit false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

@[expose] public section
namespace LeanVmSecurity.Application

open LeanVmSecurity.Field LeanVmSecurity.Recursion
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp
open MixedMerkleTree.Knowledge (NodeAdversary)
open scoped ENNReal

/-- The claim-list preimages and raw signatures returned by the application extractor. -/
structure Output where
  /-- The root's published XMSS claim list, in commitment order. -/
  xmssClaims : List SignatureClaim
  /-- The root's published SPHINCS claim list, in commitment order. -/
  sphincsClaims : List SignatureClaim
  /-- XMSS signature occurrences read from the extracted executions, including supporting extras. -/
  xmssSignatures : List RawSignature
  /-- SPHINCS signature occurrences read from the extracted executions, including supporting extras. -/
  sphincsSignatures : List RawSignature

/-- Read raw signature occurrences through the requested depth, in node and child-list order. -/
def readSignatures (setup : Setup) (guest : GuestInterface setup) :
    Nat → Generic.WitnessTree (NodeStatement setup) (Witness setup) →
      List RawSignature × List RawSignature
  | depth, .node witness subtrees =>
      let data := guest.read (setup.base.stack.interpret witness.stack)
      let children : List RawSignature × List RawSignature := match depth with
        | 0 => ([], [])
        | remaining + 1 =>
            (subtrees.map fun (subtree : NodeStatement setup ×
                Generic.WitnessTree (NodeStatement setup) (Witness setup)) =>
              readSignatures setup guest remaining subtree.2).foldl
                (fun signatures next => (signatures.1 ++ next.1, signatures.2 ++ next.2)) ([], [])
      (data.xmss ++ children.1, data.sphincs ++ children.2)

/-- Executable postprocessing: retain the public list preimages and read signatures from the tree. -/
def readOutput (setup : Setup) (guest : GuestInterface setup) (statement : Statement setup)
    (depth : Nat) (tree : Generic.WitnessTree (NodeStatement setup) (Witness setup)) : Output :=
  let signatures := readSignatures setup guest depth tree
  ⟨statement.xmss, statement.sphincs, signatures.1, signatures.2⟩

/-- The same-coins depth-bounded tree extractor used by the existing byte recursion theorem. -/
noncomputable def extractTree (setup : Setup) (guest : GuestInterface setup)
    (correct : GuestCorrect guest) (X : Extractors)
    (fallback : NodeStatement setup × Proof setup) (parseFallback : Proof setup)
    {Coins : Type} [SampleableType Coins] (A : Coins → Statement setup × Wire.ProofBytes)
    (depth : Nat) (c : Coins) : Generic.WitnessTree (NodeStatement setup) (Witness setup) :=
  Generic.treeExtractor (knowledgeBound setup guest correct X) fallback depth
    (rootAdversary setup (Wire.Recursive.parsedAdversary setup parseFallback A)) c

/-- Named application extractor on explicit coins: extract the tree, then read its signatures. -/
noncomputable def extract (setup : Setup) (guest : GuestInterface setup)
    (correct : GuestCorrect guest) (X : Extractors)
    (fallback : NodeStatement setup × Proof setup) (parseFallback : Proof setup)
    {Coins : Type} [SampleableType Coins] (A : Coins → Statement setup × Wire.ProofBytes)
    (depth : Nat) (c : Coins) : Output :=
  readOutput setup guest (A c).1 depth
    (extractTree setup guest correct X fallback parseFallback A depth c)

/-- Root public-input bytes are Keccak of the production statement preimage with these lists. -/
def Output.Matches {setup : Setup} (output : Output) (statement : Statement setup) : Prop :=
  CanonicalClaims output.xmssClaims ∧ CanonicalClaims output.sphincsClaims ∧
    claimListDigest output.xmssClaims = claimListDigest statement.xmss ∧
    claimListDigest output.sphincsClaims = claimListDigest statement.sphincs ∧
    Wire.publicInputBytes statement.publicInput =
      ⟨(Commit.hash (Statement.preimage
        ⟨output.xmssClaims, output.sphincsClaims, statement.da, statement.carried⟩)).toArray⟩

/-- Each extracted claim has an extracted raw signature accepted by its actual scheme verifier. -/
def Output.Verified (output : Output) : Prop :=
  (∀ claim ∈ output.xmssClaims, ∃ signature ∈ output.xmssSignatures,
    signature.claim = claim ∧
      Signatures.verifyXmss claim.publicKey claim.message signature.bytes = true) ∧
  (∀ claim ∈ output.sphincsClaims, ∃ signature ∈ output.sphincsSignatures,
    signature.claim = claim ∧
      Signatures.verifySphincs claim.publicKey claim.message signature.bytes = true)

/-- A full extracted execution tree, and matching claim preimages and signatures when its
frontier is closed. No validity or closure hypothesis constrains the extractor's output. -/
def AppGood (setup : Setup) (guest : GuestInterface setup) (statement : NodeStatement setup)
    (depth : Nat) (tree : Generic.WitnessTree (NodeStatement setup) (Witness setup))
    (output : Output) : Prop :=
  Generic.Deep (fullArgument setup guest) depth statement tree ∧
    (FrontierClosed setup guest depth statement tree →
      output.Matches statement.public ∧ output.Verified)

/-- The exact recursive Merkle, compiled-CI and batching-CI error at the derived byte adversaries. -/
noncomputable def recursiveError (setup : Setup) (guest : GuestInterface setup)
    (correct : GuestCorrect guest) (X : Extractors)
    (fallback : NodeStatement setup × Proof setup) (parseFallback : Proof setup)
    {Coins : Type} [SampleableType Coins] (A : Coins → Statement setup × Wire.ProofBytes)
    (depth fanout : Nat) : ℝ≥0∞ :=
  let root := rootAdversary setup (Wire.Recursive.parsedAdversary setup parseFallback A)
  (∑ path ∈ Generic.paths fanout depth,
    oneLevelError setup
      (Generic.derivedAdversary (knowledgeBound setup guest correct X) fallback root path) X) +
  ∑ path ∈ Generic.paths fanout depth,
    Batch.ciError setup (batchAdversary setup guest
      (Generic.derivedAdversary (knowledgeBound setup guest correct X) fallback root path) X)

/-- The named node-extractability, compiled-CI and batching-CI budgets at the same adversaries. -/
noncomputable def recursiveBudget (setup : Setup) (guest : GuestInterface setup)
    (correct : GuestCorrect guest) (X : Extractors)
    (fallback : NodeStatement setup × Proof setup) (parseFallback : Proof setup)
    {Coins : Type} [SampleableType Coins] (A : Coins → Statement setup × Wire.ProofBytes)
    (depth fanout : Nat)
    (ε : NodeAdversary Coins (List K) Commit.Digest → ℝ≥0∞)
    (εr : (Coins → NodeStatement setup × Proof setup) → Nat → ℝ≥0∞)
    (εb : (Coins → Batch.Transcript setup) → ℝ≥0∞) : ℝ≥0∞ :=
  let root := rootAdversary setup (Wire.Recursive.parsedAdversary setup parseFallback A)
  (∑ path ∈ Generic.paths fanout depth,
    let Ap := Generic.derivedAdversary (knowledgeBound setup guest correct X) fallback root path
    (∑ position ∈ Compiled.merklePositions setup.base.schedule setup.base.initialRowWords,
      ε (Compiled.nodeAdversary setup.base (fun c => (Ap c).2.compiled) X position)) +
    ∑ rank ∈ Finset.range (Compiled.count setup.base), εr Ap rank) +
  ∑ path ∈ Generic.paths fanout depth,
    εb (batchAdversary setup guest
      (Generic.derivedAdversary (knowledgeBound setup guest correct X) fallback root path) X)

/-- The accepted root's strict signer order gives canonical list preimages matching its bytes. -/
theorem readOutput_matches (setup : Setup) (guest : GuestInterface setup)
    (statement : Statement setup) (bytes : Wire.ProofBytes) (depth : Nat)
    (tree : Generic.WitnessTree (NodeStatement setup) (Witness setup))
    (accepted : Wire.Recursive.verifyRootBytes setup statement bytes = true) :
    (readOutput setup guest statement depth tree).Matches statement := by
  sorry

/-- Publication coverage supplies valid raw signatures in the executable tree readout. -/
theorem readOutput_verified (setup : Setup) (guest : GuestInterface setup)
    (statement : NodeStatement setup) (depth : Nat)
    (tree : Generic.WitnessTree (NodeStatement setup) (Witness setup))
    (covered : PublicationsCovered setup guest depth statement tree) :
    (readOutput setup guest statement.public depth tree).Verified := by
  sorry

/-- A recursive leanVM root byte proof certifies the committed XMSS and SPHINCS claim lists
and an actual verifying signature for every claim, subject to finite-depth frontier closure.
The SUF-CMA dependencies are `Signatures.Xmss.sufCma` and `Signatures.Sphincs.sufCma`. -/
theorem knowledgeSoundness (setup : Setup) (guest : GuestInterface setup)
    (correct : GuestCorrect guest) (X : Extractors)
    (fallback : NodeStatement setup × Proof setup) (parseFallback : Proof setup)
    {Coins : Type} [SampleableType Coins] (A : Coins → Statement setup × Wire.ProofBytes)
    (depth fanout : Nat)
    (fanoutBound : ∀ s w, (argument setup guest).Relation s w →
      ((argument setup guest).children w).length ≤ fanout) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      Wire.Recursive.verifyRootBytes setup (A c).1 (A c).2 = true ∧
      ¬ AppGood setup guest
        (rootAdversary setup (Wire.Recursive.parsedAdversary setup parseFallback A) c).1 depth
        (extractTree setup guest correct X fallback parseFallback A depth c)
        (extract setup guest correct X fallback parseFallback A depth c)] ≤
      recursiveError setup guest correct X fallback parseFallback A depth fanout := by
  sorry

/-- Application knowledge soundness under the same three adversary-dependent recursive budgets. -/
theorem knowledgeSoundness_of_assumptions (setup : Setup) (guest : GuestInterface setup)
    (correct : GuestCorrect guest) (X : Extractors)
    (fallback : NodeStatement setup × Proof setup) (parseFallback : Proof setup)
    {Coins : Type} [SampleableType Coins] (A : Coins → Statement setup × Wire.ProofBytes)
    (depth fanout : Nat)
    (fanoutBound : ∀ s w, (argument setup guest).Relation s w →
      ((argument setup guest).children w).length ≤ fanout)
    (ε : NodeAdversary Coins (List K) Commit.Digest → ℝ≥0∞)
    (εr : (Coins → NodeStatement setup × Proof setup) → Nat → ℝ≥0∞)
    (εb : (Coins → Batch.Transcript setup) → ℝ≥0∞)
    (nodes : Compiled.KeccakNodeExtractable X ε)
    (ci : LeanVmCIRel setup X εr) (batch : Batch.BatchCI setup εb) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      Wire.Recursive.verifyRootBytes setup (A c).1 (A c).2 = true ∧
      ¬ AppGood setup guest
        (rootAdversary setup (Wire.Recursive.parsedAdversary setup parseFallback A) c).1 depth
        (extractTree setup guest correct X fallback parseFallback A depth c)
        (extract setup guest correct X fallback parseFallback A depth c)] ≤
      recursiveBudget setup guest correct X fallback parseFallback A depth fanout ε εr εb := by
  sorry

end LeanVmSecurity.Application
