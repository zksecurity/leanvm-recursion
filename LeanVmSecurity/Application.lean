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
      let data := guest.read witness.interpret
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
def extractTree (setup : Setup) (guest : GuestInterface setup) (X : Extractors)
    (fallback : NodeStatement setup × Proof setup) (parseFallback : Proof setup)
    {Coins : Type} (A : Coins → Statement setup × Wire.ProofBytes)
    (depth : Nat) (c : Coins) : Generic.WitnessTree (NodeStatement setup) (Witness setup) :=
  Generic.treeExtractor (argument setup guest) (extractorFamily setup X) fallback depth
    (rootAdversary setup (Wire.Recursive.parsedAdversary setup parseFallback A)) c

/-- Named application extractor on explicit coins: extract the tree, then read its signatures. -/
def extract (setup : Setup) (guest : GuestInterface setup) (X : Extractors)
    (fallback : NodeStatement setup × Proof setup) (parseFallback : Proof setup)
    {Coins : Type} (A : Coins → Statement setup × Wire.ProofBytes)
    (depth : Nat) (c : Coins) : Output :=
  readOutput setup guest (A c).1 depth
    (extractTree setup guest X fallback parseFallback A depth c)

/-- Root public-input bytes are Keccak of the production statement preimage with these lists. -/
def Output.Matches {setup : Setup} (output : Output) (statement : Statement setup) : Prop :=
  CanonicalClaims output.xmssClaims ∧ CanonicalClaims output.sphincsClaims ∧
    claimListDigest output.xmssClaims = claimListDigest statement.xmss ∧
    claimListDigest output.sphincsClaims = claimListDigest statement.sphincs ∧
    Wire.publicInputBytes statement.publicInput =
      ⟨(Commit.hash (Statement.preimage
        { statement with xmss := output.xmssClaims, sphincs := output.sphincsClaims })).toArray⟩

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

/-- One byte adversary runs once, with additive extraction cost for the single recursive tree game. -/
noncomputable def recursiveError (setup : Setup) (guest : GuestInterface setup)
    (X : Extractors)
    (fallback : NodeStatement setup × Proof setup) (parseFallback : Proof setup)
    {Coins : Type} [SampleableType Coins] (A : Coins → Statement setup × Wire.ProofBytes)
    (depth fanout : Nat) : ℝ≥0∞ :=
  treeError setup (treeAdversary setup guest X fallback
    (Wire.Recursive.parsedAdversary setup parseFallback A) depth fanout)

/-- Four budgets on one adversary's complete tree output charge additive extraction cost. -/
noncomputable def recursiveBudget (setup : Setup) (guest : GuestInterface setup)
    (X : Extractors)
    (fallback : NodeStatement setup × Proof setup) (parseFallback : Proof setup)
    {Coins : Type} (A : Coins → Statement setup × Wire.ProofBytes)
    (depth fanout : Nat)
    (ε_node ε_witness ε_query ε_batch : TreeAdversary setup Coins → ℝ≥0∞) : ℝ≥0∞ :=
  let B := treeAdversary setup guest X fallback
    (Wire.Recursive.parsedAdversary setup parseFallback A) depth fanout
  ε_node B + ε_witness B + ε_query B + ε_batch B

/-- The exact recursive Merkle, compiled-CI and batching-CI error at the derived byte adversaries. -/
noncomputable def recursiveError_per_path (setup : Setup) (guest : GuestInterface setup)
    (X : Extractors)
    (fallback : NodeStatement setup × Proof setup) (parseFallback : Proof setup)
    {Coins : Type} [SampleableType Coins] (A : Coins → Statement setup × Wire.ProofBytes)
    (depth fanout : Nat) : ℝ≥0∞ :=
  let root := rootAdversary setup (Wire.Recursive.parsedAdversary setup parseFallback A)
  (∑ path ∈ Generic.paths fanout depth,
    oneLevelError setup
      (Generic.derivedAdversary (argument setup guest) (extractorFamily setup X) fallback root path) X) +
  ∑ path ∈ Generic.paths fanout depth,
    Batch.ciError setup (batchAdversary setup guest
      (Generic.derivedAdversary (argument setup guest) (extractorFamily setup X) fallback root path) X)

/-- The named node-extractability, compiled-CI and batching-CI budgets at the same adversaries. -/
noncomputable def recursiveBudget_per_path (setup : Setup) (guest : GuestInterface setup)
    (X : Extractors)
    (fallback : NodeStatement setup × Proof setup) (parseFallback : Proof setup)
    {Coins : Type} (A : Coins → Statement setup × Wire.ProofBytes)
    (depth fanout : Nat)
    (ε : NodeAdversary Coins (List K) Commit.Digest → ℝ≥0∞)
    (εw εq : (Coins → NodeStatement setup × Proof setup) → Nat → ℝ≥0∞)
    (εb : (Coins → Batch.Transcript setup) → ℝ≥0∞) : ℝ≥0∞ :=
  let root := rootAdversary setup (Wire.Recursive.parsedAdversary setup parseFallback A)
  (∑ path ∈ Generic.paths fanout depth,
    let Ap := Generic.derivedAdversary (argument setup guest) (extractorFamily setup X) fallback root path
    (∑' position : Compiled.Indexed.PositionIndex (compiledFamily setup) (compiledAdversary setup Ap),
      ε (Compiled.Indexed.nodeAdversary (compiledFamily setup) (compiledAdversary setup Ap) X position.val.1 position.val.2)) +
    (∑' rank : Compiled.Indexed.RankIndex (compiledFamily setup) (compiledAdversary setup Ap), εw Ap rank.val) +
      ∑' rank : Compiled.Indexed.RankIndex (compiledFamily setup) (compiledAdversary setup Ap), εq Ap rank.val) +
  ∑ path ∈ Generic.paths fanout depth,
    εb (batchAdversary setup guest
      (Generic.derivedAdversary (argument setup guest) (extractorFamily setup X) fallback root path) X)

/-- Strict root ordering implies nondecreasing commitment ordering. -/
theorem claimsOrdered_pairwise (claims : List SignatureClaim)
    (ordered : Wire.Recursive.claimsOrdered claims = true) :
    claims.Pairwise (fun a b => a.orderKey ≤ b.orderKey) := by
  induction claims with
  | nil => exact List.Pairwise.nil
  | cons first rest ih =>
      cases rest with
      | nil => simp
      | cons second tail =>
          obtain ⟨firstBound, restOrdered⟩ := Bool.and_eq_true_iff.mp ordered
          have firstBound : first.orderKey < second.orderKey := of_decide_eq_true firstBound
          have restPairwise := ih restOrdered
          apply List.pairwise_cons.mpr
          refine ⟨?_, restPairwise⟩
          intro claim member
          rcases List.mem_cons.mp member with same | member
          · subst claim; exact firstBound.le
          · exact firstBound.le.trans (List.rel_of_pairwise_cons restPairwise member)

/-- Strictly ordered root lists already have commitment order. -/
theorem claimsOrdered_canonical (claims : List SignatureClaim)
    (ordered : Wire.Recursive.claimsOrdered claims = true) : CanonicalClaims claims := by
  exact (List.mergeSort_of_pairwise (by
    simpa only [decide_eq_true_eq] using claimsOrdered_pairwise claims ordered)).symm

/-- Wire input words serialize to the transcript digest. -/
theorem publicInputBytes_digest (input : Semantics.PublicInput) :
    Wire.publicInputBytes input = ⟨(Compiled.publicInputDigest input).toArray⟩ := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  change (Wire.publicInput.write input) = (Compiled.publicInputDigest input).toList
  change (List.ofFn input.lanes).flatMap Commit.wordBytes = _
  apply List.ext_getElem
  · simp only [List.length_flatMap, Commit.wordBytes_length, List.map_const',
      List.length_ofFn, List.sum_replicate, smul_eq_mul, Vector.length_toList]
  · intro i leftBound rightBound
    have bounded : i < 32 := by simpa only [Vector.length_toList] using rightBound
    have byte := Commit.flatMap_getD Commit.wordBytes 8 Commit.wordBytes_length
      (List.ofFn input.lanes) ⟨i / 8, by simpa only [List.length_ofFn] using
        (Nat.div_lt_iff_lt_mul (by decide : 0 < 8)).mpr bounded⟩
      ⟨i % 8, Nat.mod_lt _ (by decide)⟩ 0
    have address : 8 * (i / 8) + i % 8 = i := by omega
    rw [address] at byte
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem leftBound,
      Option.getD_some, List.getElem_ofFn] at byte
    simpa only [Vector.getElem_toList, Compiled.publicInputDigest, Vector.getElem_ofFn]
      using byte

/-- The accepted root's strict signer order gives canonical list preimages matching its bytes. -/
theorem readOutput_matches (setup : Setup) (guest : GuestInterface setup)
    (statement : Statement setup) (bytes : Wire.ProofBytes) (depth : Nat)
    (tree : Generic.WitnessTree (NodeStatement setup) (Witness setup))
    (accepted : Wire.Recursive.verifyRootBytes setup statement bytes = true) :
    (readOutput setup guest statement depth tree).Matches statement := by
  have native := (Bool.and_eq_true_iff.mp accepted).1
  simp only [Wire.Recursive.nativeCheck, Bool.and_eq_true] at native
  obtain ⟨⟨⟨⟨_, xmss⟩, sphincs⟩, _⟩, _⟩ := native
  refine ⟨claimsOrdered_canonical _ xmss, claimsOrdered_canonical _ sphincs, rfl, rfl, ?_⟩
  rw [publicInputBytes_digest, publicInput_digest]
  rfl

/-- Appending signature pairs concatenates each scheme's occurrences in list order. -/
theorem signatureFold (parts : List (List RawSignature × List RawSignature))
    (initial : List RawSignature × List RawSignature) :
    parts.foldl (fun signatures next =>
      (signatures.1 ++ next.1, signatures.2 ++ next.2)) initial =
      (initial.1 ++ parts.flatMap Prod.fst, initial.2 ++ parts.flatMap Prod.snd) := by
  induction parts generalizing initial with
  | nil => simp
  | cons part rest ih =>
      simp only [List.foldl_cons, ih, List.flatMap_cons, List.append_assoc]

/-- A covered Xmss claim has a verifying signature in the tree readout. -/
theorem readSignatures_xmss_of_covered (setup : Setup) (guest : GuestInterface setup)
    (depth : Nat) (tree : Generic.WitnessTree (NodeStatement setup) (Witness setup))
    (claim : SignatureClaim)
    (covered : Covered setup guest Statement.xmss GuestData.xmss
      guest.XmssValid depth tree claim) :
    ∃ signature ∈ (readSignatures setup guest depth tree).1,
      signature.claim = claim ∧
        Signatures.verifyXmss claim.publicKey claim.message signature.bytes = true := by
  induction depth generalizing tree with
  | zero =>
      cases tree with
      | node witness subtrees =>
          rcases covered with ⟨signature, member, same, valid⟩ | impossible
          · exact ⟨signature, List.mem_append_left _ member, same, valid⟩
          · exact impossible.elim
  | succ depth ih =>
      cases tree with
      | node witness subtrees =>
          rcases covered with ⟨signature, member, same, valid⟩ | ⟨subtree, member, _, covered⟩
          · exact ⟨signature, List.mem_append_left _ member, same, valid⟩
          · obtain ⟨signature, signatureMember, same, valid⟩ := ih subtree.2 covered
            refine ⟨signature, ?_, same, valid⟩
            change signature ∈ _ ++ _
            apply List.mem_append_right
            simp only [signatureFold, List.nil_append]
            exact List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨subtree, member, rfl⟩,
              signatureMember⟩

/-- A covered Sphincs claim has a verifying signature in the tree readout. -/
theorem readSignatures_sphincs_of_covered (setup : Setup) (guest : GuestInterface setup)
    (depth : Nat) (tree : Generic.WitnessTree (NodeStatement setup) (Witness setup))
    (claim : SignatureClaim)
    (covered : Covered setup guest Statement.sphincs GuestData.sphincs
      guest.SphincsValid depth tree claim) :
    ∃ signature ∈ (readSignatures setup guest depth tree).2,
      signature.claim = claim ∧
        Signatures.verifySphincs claim.publicKey claim.message signature.bytes = true := by
  induction depth generalizing tree with
  | zero =>
      cases tree with
      | node witness subtrees =>
          rcases covered with ⟨signature, member, same, valid⟩ | impossible
          · exact ⟨signature, List.mem_append_left _ member, same, valid⟩
          · exact impossible.elim
  | succ depth ih =>
      cases tree with
      | node witness subtrees =>
          rcases covered with ⟨signature, member, same, valid⟩ | ⟨subtree, member, _, covered⟩
          · exact ⟨signature, List.mem_append_left _ member, same, valid⟩
          · obtain ⟨signature, signatureMember, same, valid⟩ := ih subtree.2 covered
            refine ⟨signature, ?_, same, valid⟩
            change signature ∈ _ ++ _
            apply List.mem_append_right
            simp only [signatureFold, List.nil_append]
            exact List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨subtree, member, rfl⟩,
              signatureMember⟩

/-- Publication coverage supplies valid raw signatures in the executable tree readout. -/
theorem readOutput_verified (setup : Setup) (guest : GuestInterface setup)
    (statement : NodeStatement setup) (depth : Nat)
    (tree : Generic.WitnessTree (NodeStatement setup) (Witness setup))
    (covered : PublicationsCovered setup guest depth statement tree) :
    (readOutput setup guest statement.public depth tree).Verified := by
  cases tree with
  | node witness subtrees =>
    rw [PublicationsCovered.eq_def] at covered
    constructor
    · intro claim member
      exact readSignatures_xmss_of_covered setup guest depth (.node witness subtrees) claim
        (covered.1 claim member)
    · intro claim member
      exact readSignatures_sphincs_of_covered setup guest depth (.node witness subtrees) claim
        (covered.2.1 claim member)

/-- One byte adversary and additive tree extraction certify execution and closed-frontier signature claims. -/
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
        (extractTree setup guest X fallback parseFallback A depth c)
        (extract setup guest X fallback parseFallback A depth c)] ≤
      recursiveError setup guest X fallback parseFallback A depth fanout := by
  refine (prEvent_mono ($ᵗ Coins : ProbComp Coins) _ _ ?_).trans
    (Wire.Recursive.knowledgeSoundness setup guest correct X fallback
      parseFallback A depth fanout fanoutBound)
  intro c bad
  refine ⟨bad.1, ?_⟩
  intro good
  apply bad.2
  refine ⟨good.1, ?_⟩
  intro closed
  exact ⟨readOutput_matches setup guest (A c).1 (A c).2 depth _ bad.1,
    readOutput_verified setup guest _ depth _ (good.2 closed)⟩

/-- Four tree budgets charge one application adversary and additive extraction without path sums. -/
theorem knowledgeSoundness_of_assumptions (setup : Setup) (guest : GuestInterface setup)
    (correct : GuestCorrect guest) (X : Extractors)
    (fallback : NodeStatement setup × Proof setup) (parseFallback : Proof setup)
    {Coins : Type} [SampleableType Coins] (A : Coins → Statement setup × Wire.ProofBytes)
    (depth fanout : Nat)
    (fanoutBound : ∀ s w, (argument setup guest).Relation s w →
      ((argument setup guest).children w).length ≤ fanout)
    (ε_node ε_witness ε_query ε_batch : TreeAdversary setup Coins → ℝ≥0∞)
    (nodes : TreeNodeExtractable setup guest X fallback ε_node)
    (ci : TreeWitnessCI setup guest X fallback ε_witness)
    (query : TreeQueryRel setup guest X fallback ε_query)
    (batch : TreeBatchCI setup guest X fallback ε_batch) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      Wire.Recursive.verifyRootBytes setup (A c).1 (A c).2 = true ∧
      ¬ AppGood setup guest
        (rootAdversary setup (Wire.Recursive.parsedAdversary setup parseFallback A) c).1 depth
        (extractTree setup guest X fallback parseFallback A depth c)
        (extract setup guest X fallback parseFallback A depth c)] ≤
      recursiveBudget setup guest X fallback parseFallback A depth fanout ε_node ε_witness ε_query ε_batch := by
  refine (prEvent_mono ($ᵗ Coins : ProbComp Coins) _ _ ?_).trans
    (Wire.Recursive.knowledgeSoundness_of_assumptions setup guest correct X fallback
      parseFallback A depth fanout fanoutBound ε_node ε_witness ε_query ε_batch nodes ci query batch)
  intro c bad
  refine ⟨bad.1, ?_⟩
  intro good
  apply bad.2
  refine ⟨good.1, ?_⟩
  intro closed
  exact ⟨readOutput_matches setup guest (A c).1 (A c).2 depth _ bad.1,
    readOutput_verified setup guest _ depth _ (good.2 closed)⟩

/-- The application per-path comparison is a finite union bound on the single tree game. -/
theorem knowledgeSoundness_per_path (setup : Setup) (guest : GuestInterface setup)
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
        (extractTree setup guest X fallback parseFallback A depth c)
        (extract setup guest X fallback parseFallback A depth c)] ≤
      recursiveError_per_path setup guest X fallback parseFallback A depth fanout := by
  refine (prEvent_mono ($ᵗ Coins : ProbComp Coins) _ _ ?_).trans
    (Wire.Recursive.knowledgeSoundness_per_path setup guest correct X fallback
      parseFallback A depth fanout fanoutBound)
  intro c bad
  refine ⟨bad.1, ?_⟩
  intro good
  apply bad.2
  refine ⟨good.1, ?_⟩
  intro closed
  exact ⟨readOutput_matches setup guest (A c).1 (A c).2 depth _ bad.1,
    readOutput_verified setup guest _ depth _ (good.2 closed)⟩

/-- Per-node assumptions bound the application per-path comparison. -/
theorem knowledgeSoundness_per_path_of_assumptions (setup : Setup) (guest : GuestInterface setup)
    (correct : GuestCorrect guest) (X : Extractors)
    (fallback : NodeStatement setup × Proof setup) (parseFallback : Proof setup)
    {Coins : Type} [SampleableType Coins] (A : Coins → Statement setup × Wire.ProofBytes)
    (depth fanout : Nat)
    (fanoutBound : ∀ s w, (argument setup guest).Relation s w →
      ((argument setup guest).children w).length ≤ fanout)
    (ε : NodeAdversary Coins (List K) Commit.Digest → ℝ≥0∞)
    (εw εq : (Coins → NodeStatement setup × Proof setup) → Nat → ℝ≥0∞)
    (εb : (Coins → Batch.Transcript setup) → ℝ≥0∞)
    (nodes : Compiled.KeccakNodeExtractable X ε)
    (ci : LeanVmWitnessCI setup X εw) (query : LeanVmQueryRel setup X εq) (batch : Batch.BatchCI setup εb) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      Wire.Recursive.verifyRootBytes setup (A c).1 (A c).2 = true ∧
      ¬ AppGood setup guest
        (rootAdversary setup (Wire.Recursive.parsedAdversary setup parseFallback A) c).1 depth
        (extractTree setup guest X fallback parseFallback A depth c)
        (extract setup guest X fallback parseFallback A depth c)] ≤
      recursiveBudget_per_path setup guest X fallback parseFallback A depth fanout ε εw εq εb := by
  refine (prEvent_mono ($ᵗ Coins : ProbComp Coins) _ _ ?_).trans
    (Wire.Recursive.knowledgeSoundness_per_path_of_assumptions setup guest correct X fallback
      parseFallback A depth fanout fanoutBound ε εw εq εb nodes ci query batch)
  intro c bad
  refine ⟨bad.1, ?_⟩
  intro good
  apply bad.2
  refine ⟨good.1, ?_⟩
  intro closed
  exact ⟨readOutput_matches setup guest (A c).1 (A c).2 depth _ bad.1,
    readOutput_verified setup guest _ depth _ (good.2 closed)⟩

end LeanVmSecurity.Application
