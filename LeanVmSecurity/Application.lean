/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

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

/-- The root node statement, its extracted execution tree and the application output. -/
structure Extraction (setup : Setup) where
  /-- The root's node statement, with the fresh claim of its native bytecode evaluation. -/
  root : NodeStatement setup
  /-- The depth-bounded tree extracted from the root. -/
  tree : Generic.WitnessTree (NodeStatement setup) (Witness setup)
  /-- The root's claim lists and the signatures read from the tree. -/
  output : Output

/-- The application extractor on explicit coins: parse the root bytes, extract the deployed
guest's tree with the supplied node extractors and read its signatures. Bytes that do not parse
have no extraction. -/
def extract {Coins : Type} (X : Extractors)
    (A : Coins → Statement Aggregation.setup × Wire.ProofBytes) (depth : ℕ) (c : Coins) :
    Option (Extraction Aggregation.setup) :=
  let guest := GuestReader.interface Aggregation.setup
  (Wire.Recursive.extractTree Aggregation.setup guest X A depth c).map
    fun root => ⟨root.1, root.2, readOutput Aggregation.setup guest root.1.public depth root.2⟩

/-- Dictionary-backed specialization of the general application extractor. -/
def extractTargets {Coins : Type} (predict : Commit.Digest → Commit.Op)
    (A : Coins → Statement Aggregation.setup × Wire.ProofBytes) (depth : Nat) (c : Coins) :
    Option (Extraction Aggregation.setup) :=
  extract (targetExtractors predict) A depth c

/-- The output lists are strictly ordered and are the lists committed in the root's public input. -/
def Output.Matches {setup : Setup} (output : Output) (statement : Statement setup) : Prop :=
  output.xmssClaims.Pairwise (fun a b => a.orderKey < b.orderKey) ∧
    output.sphincsClaims.Pairwise (fun a b => a.orderKey < b.orderKey) ∧
    Wire.publicInputBytes statement.publicInput =
      ⟨({ statement with xmss := output.xmssClaims, sphincs := output.sphincsClaims }).digest.toArray⟩

/-- Each extracted claim has an extracted raw signature accepted by its actual scheme verifier. -/
def Output.Verified (output : Output) : Prop :=
  (∀ claim ∈ output.xmssClaims, ∃ signature ∈ output.xmssSignatures,
    signature.claim = claim ∧
      Signatures.verifyXmss claim.publicKey claim.message signature.bytes = true) ∧
  (∀ claim ∈ output.sphincsClaims, ∃ signature ∈ output.sphincsSignatures,
    signature.claim = claim ∧
      Signatures.verifySphincs claim.publicKey claim.message signature.bytes = true)

/-- A full extracted execution tree with matching claim lists, and a verified signature for
every published claim when its frontier is closed. No validity or closure hypothesis constrains
the extractor's output. -/
def AppGood (depth : ℕ) (extracted : Option (Extraction Aggregation.setup)) : Prop :=
  let guest := GuestReader.interface Aggregation.setup
  ∃ extraction ∈ extracted,
    Generic.Deep (fullArgument Aggregation.setup guest) depth extraction.root extraction.tree ∧
      extraction.output.Matches extraction.root.public ∧
      (FrontierClosed Aggregation.setup guest depth extraction.root extraction.tree →
        extraction.output.Verified)

/-- Root ordering checks strictly increasing claim keys. -/
theorem claimsOrdered_pairwise (claims : List SignatureClaim)
    (ordered : Wire.Recursive.claimsOrdered claims = true) :
    claims.Pairwise (fun a b => a.orderKey < b.orderKey) := by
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
          · subst claim; exact firstBound
          · exact firstBound.trans (List.rel_of_pairwise_cons restPairwise member)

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

/-- The accepted root's strict signer order gives ordered lists matching its public input. -/
theorem readOutput_matches (setup : Setup) (guest : GuestInterface setup)
    (statement : Statement setup) (bytes : Wire.ProofBytes) (depth : Nat)
    (tree : Generic.WitnessTree (NodeStatement setup) (Witness setup))
    (accepted : Wire.Recursive.verifyRootBytes setup statement bytes = true) :
    (readOutput setup guest statement depth tree).Matches statement := by
  have native := (Bool.and_eq_true_iff.mp accepted).1
  simp only [Wire.Recursive.nativeCheck, Bool.and_eq_true] at native
  obtain ⟨⟨⟨⟨⟨_, xmss⟩, sphincs⟩, _⟩, _⟩, _⟩ := native
  refine ⟨claimsOrdered_pairwise _ xmss, claimsOrdered_pairwise _ sphincs, ?_⟩
  rw [publicInputBytes_digest, Statement.publicInput, PublishedStatement.publicInput_digest]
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

/-- Recursive leanVM knowledge soundness for the deployed aggregation guest: from accepted root
bytes, the application extractor returns a full execution tree, the committed claim lists and,
at a closed frontier, a verified raw signature for every published claim, except with the five
game advantages on one tree adversary. -/
theorem knowledgeSoundness (correct : GuestCorrect (GuestReader.interface Aggregation.setup))
    {Coins : Type} [SampleableType Coins] (X : Extractors)
    (A : Coins → Statement Aggregation.setup × Wire.ProofBytes) (depth : ℕ) :
    let B := Wire.Recursive.treeAdversary Aggregation.setup
      (GuestReader.interface Aggregation.setup) X A depth
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      Wire.Recursive.verifyRootBytes Aggregation.setup (A c).1 (A c).2 = true ∧
        ¬ AppGood depth (extract X A depth c)] ≤
      Adv.merkleExtract B + Adv.witnessCI B + Adv.queryCI B + Adv.batchCI B +
        Adv.collision (collisionAdversary Aggregation.setup B) := by
  intro B
  refine (prEvent_mono ($ᵗ Coins : ProbComp Coins) _ _ ?_).trans
    (Wire.Recursive.knowledgeSoundness correct X A depth)
  intro c bad
  refine ⟨bad.1, fun extracted => bad.2 ?_⟩
  obtain ⟨proof, parsed, _⟩ := Wire.Recursive.parseRoot_accepted Aggregation.setup (A c).1 (A c).2 bad.1
  have present : (Wire.Recursive.parseRoot Aggregation.setup (A c).1 (A c).2).isSome := by
    simp only [parsed, Option.isSome_some]
  simp only [Wire.Recursive.Extracted, Wire.Recursive.extractTree, present, ↓reduceDIte,
    Option.mem_def, Option.some.injEq, exists_eq_left', TreeGood] at extracted
  refine ⟨_, by simp only [extract, Wire.Recursive.extractTree, present, ↓reduceDIte, Option.map_some]; rfl,
    extracted.1, readOutput_matches Aggregation.setup _ (A c).1 (A c).2 depth _ bad.1,
    fun closed => readOutput_verified Aggregation.setup _ _ depth _ (extracted.2 closed)⟩

end LeanVmSecurity.Application
