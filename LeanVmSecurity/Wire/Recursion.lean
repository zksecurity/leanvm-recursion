/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Wire.Soundness
public import LeanVmSecurity.Recursion.Deployed

/-! Production root checks and same-coins recursive soundness for root proof bytes. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

@[expose] public section
namespace LeanVmSecurity.Wire.Recursive
open LeanVmSecurity LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Recursion
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp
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

/-- Final native statement checks: bounded strict signer lists, DA binding, carried evaluation and
the deployment's program IV. -/
def nativeCheck (setup : Setup) (statement : Statement setup) : Bool :=
  decide (statement.xmss.length + statement.sphincs.length < 2 ^ 16) &&
    claimsOrdered statement.xmss && claimsOrdered statement.sphincs && daBound statement.da &&
    decide (setup.bytecodeMle statement.carried.point = statement.carried.value) &&
    decide (statement.iv = Transcript.programIV setup.bytecode)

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

/-- The full-width typed proof of root bytes; rejected bytes have none. -/
def parseRoot (setup : Setup) (statement : Statement setup) (bytes : ProofBytes) :
    Option (Proof setup) :=
  match parseAnnounced setup.program setup.choices bytes with
  | none => none
  | some parsed => some ⟨parsed.announcement, ⟨
      (compiled (setupData (parsed.announcement.params setup.choices ⟨fun _ => 0⟩))
        setup.bytecode statement.publicInput parsed.body).2, 0⟩⟩

/-- Accepted root bytes parse to a typed proof with typed root acceptance. -/
theorem parseRoot_accepted (setup : Setup) (statement : Statement setup) (bytes : ProofBytes)
    (accepted : verifyRootBytes setup statement bytes = true) :
    ∃ proof, parseRoot setup statement bytes = some proof ∧ rootAccepted setup statement proof := by
  obtain ⟨native, wire⟩ := Bool.and_eq_true_iff.mp accepted
  cases parsedEq : parseAnnounced setup.program setup.choices bytes with
  | none => simp only [verifyRootBytes, parsedEq, Bool.and_false, Bool.false_eq_true] at accepted
  | some parsed =>
    have checks : statement.announcement = parsed.announcement.val ∧
        check (setupData (parsed.announcement.params setup.choices ⟨fun _ => 0⟩))
          setup.bytecode statement.publicInput parsed.body = true := by
      simpa only [parsedEq, Bool.and_eq_true, decide_eq_true_eq] using wire
    have verified := (check_iff (parsed.announcement.params setup.choices statement.publicInput)
      setup.bytecode parsed.body).mp checks.2
    have eta : compiled (setupData (parsed.announcement.params setup.choices statement.publicInput))
        setup.bytecode statement.publicInput parsed.body =
      ⟨PUnit.unit, (compiled (setupData (parsed.announcement.params setup.choices statement.publicInput))
        setup.bytecode statement.publicInput parsed.body).2⟩ := by
      cases compiled (setupData (parsed.announcement.params setup.choices statement.publicInput))
        setup.bytecode statement.publicInput parsed.body with
      | mk statement proof => cases statement; rfl
    rw [eta] at verified
    have statementChecks := Bool.and_eq_true_iff.mp native
    simp only [parseRoot, parsedEq]
    refine ⟨_, rfl, ?_⟩
    change statement.announcement = parsed.announcement.val ∧
      Compiled.verify (parsed.announcement.params setup.choices statement.publicInput) setup.bytecode
        ⟨PUnit.unit, (compiled (setupData (parsed.announcement.params setup.choices ⟨fun _ => 0⟩))
          setup.bytecode statement.publicInput parsed.body).2⟩ ∧ _
    exact ⟨checks.1, verified, of_decide_eq_true (Bool.and_eq_true_iff.mp statementChecks.1).2,
      of_decide_eq_true statementChecks.2⟩

/-- Original coins on which the root proof parses. -/
abbrev ParsedCoins (setup : Setup) {Coins : Type}
    (A : Coins → Statement setup × ProofBytes) :=
  {c : Coins // (parseRoot setup (A c).1 (A c).2).isSome}

/-- The parsed root adversary retains the byte adversary and its original randomness. -/
def parsedAdversary (setup : Setup) {Coins : Type}
    (A : Coins → Statement setup × ProofBytes) (c : ParsedCoins setup A) :
    NodeStatement setup × Proof setup :=
  rootNode setup (A c.val).1 ((parseRoot setup (A c.val).1 (A c.val).2).get c.property)

/-- Successful parsing identifies the exact typed root on the restricted original coins. -/
theorem parsedAdversary_eq (setup : Setup) {Coins : Type}
    (A : Coins → Statement setup × ProofBytes) (c : ParsedCoins setup A) (proof : Proof setup)
    (parsed : parseRoot setup (A c.val).1 (A c.val).2 = some proof) :
    parsedAdversary setup A c = rootNode setup (A c.val).1 proof := by
  simp only [parsedAdversary, parsed, Option.get_some]

/-- Extract the parsed root using the supplied adversary-dependent node extractors. -/
def extractTree (setup : Setup) (guest : GuestInterface setup) (X : Extractors) {Coins : Type}
    (A : Coins → Statement setup × ProofBytes) (depth : Nat) (c : Coins) :
    Option (NodeStatement setup × Generic.WitnessTree (NodeStatement setup) (Witness setup)) :=
  if parsed : (parseRoot setup (A c).1 (A c).2).isSome then
    some ((parsedAdversary setup A ⟨c, parsed⟩).1,
      Extraction.tree setup guest X depth (parsedAdversary setup A) ⟨c, parsed⟩)
  else none

/-- Record the games on the same adversaries and coins as the parsed-root extraction. -/
def treeAdversary (setup : Setup) (guest : GuestInterface setup) (X : Extractors) {Coins : Type}
    (A : Coins → Statement setup × ProofBytes) (depth : Nat) : TreeAdversary setup Coins := fun c =>
  if parsed : (parseRoot setup (A c).1 (A c).2).isSome then
    Extraction.nodes setup guest X depth (parsedAdversary setup A) ⟨c, parsed⟩
  else []

/-- Target-only dictionaries recover the same parsed tree as the general extractor. -/
theorem extractTree_target (setup : Setup) (guest : GuestInterface setup)
    (predict : Commit.Digest → Commit.Op) {Coins : Type}
    (A : Coins → Statement setup × ProofBytes) (depth : Nat) (c : Coins) :
    extractTree setup guest (targetExtractors predict) A depth c =
      (parseRoot setup (A c).1 (A c).2).map (fun proof =>
        let root := rootNode setup (A c).1 proof
        (root.1, targetTree setup guest predict depth root)) := by
  simp only [extractTree]
  split
  · rename_i parsed
    rw [extraction_tree_target]
    obtain ⟨proof, eq⟩ := Option.isSome_iff_exists.mp parsed
    rw [parsedAdversary_eq setup A ⟨c, parsed⟩ proof eq, eq]
    rfl
  · rename_i rejected
    cases eq : parseRoot setup (A c).1 (A c).2 with
    | none => rfl
    | some proof => simp only [eq, Option.isSome_some, not_true_eq_false] at rejected

/-- The root bytes parse and their extracted tree is good. -/
def Extracted (setup : Setup) (guest : GuestInterface setup) (depth : Nat)
    (extracted : Option (NodeStatement setup × Generic.WitnessTree (NodeStatement setup) (Witness setup))) :
    Prop :=
  ∃ root ∈ extracted, TreeGood setup guest depth root.1 root.2

/-- Accepted root bytes yield a full execution tree and closed-frontier publication coverage,
except with the five game advantages for the supplied general node extractors. -/
theorem knowledgeSoundness (correct : GuestCorrect (GuestReader.interface Aggregation.setup))
    {Coins : Type} [SampleableType Coins] (X : Extractors)
    (A : Coins → Statement Aggregation.setup × ProofBytes) (depth : ℕ) :
    let guest := GuestReader.interface Aggregation.setup
    let B := treeAdversary Aggregation.setup guest X A depth
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      verifyRootBytes Aggregation.setup (A c).1 (A c).2 = true ∧
        ¬ Extracted Aggregation.setup guest depth
          (extractTree Aggregation.setup guest X A depth c)] ≤
      Adv.merkleExtract B + Adv.witnessCI B + Adv.queryCI B + Adv.batchCI B +
        Adv.collision (collisionAdversary Aggregation.setup B) := by
  intro guest B
  refine (prEvent_mono ($ᵗ Coins : ProbComp Coins) _ _ ?_).trans (bad_le_adv Aggregation.setup B)
  intro c bad
  obtain ⟨proof, parsed, accepted⟩ := parseRoot_accepted Aggregation.setup (A c).1 (A c).2 bad.1
  have present : (parseRoot Aggregation.setup (A c).1 (A c).2).isSome := by
    simp only [parsed, Option.isSome_some]
  let coins : ParsedCoins Aggregation.setup A := ⟨c, present⟩
  have root := parsedAdversary_eq Aggregation.setup A coins proof parsed
  by_contra good
  obtain ⟨verified, fresh, carried⟩ := rootNode_verifies Aggregation.setup guest _ _ accepted
  have deep := Extraction.sound Aggregation.setup guest correct X depth
    (parsedAdversary Aggregation.setup A) coins
    (root.symm ▸ verified) (root.symm ▸ fresh) (root.symm ▸ carried)
    fun node member nodeBad => good ⟨node, by
      simpa only [B, treeAdversary, present, ↓reduceDIte] using member, nodeBad⟩
  exact bad.2 ⟨_, by simp only [extractTree, present, ↓reduceDIte]; rfl,
    deep, coverage_propagates Aggregation.setup guest depth _ _ deep⟩

end LeanVmSecurity.Wire.Recursive
