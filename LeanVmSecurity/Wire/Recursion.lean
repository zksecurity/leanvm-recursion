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

/-- The root node and its target-extracted tree, when the root bytes parse. -/
def extractTree (setup : Setup) (guest : GuestInterface setup)
    (predict : Commit.Digest → Commit.Op) (statement : Statement setup) (bytes : ProofBytes)
    (depth : ℕ) : Option (NodeStatement setup × Generic.WitnessTree (NodeStatement setup) (Witness setup)) :=
  (parseRoot setup statement bytes).map fun proof =>
    let root := rootNode setup statement proof
    (root.1, targetTree setup guest predict depth root)

/-- One adversary records the game data of every actual node extracted from parsed root bytes. -/
def treeAdversary (setup : Setup) (guest : GuestInterface setup)
    (predict : Commit.Digest → Commit.Op) {Coins : Type}
    (A : Coins → Statement setup × ProofBytes) (depth : ℕ) : TreeAdversary setup Coins := fun c =>
  ((parseRoot setup (A c).1 (A c).2).map fun proof =>
    targetNodes setup guest predict depth (rootNode setup (A c).1 proof)).getD []

/-- The root bytes parse and their extracted tree is good. -/
def Extracted (setup : Setup) (guest : GuestInterface setup) (depth : ℕ)
    (extracted : Option (NodeStatement setup × Generic.WitnessTree (NodeStatement setup) (Witness setup))) :
    Prop :=
  ∃ root ∈ extracted, TreeGood setup guest depth root.1 root.2

/-- Accepted root bytes of the deployed guest have a full extracted execution tree and, at a
closed frontier, publication coverage, except with the five game advantages. -/
theorem knowledgeSoundness (correct : GuestCorrect (GuestReader.interface Aggregation.setup))
    {Coins : Type} [SampleableType Coins] (predict : Commit.Digest → Commit.Op)
    (A : Coins → Statement Aggregation.setup × ProofBytes) (depth : ℕ) :
    let guest := GuestReader.interface Aggregation.setup
    let B := treeAdversary Aggregation.setup guest predict A depth
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      verifyRootBytes Aggregation.setup (A c).1 (A c).2 = true ∧
        ¬ Extracted Aggregation.setup guest depth
          (extractTree Aggregation.setup guest predict (A c).1 (A c).2 depth)] ≤
      Adv.merkleExtract B + Adv.witnessCI B + Adv.queryCI B + Adv.batchCI B +
        Adv.collision (collisionAdversary Aggregation.setup B) := by
  intro guest B
  refine (prEvent_mono ($ᵗ Coins : ProbComp Coins) _ _ ?_).trans (bad_le_adv Aggregation.setup B)
  intro c bad
  obtain ⟨proof, parsed, accepted⟩ := parseRoot_accepted Aggregation.setup (A c).1 (A c).2 bad.1
  by_contra good
  obtain ⟨verified, fresh, carried⟩ := rootNode_verifies Aggregation.setup guest _ _ accepted
  have deep := targetTree_sound Aggregation.setup guest correct predict depth
    (rootNode Aggregation.setup (A c).1 proof) verified fresh carried
    fun node member nodeBad => good ⟨node, by simpa only [B, treeAdversary, parsed, Option.map_some,
      Option.getD_some] using member, nodeBad⟩
  exact bad.2 ⟨_, by simp only [extractTree, parsed, Option.map_some]; rfl,
    deep, coverage_propagates Aggregation.setup guest depth _ _ deep⟩

end LeanVmSecurity.Wire.Recursive
