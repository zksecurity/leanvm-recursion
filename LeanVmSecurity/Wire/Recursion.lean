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

/-- Parse the root bytes and extract the typed root's tree with the dictionary of the adversary's
listed Keccak inputs; bytes that do not parse have no extraction. -/
def extractTree (setup : Setup) (guest : GuestInterface setup) {Coins : Type}
    (A : Coins → Statement setup × ProofBytes × List ByteArray) (depth : Nat) (c : Coins) :
    Option (NodeStatement setup × Generic.WitnessTree (NodeStatement setup) (Witness setup)) :=
  (parseRoot setup (A c).1 (A c).2.1).map fun proof =>
    let root := rootNode setup (A c).1 proof
    (root.1, Extraction.tree setup guest (listed (A c).2.2) depth (fun _ : PUnit => root) PUnit.unit)

/-- Record the games of each coin's parsed-root extraction; rejected bytes record none. -/
def treeAdversary (setup : Setup) (guest : GuestInterface setup) {Coins : Type}
    (A : Coins → Statement setup × ProofBytes × List ByteArray) (depth : Nat) :
    TreeAdversary setup Coins := fun c =>
  match parseRoot setup (A c).1 (A c).2.1 with
  | some proof => Extraction.nodes setup guest (listed (A c).2.2) depth
      (fun _ : PUnit => rootNode setup (A c).1 proof) PUnit.unit
  | none => []

/-- The listed-input extraction is the shared dictionary traversal. -/
theorem extractTree_target (setup : Setup) (guest : GuestInterface setup) {Coins : Type}
    (A : Coins → Statement setup × ProofBytes × List ByteArray) (depth : Nat) (c : Coins) :
    extractTree setup guest A depth c =
      (parseRoot setup (A c).1 (A c).2.1).map (fun proof =>
        let root := rootNode setup (A c).1 proof
        (root.1, targetTree setup guest (Wire.dictionary (Wire.listedEntries Commit.hash (A c).2.2)) depth root)) := by
  simp only [extractTree, listed, extraction_tree_target]

/-- Every step recorded on these coins has its headline events equal to the generic record events at
Keccak-256, the production grinding probes, the production challenge table and the entries of the
adversary's listed inputs. -/
theorem treeAdversary_events (setup : Setup) (guest : GuestInterface setup) {Coins : Type}
    (A : Coins → Statement setup × ProofBytes × List ByteArray) (depth : Nat) (c : Coins) :
    ∀ node ∈ treeAdversary setup guest A depth c,
      (node.Grinds setup ↔ Compiled.Indexed.Grinds (compiledFamily setup)
        (Compiled.Indexed.grindProbes (compiledFamily setup) setup.bytecode) (compiledProof setup node.pair)) ∧
      (node.Unexplained setup ↔ Compiled.Indexed.Unexplained Commit.hash (compiledFamily setup)
        (Wire.listedEntries Commit.hash (A c).2.2) (compiledProof setup node.pair)) ∧
      (node.WitnessBad setup ↔ Compiled.Indexed.WitnessBad Commit.hash (compiledFamily setup)
        (Wire.listedEntries Commit.hash (A c).2.2)
        (Compiled.Indexed.challengeTable (compiledFamily setup) setup.bytecode) (compiledProof setup node.pair)) ∧
      (node.IncompleteQuery setup ↔ Compiled.Indexed.IncompleteQuery Commit.hash (compiledFamily setup)
        (Wire.listedEntries Commit.hash (A c).2.2)
        (Compiled.Indexed.challengeTable (compiledFamily setup) setup.bytecode) (compiledProof setup node.pair)) := by
  intro node member
  unfold treeAdversary at member
  split at member
  · exact listed_nodes_events setup guest (A c).2.2 depth _ PUnit.unit node member
  · exact (List.not_mem_nil member).elim

/-- The headline awareness event is the generic record grinding and awareness events of some recorded
step. -/
theorem awareTree_iff (setup : Setup) (guest : GuestInterface setup) {Coins : Type}
    (A : Coins → Statement setup × ProofBytes × List ByteArray) (depth : Nat) (c : Coins) :
    awareTree setup (treeAdversary setup guest A depth) c ↔
      ∃ node ∈ treeAdversary setup guest A depth c,
        Compiled.Indexed.Grinds (compiledFamily setup)
            (Compiled.Indexed.grindProbes (compiledFamily setup) setup.bytecode) (compiledProof setup node.pair) ∧
          Compiled.Indexed.Aware Commit.hash (compiledFamily setup) (Wire.listedEntries Commit.hash (A c).2.2)
            (Compiled.Indexed.challengeTable (compiledFamily setup) setup.bytecode) (compiledProof setup node.pair) := by
  apply exists_congr
  intro node
  constructor
  · rintro ⟨member, grinds, event⟩
    obtain ⟨grind, unexplained, -, query⟩ := treeAdversary_events setup guest A depth c node member
    exact ⟨member, grind.mp grinds, event.imp unexplained.mp query.mp⟩
  · rintro ⟨member, grinds, event⟩
    obtain ⟨grind, unexplained, -, query⟩ := treeAdversary_events setup guest A depth c node member
    exact ⟨member, grind.mpr grinds, event.imp unexplained.mpr query.mpr⟩

/-- The headline witness event is the generic record grinding and witness events of some recorded step. -/
theorem witnessCITree_iff (setup : Setup) (guest : GuestInterface setup) {Coins : Type}
    (A : Coins → Statement setup × ProofBytes × List ByteArray) (depth : Nat) (c : Coins) :
    witnessCITree setup (treeAdversary setup guest A depth) c ↔
      ∃ node ∈ treeAdversary setup guest A depth c,
        Compiled.Indexed.Grinds (compiledFamily setup)
            (Compiled.Indexed.grindProbes (compiledFamily setup) setup.bytecode) (compiledProof setup node.pair) ∧
          Compiled.Indexed.WitnessBad Commit.hash (compiledFamily setup) (Wire.listedEntries Commit.hash (A c).2.2)
            (Compiled.Indexed.challengeTable (compiledFamily setup) setup.bytecode) (compiledProof setup node.pair) := by
  apply exists_congr
  intro node
  constructor
  · rintro ⟨member, grinds, event⟩
    obtain ⟨grind, -, witness, -⟩ := treeAdversary_events setup guest A depth c node member
    exact ⟨member, grind.mp grinds, witness.mp event⟩
  · rintro ⟨member, grinds, event⟩
    obtain ⟨grind, -, witness, -⟩ := treeAdversary_events setup guest A depth c node member
    exact ⟨member, grind.mpr grinds, witness.mpr event⟩

/-- The root bytes parse and their extracted tree is good. -/
def Extracted (setup : Setup) (guest : GuestInterface setup) (depth : Nat)
    (extracted : Option (NodeStatement setup × Generic.WitnessTree (NodeStatement setup) (Witness setup))) :
    Prop :=
  ∃ root ∈ extracted, TreeGood setup guest depth root.1 root.2

/-- Accepted root bytes yield a full execution tree and closed-frontier publication coverage when
extraction reads only the adversary's listed Keccak inputs, except with the four game advantages. -/
theorem knowledgeSoundness (correct : GuestCorrect (GuestReader.interface Aggregation.setup))
    {Coins : Type} [SampleableType Coins]
    (A : Coins → Statement Aggregation.setup × ProofBytes × List ByteArray) (depth : ℕ) :
    let guest := GuestReader.interface Aggregation.setup
    let B := treeAdversary Aggregation.setup guest A depth
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      verifyRootBytes Aggregation.setup (A c).1 (A c).2.1 = true ∧
        ¬ Extracted Aggregation.setup guest depth (extractTree Aggregation.setup guest A depth c)] ≤
      Adv.aware B + Adv.witnessCI B + Adv.batchCI B +
        Adv.collision (collisionAdversary Aggregation.setup B) := by
  intro guest B
  refine (prEvent_mono ($ᵗ Coins : ProbComp Coins) _ _ ?_).trans (bad_le_adv Aggregation.setup B)
  intro c bad
  obtain ⟨proof, parsed, accepted⟩ := parseRoot_accepted Aggregation.setup (A c).1 (A c).2.1 bad.1
  by_contra good
  obtain ⟨verified, fresh, carried⟩ := rootNode_verifies Aggregation.setup guest _ _ accepted
  have deep := Extraction.sound Aggregation.setup guest correct (listed (A c).2.2) depth
    (fun _ : PUnit => rootNode Aggregation.setup (A c).1 proof) PUnit.unit verified fresh carried
    fun node member nodeBad => good ⟨node, by simpa only [B, treeAdversary, parsed] using member,
      nodeBad⟩
  exact bad.2 ⟨_, by simp only [extractTree, parsed, Option.map_some]; rfl,
    deep, coverage_propagates Aggregation.setup guest depth _ _ deep⟩

end LeanVmSecurity.Wire.Recursive
