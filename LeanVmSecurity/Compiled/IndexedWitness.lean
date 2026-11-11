/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.Indexed
public import LeanVmSecurity.Compiled.WitnessCertificate

/-! Authenticated witness CI for adversarially selected production layouts. -/

set_option autoImplicit false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

@[expose] public section
namespace LeanVmSecurity.Compiled.Indexed
open LeanVmSecurity.Field LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp StandardBcs
open MixedMerkleTree.Knowledge (ExtractorMap)
open scoped ENNReal

/-- Root-only trees enumerate exactly one leaf or child-compression operation at every node. -/
def rootPositions (height : ℕ) : List MixedMerkleTree.Knowledge.Position :=
  (List.range (height + 1)).flatMap fun depth => (List.range (2 ^ depth)).map fun index =>
    ⟨depth, index, if depth = height then .leaf else .children⟩

/-- The executable node enumeration is exactly VCVio's root-only position set. -/
theorem mem_rootPositions (height : ℕ) (v : MixedMerkleTree.Knowledge.Position) :
    v ∈ rootPositions height ↔ v ∈ MixedMerkleTree.Knowledge.positions height 0 (fun _ => false) := by
  rw [MixedMerkleTree.Knowledge.mem_positions]
  simp only [rootPositions, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨depth, bounded, index, indexed, rfl⟩
    by_cases last : depth = height <;>
      simp_all [MixedMerkleTree.Knowledge.Position.Valid]
    omega
  · rcases v with ⟨depth, index, stage⟩
    rintro ⟨_, bounded, indexed, valid⟩
    dsimp only at bounded indexed valid
    refine ⟨depth, by omega, index, indexed, ?_⟩
    cases stage with
    | leaf => simp only at valid; simp only [valid, ↓reduceIte]
    | children =>
        simp only at valid
        simp only [Nat.ne_of_lt valid, ↓reduceIte]
    | payload => exact (Bool.false_ne_true valid.2).elim
    | injection => exact (Bool.false_ne_true valid.2).elim

/-- Commitment occurrences and their concrete root-only node positions have a canonical finite list. -/
def positionList {S Coins : Type} (family : Family S) (A : Coins → Proof family) (c : Coins) :
    List (ℕ × MixedMerkleTree.Knowledge.Position) :=
  let shapes := treeShapes (family.params (A c).1).schedule (family.params (A c).1).semanticRowWords
  (List.finRange shapes.length).flatMap fun slot =>
    (rootPositions (shapes[slot]).1).map fun v => (slot.val, v)

/-- The operational occurrence list enumerates exactly the selected analytical position set. -/
theorem mem_positionList {S Coins : Type} (family : Family S) (A : Coins → Proof family) (c : Coins)
    (position : ℕ × MixedMerkleTree.Knowledge.Position) :
    position ∈ positionList family A c ↔ position ∈ positions family A c := by
  classical
  simp only [positionList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    mem_rootPositions, positions, Finset.mem_image, merklePositions, Finset.mem_biUnion,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨slot, v, member, rfl⟩
    exact ⟨(slot, v), ⟨slot, v, member, rfl⟩, rfl⟩
  · rintro ⟨⟨slot, v⟩, ⟨other, u, member, equal⟩, rfl⟩
    cases equal
    exact ⟨slot, v, member, rfl⟩

/-- The statement chooses its executable schemas and the authentication shape of its compiled key. -/
def witnessRefinement {S : Type} (family : Family S) :
    WitnessKnowledgeCertificate (Com := Commit.Digest) (coin family)
      (fun s => Compose.inputState (family.params s)) (fun s => certificate (family.params s)) where
  toWitnessCIRelation := BadAnnotation.relation (coin family)
    (fun s => Compose.inputState (family.params s)) (fun s => extractor (family.params s))
    (fun s => composedSchemas (family.params s)) (fun s => composedAnnotation (family.params s))
    (fun key => (presentation (family.params key.1)).PrefixAuthentication key.2)
    (fun key words auth => (presentation (family.params key.1)).authenticatePrefix Commit.hash key.2 words auth)
  escape_subset s path messages table rank selected hs escape := by
    rw [certificate_extractor] at escape
    exact annotated_escape_subset (coin family s) (composedSchemas (family.params s)) _
      (composedAnnotation (family.params s)) path messages table rank selected hs escape

/-- The authenticated output of the production witness game. -/
abbrev WitnessOutput {S : Type} (family : Family S) :=
  WitnessCIOutput (witnessRefinement family).toWitnessCIRelation

/-- The production witness checker with an explicit raw-byte hash and challenge table. -/
def checkWith {S : Type} (family : Family S) (hash : ByteArray → Commit.Digest)
    (challenges : Challenges family) (output : Option (WitnessOutput family)) : Bool := match output with
  | none => false
  | some ⟨key, words, auth⟩ =>
      let relation := (witnessRefinement family).toWitnessCIRelation
      (!relation.isQuery key || relation.complete key words) &&
        prefixConsistent (coin family key.1) key.2 words (StateRestoration.Table.fibre challenges key.1)
          (fun pre => relation.challengeEq ⟨key.1, pre⟩) &&
        (presentation (family.params key.1)).authenticatePrefix hash key.2 words auth &&
        relation.check key words (challenges key)

/-- At Keccak-256 the explicit checker is the production witness checker. -/
theorem checkWith_concrete {S : Type} (family : Family S) (challenges : Challenges family)
    (output : Option (WitnessOutput family)) :
    checkWith family Commit.hash challenges output =
      witnessCheck (witnessRefinement family).toWitnessCIRelation challenges output := by
  cases output with
  | none => rfl
  | some output => rfl

section Generic
variable (hash : ByteArray → Commit.Digest)

/-- The same uniform node adversaries supply all paths used by indexed authentication. -/
def authenticationOperations {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) (slot : ℕ) :
    MixedMerkleTree.Knowledge.Position → MixedMerkleTree.Knowledge.Op (List K) Commit.Digest :=
  fun v => X v (nodeAdversary hash family A X slot v) c

/-- Every indexed mask is the maximal authenticated mask of the root in the selected proof. -/
theorem messages_eq_authenticatedMasks {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) :
    messages hash family A X c = (presentation (family.params (A c).1)).maskedMessages hash (A c).2.1
      (authenticationOperations hash family A X c) 0 := by
  apply Presentation.messages_eq_maskedMessages hash _ _ (A c).2.2
  intro slot tree member
  change (trees (family.params (A c).1) ⟨PUnit.unit, (A c).2⟩)[slot]? = some tree at member
  have same : treeAt family A slot c = tree := by
    simp only [treeAt, member, Option.getD_some]
  simp only [Nat.zero_add]
  funext i
  simp only [leaves, same, leafMaskNat, Commit.rootAuthentication, authenticationOperations,
    merkleAdversary, Commit.mixedAdversary]
  split <;> rfl

/-- Each selected indexed prefix authenticates independently of acceptance and node agreement. -/
theorem messages_authenticate {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) (rank : ℕ)
    (selected : (pre : StateRestoration.Prefix PUnit (compiledCoin Commit.Digest (coin family (A c).1))) ×
      PrefixMessages (coin family (A c).1) pre)
    (hs : selectedPrefix (coin family (A c).1) (A c).2.1 (messages hash family A X c) rank = some selected) :
    (presentation (family.params (A c).1)).authenticatePrefix hash selected.1 selected.2
      ((presentation (family.params (A c).1)).prefixAuthentication hash selected.1
        (authenticationOperations hash family A X c) 0) = true := by
  rw [messages_eq_authenticatedMasks] at hs
  exact Presentation.maskedMessages_authenticate hash _ _ _ 0 rank selected hs

/-- The indexed reduction retains the actual statement, selected masked prefix and its paths. -/
def witnessAdversary {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (X : ExtractorMap Coins (List K) Commit.Digest) (rank : ℕ) : Coins → Option (WitnessOutput family) :=
  reductionAdversary (witnessRefinement family).toWitnessCIRelation (fun c => toProof family (A c))
    (messages hash family A X) (fun c pre => (presentation (family.params (A c).1)).prefixAuthentication hash pre
      (authenticationOperations hash family A X c) 0) rank

/-- Query escape retains extractor dependence only at column-query keys with incomplete prefixes. -/
def QueryBad {S Coins : Type} (family : Family S) (challenges : Challenges family) (A : Coins → Proof family)
    (X : ExtractorMap Coins (List K) Commit.Digest) (rank : ℕ) (c : Coins) : Prop :=
  QueryEscape (witnessRefinement family).toWitnessCIRelation
    (fun s => Compose.inputState (family.params s)) (fun s => certificate (family.params s))
    (fun c => toProof family (A c)) (messages hash family A X) challenges rank c

/-- Every indexed escape outside an incomplete query prefix wins the authenticated game on
precisely the same coins. -/
theorem escape_split {S Coins : Type} (family : Family S) (challenges : Challenges family)
    (A : Coins → Proof family) (X : ExtractorMap Coins (List K) Commit.Digest) (rank : ℕ) (c : Coins)
    (escape : escapeAt (coin family (A c).1) (certificate (family.params (A c).1)).extractor
      (A c).2.1 (messages hash family A X c) (StateRestoration.Table.fibre challenges (A c).1) rank) :
    checkWith family hash challenges (witnessAdversary hash family A X rank c) = true ∨
      QueryBad hash family challenges A X rank c := by
  obtain ⟨selected, hs⟩ := selectedPrefix_some_of_escape _ _ _ _ _ rank escape
  by_cases residual : (witnessRefinement family).isQuery ⟨(A c).1, selected.1⟩ = true ∧
      (witnessRefinement family).complete ⟨(A c).1, selected.1⟩ selected.2 = false
  · exact Or.inr ⟨⟨selected, hs, residual⟩, escape⟩
  · left
    have admitted : (!(witnessRefinement family).isQuery ⟨(A c).1, selected.1⟩ ||
        (witnessRefinement family).complete ⟨(A c).1, selected.1⟩ selected.2) = true := by
      cases hq : (witnessRefinement family).isQuery ⟨(A c).1, selected.1⟩ <;>
        cases hc : (witnessRefinement family).complete ⟨(A c).1, selected.1⟩ selected.2 <;> simp_all
    have bad := (witnessRefinement family).escape_subset _ _ _ _ rank selected hs escape
    have consistent := prefixConsistent_of_escape _ _ _ _ _
      (fun pre => (witnessRefinement family).challengeEq ⟨(A c).1, pre⟩) rank selected hs escape
    have authenticated := messages_authenticate hash family A X c rank selected hs
    simp only [witnessAdversary, reductionAdversary, toProof, hs, Option.map_some, checkWith,
      admitted, consistent, Bool.true_and]
    exact Bool.and_eq_true_iff.mpr ⟨authenticated, ((witnessRefinement family).check_iff _ _ _).mpr bad⟩

/-- Accepted indexed extraction failure exposes node failure, an authenticated witness-game win, or
a query escape on an incomplete prefix. -/
theorem failure_witness_events {S Coins : Type} (family : Family S) (challenges : Challenges family)
    (A : Coins → Proof family) (X : ExtractorMap Coins (List K) Commit.Digest)
    (c : Coins) (bad : openingVerify hash family challenges (A c) ∧
      ¬ (Compose.inputState (family.params (A c).1)).holds (compositeExtractor hash family A X c)) :
    NodeBad hash family A X c ∨
    (∃ rank < count (family.params (A c).1),
      checkWith family hash challenges (witnessAdversary hash family A X rank c) = true) ∨
    ∃ rank < count (family.params (A c).1), QueryBad hash family challenges A X rank c := by
  rcases failure_events hash family challenges A X c bad with node | ⟨rank, bound, escape⟩
  · exact Or.inl node
  · rcases escape_split hash family challenges A X rank c escape with algebraic | query
    · exact Or.inr (Or.inl ⟨rank, bound, algebraic⟩)
    · exact Or.inr (Or.inr ⟨rank, bound, query⟩)

end Generic

/-- The algebraic game runs the computable checker on the selected indexed extraction. -/
noncomputable def witnessCI {S Coins : Type} [SampleableType Coins] (family : Family S)
    (bytecode : ByteArray) (A : Coins → Proof family) (X : ExtractorMap Coins (List K) Commit.Digest)
    (rank : ℕ) : ℝ≥0∞ :=
  StandardBcs.witnessCI (witnessRefinement family).toWitnessCIRelation (challengeTable family bytecode)
    (witnessAdversary Commit.hash family A X rank)

/-- The residual query game is restricted to column queries on incomplete prefixes. -/
noncomputable def queryRel {S Coins : Type} [SampleableType Coins] (family : Family S)
    (bytecode : ByteArray) (A : Coins → Proof family) (X : ExtractorMap Coins (List K) Commit.Digest)
    (rank : ℕ) : ℝ≥0∞ :=
  Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[QueryBad Commit.hash family (challengeTable family bytecode) A X rank c]

/-- The witness-game union runs the same adversary and extractor once for all attained ranks. -/
noncomputable def witnessError {S Coins : Type} [SampleableType Coins] (family : Family S)
    (bytecode : ByteArray) (A : Coins → Proof family) (X : ExtractorMap Coins (List K) Commit.Digest) : ℝ≥0∞ :=
  Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[∃ rank < count (family.params (A c).1),
    witnessCheck (witnessRefinement family).toWitnessCIRelation (challengeTable family bytecode)
      (witnessAdversary Commit.hash family A X rank c) = true]

/-- The residual query union retains only attained column-query ranks with incomplete prefixes. -/
noncomputable def queryError {S Coins : Type} [SampleableType Coins] (family : Family S)
    (bytecode : ByteArray) (A : Coins → Proof family) (X : ExtractorMap Coins (List K) Commit.Digest) : ℝ≥0∞ :=
  Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[∃ rank < count (family.params (A c).1),
    QueryBad Commit.hash family (challengeTable family bytecode) A X rank c]

/-- Indexed knowledge failure is contained in the same-coins node, witness-game and residual query union. -/
theorem knowledgeSoundness_witness_union {S Coins : Type} [SampleableType Coins] (family : Family S)
    (bytecode : ByteArray) (A : Coins → Proof family) (X : ExtractorMap Coins (List K) Commit.Digest) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      verify Commit.hash family (challengeTable family bytecode) bytecode (A c) ∧
        ¬ (Compose.inputState (family.params (A c).1)).holds (compositeExtractor Commit.hash family A X c)] ≤
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      NodeBad Commit.hash family A X c ∨
      (∃ rank < count (family.params (A c).1), witnessCheck (witnessRefinement family).toWitnessCIRelation
        (challengeTable family bytecode) (witnessAdversary Commit.hash family A X rank c) = true) ∨
      ∃ rank < count (family.params (A c).1),
        QueryBad Commit.hash family (challengeTable family bytecode) A X rank c] := by
  refine prEvent_mono _ _ _ fun c bad => ?_
  simpa only [checkWith_concrete] using
    failure_witness_events Commit.hash family (challengeTable family bytecode) A X c
      ⟨verify_openingVerify Commit.hash family _ bytecode _ bad.1, bad.2⟩

/-- The indexed decomposition charges no mask penalty and leaves only incomplete query escapes
extractor-relative. -/
theorem knowledgeSoundness_witness {S Coins : Type} [SampleableType Coins] (family : Family S)
    (bytecode : ByteArray) (A : Coins → Proof family) (X : ExtractorMap Coins (List K) Commit.Digest) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      verify Commit.hash family (challengeTable family bytecode) bytecode (A c) ∧
        ¬ (Compose.inputState (family.params (A c).1)).holds (compositeExtractor Commit.hash family A X c)] ≤
      merkleError family A X + witnessError family bytecode A X + queryError family bytecode A X := by
  exact (knowledgeSoundness_witness_union family bytecode A X).trans
    ((prEvent_or_le _ _ _).trans
      ((add_le_add le_rfl (prEvent_or_le _ _ _)).trans_eq (add_assoc _ _ _).symm))

/-- The attained-rank union of actual witness-game checks is bounded by their individual games. -/
theorem witnessError_le {S Coins : Type} [SampleableType Coins] (family : Family S)
    (bytecode : ByteArray) (A : Coins → Proof family) (X : ExtractorMap Coins (List K) Commit.Digest)
    (ε : ℕ → ℝ≥0∞) (bound : ∀ rank, witnessCI family bytecode A X rank ≤ ε rank) :
    witnessError family bytecode A X ≤ ∑' rank : RankIndex family A, ε rank.val := by
  classical
  let : Fintype (RankIndex family A) := by
    simpa only [RankIndex, Finset.mem_range] using
      attainableFintype (fun c => Finset.range (count (family.params (A c).1)))
  rw [tsum_fintype]
  refine (prEvent_mono ($ᵗ Coins : ProbComp Coins) _
    (fun c => ∃ rank : RankIndex family A, witnessCheck (witnessRefinement family).toWitnessCIRelation
      (challengeTable family bytecode) (witnessAdversary Commit.hash family A X rank.val c) = true) ?_).trans
      ((prEvent_exists_le _ _).trans (Finset.sum_le_sum fun rank _ => ?_))
  · intro c ⟨rank, bounded, bad⟩
    exact ⟨⟨rank, c, bounded⟩, bad⟩
  · simpa only [witnessCI, StandardBcs.witnessCI, witnessCIGame, bind_pure_comp, prEvent_map] using bound rank.val

/-- The attained-rank query union is bounded using only the query residual games. -/
theorem queryError_le {S Coins : Type} [SampleableType Coins] (family : Family S)
    (bytecode : ByteArray) (A : Coins → Proof family) (X : ExtractorMap Coins (List K) Commit.Digest)
    (ε : ℕ → ℝ≥0∞) (bound : ∀ rank, queryRel family bytecode A X rank ≤ ε rank) :
    queryError family bytecode A X ≤ ∑' rank : RankIndex family A, ε rank.val := by
  classical
  let : Fintype (RankIndex family A) := by
    simpa only [RankIndex, Finset.mem_range] using
      attainableFintype (fun c => Finset.range (count (family.params (A c).1)))
  rw [tsum_fintype]
  refine (prEvent_mono ($ᵗ Coins : ProbComp Coins) _
    (fun c => ∃ rank : RankIndex family A,
      QueryBad Commit.hash family (challengeTable family bytecode) A X rank.val c) ?_).trans
      ((prEvent_exists_le _ _).trans (Finset.sum_le_sum fun rank _ => bound rank.val))
  intro c ⟨rank, bounded, bad⟩
  exact ⟨⟨rank, c, bounded⟩, bad⟩

/-- Witness-game assumptions bound the actual authenticated output game at each rank. -/
def LeanVmWitnessCI {S Coins : Type} [SampleableType Coins] (family : Family S) (bytecode : ByteArray)
    (X : ExtractorMap Coins (List K) Commit.Digest) (ε : (Coins → Proof family) → ℕ → ℝ≥0∞) : Prop :=
  ∀ A rank, witnessCI family bytecode A X rank ≤ ε A rank

/-- Extractor-relative assumptions apply only to residual query games. -/
def LeanVmQueryRel {S Coins : Type} [SampleableType Coins] (family : Family S) (bytecode : ByteArray)
    (X : ExtractorMap Coins (List K) Commit.Digest) (ε : (Coins → Proof family) → ℕ → ℝ≥0∞) : Prop :=
  ∀ A rank, queryRel family bytecode A X rank ≤ ε A rank

/-- Node, witness-game and residual query assumptions bound the selected finite schedules. -/
theorem knowledgeSoundness_witness_of_assumptions {S Coins : Type} [SampleableType Coins] (family : Family S)
    (bytecode : ByteArray) (A : Coins → Proof family) (X : ExtractorMap Coins (List K) Commit.Digest)
    (ε : MixedMerkleTree.Knowledge.NodeAdversary Coins (List K) Commit.Digest → ℝ≥0∞)
    (εw εq : (Coins → Proof family) → ℕ → ℝ≥0∞)
    (nodes : KeccakNodeExtractable X ε)
    (algebraic : LeanVmWitnessCI family bytecode X εw) (queries : LeanVmQueryRel family bytecode X εq) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      verify Commit.hash family (challengeTable family bytecode) bytecode (A c) ∧
        ¬ (Compose.inputState (family.params (A c).1)).holds (compositeExtractor Commit.hash family A X c)] ≤
      (∑' position : PositionIndex family A,
        ε (nodeAdversary Commit.hash family A X position.val.1 position.val.2)) +
      (∑' rank : RankIndex family A, εw A rank.val) + ∑' rank : RankIndex family A, εq A rank.val := by
  exact (knowledgeSoundness_witness family bytecode A X).trans
    (add_le_add (add_le_add (merkleError_le family A X ε nodes)
      (witnessError_le family bytecode A X (εw A) (algebraic A)))
      (queryError_le family bytecode A X (εq A) (queries A)))

end LeanVmSecurity.Compiled.Indexed
