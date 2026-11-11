/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.Soundness
public import LeanVmSecurity.Compiled.Statement

/-! Standard-model extraction for adversaries choosing both the layout and the public input.
The statement-indexed carriers retain each production stack's own dimensions. -/

set_option autoImplicit false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

@[expose] public section
namespace LeanVmSecurity.Compiled.Indexed
open LeanVmSecurity.Field LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp
open MixedMerkleTree.Knowledge (ExtractorMap NodeAdversary Position)
open scoped ENNReal

/-- A production parameter family indexed by the entire adversarial statement. -/
structure Family (S : Type) where
  /-- The globally fixed semantic program. -/
  program : Semantics.Program
  /-- The public input bound by each statement. -/
  publicInput : S → Semantics.PublicInput
  /-- The statement's physical dimensions and certified parameters. -/
  parameters : (s : S) → Parameters program (publicInput s)

/-- The physical stack dimension at a statement. -/
abbrev Family.vars {S : Type} (family : Family S) (s : S) := (family.parameters s).1

/-- The Keccak pack dimension at a statement. -/
abbrev Family.packs {S : Type} (family : Family S) (s : S) := (family.parameters s).2.1

/-- The concrete parameters selected by a statement. -/
abbrev Family.params {S : Type} (family : Family S) (s : S) := (family.parameters s).2.2

/-- The concrete production family selects parameters from the checked announcement in a statement. -/
def productionFamily (prog : Semantics.Program) (choices : Instance.JohnsonChoices) :
    Family {s : Statement // s.announcement.Valid prog} where
  program := prog
  publicInput s := s.val.publicInput
  parameters s := ⟨Instance.stackVars prog s.val.announcement.layout, Instance.packs s.val.announcement.layout,
    CheckedAnnouncement.params ⟨s.val.announcement, s.property⟩ choices s.val.publicInput⟩

/-- A statement selects its own public-coin protocol. -/
def coin {S : Type} (family : Family S) (s : S) := Compiled.coin (family.params s)

/-- A proof body belongs to the protocol selected by its chosen statement. -/
abbrev Proof {S : Type} (family : Family S) := Σ s : S, ProofBody (family.params s)

/-- The StandardBCS proof retains the selected statement and its dependent body. -/
def toProof {S : Type} (family : Family S) (proof : Proof family) :
    StandardBcs.FSProof S Commit.Digest Openings (coin family) := ⟨proof.1, proof.2⟩

/-- A challenge table for every statement's own compiled protocol. -/
abbrev Challenges {S : Type} (family : Family S) :=
  StateRestoration.Table S PUnit (fun s => StandardBcs.compiledCoin Commit.Digest (coin family s))

/-- The statement seeds the challenge table for its own protocol shape. -/
def challengeTable {S : Type} (family : Family S) (bytecode : ByteArray) : Challenges family :=
  fun key => Compiled.challengeTable (family.params key.1) bytecode ⟨PUnit.unit, key.2⟩

section Generic
variable (hash : ByteArray → Commit.Digest)

/-- Authenticated opening, setup announcement and grinding checks for the selected parameters. -/
def accept {S : Type} (family : Family S) (bytecode : ByteArray)
    (proof : StandardBcs.FSProof S Commit.Digest Openings (coin family)) : Prop :=
  Compiled.accept hash (family.params proof.1) bytecode ⟨PUnit.unit, proof.2⟩

/-- Verification uses the statement-indexed protocol and the supplied challenge table. -/
def verify {S : Type} (family : Family S) (challenges : Challenges family) (bytecode : ByteArray)
    (proof : Proof family) : Prop :=
  StandardBcs.verify (coin family) challenges (accept hash family bytecode) (toProof family proof)

/-- A missing commitment occurrence has no authenticated rows. -/
def treeAt {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (slot : ℕ) (c : Coins) : TreeOpening :=
  (trees (family.params (A c).1) ⟨PUnit.unit, (A c).2⟩)[slot]?.getD
    ⟨Vector.replicate 32 0, 0, 0, 0, ⟨[], ⟨[], []⟩⟩⟩

/-- Every occurrence uses the root, shape and openings of the coin-selected announcement. -/
def merkleAdversary {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (slot : ℕ) : MixedMerkleTree.Knowledge.MerkleAdversary Coins (List K) Commit.Digest := fun c =>
  let tree := treeAt family A slot c
  Commit.mixedAdversary hash tree.height tree.rowWords tree.leafWords
    (fun c => let tree := treeAt family A slot c
      (tree.root, tree.opening.queries, tree.opening.batch)) c

/-- Node extraction shares one adversary across varying heights; parent targets use that same
adversary's assigned extractor, rather than freezing the chosen statement on each coin. -/
def nodeAdversary {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (X : ExtractorMap Coins (List K) Commit.Digest) (slot : ℕ) (position : MixedMerkleTree.Knowledge.Position) :
    NodeAdversary Coins (List K) Commit.Digest := fun c =>
  let target := match _hp : position.parent 0 (fun _ => false) with
    | none => (merkleAdversary hash family A slot c).1.getD position.index (Commit.leafWith hash [])
    | some (parent, right) =>
      let children := MixedMerkleTree.Knowledge.opChildren (Commit.leafWith hash [])
        (X parent (nodeAdversary family A X slot parent) c)
      if right then children.2 else children.1
  (target, MixedMerkleTree.Knowledge.revealedOps (Commit.leafWith hash) (Commit.pairWith hash) []
    (treeAt family A slot c).height 0 (fun _ => false)
    (merkleAdversary hash family A slot) position c)
termination_by position.rank
decreasing_by exact Position.parent_rank_lt 0 (fun _ => false) _ _ _ _hp

/-- The finite commitment positions of the announcement selected on these coins. -/
noncomputable def positions {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (c : Coins) : Finset (ℕ × MixedMerkleTree.Knowledge.Position) :=
  (merklePositions (family.params (A c).1).schedule (family.params (A c).1).semanticRowWords).image
    (fun position => (position.1.val, position.2))

/-- Extracted masks reveal exactly the paths whose uniform node predictions hash to the selected root. -/
def leaves {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) (slot index : ℕ) : Option (List K) :=
  let tree := treeAt family A slot c
  let operations := fun v => X v (nodeAdversary hash family A X slot v) c
  if index < 2 ^ tree.height then
    if MixedMerkleTree.Knowledge.checkPositionPath (Commit.leafWith hash) (Commit.pairWith hash) []
        tree.height 0 (fun _ => false) (merkleAdversary hash family A slot c).1 operations
        ⟨tree.height, index, .leaf⟩ then
      some (MixedMerkleTree.Knowledge.opPayload [] (operations ⟨tree.height, index, .leaf⟩))
    else none
  else none

/-- Reconstruct the selected protocol's oracle messages from the same-coins leaf image. -/
def messages {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) :=
  (presentation (family.params (A c).1)).messages (A c).2.1 (leaves hash family A X c) 0

/-- The extracted physical stack has the dimension of the adversary's chosen statement. -/
def compositeExtractor {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) :
    Whir.Table K (family.vars (A c).1) :=
  extractMessages (family.params (A c).1) (A c).2.1 (messages hash family A X c)

/-- Some authenticated node preimage differs from its assigned same-coins prediction. -/
def NodeBad {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) : Prop :=
  ∃ position ∈ positions family A c,
    MixedMerkleTree.Knowledge.NodeBad (Commit.answerWith hash)
      (nodeAdversary hash family A X position.1 position.2)
      (X position.2 (nodeAdversary hash family A X position.1 position.2)) c

/-- A coin-selected tree position is among the selected protocol's commitment positions. -/
theorem position_mem {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (c : Coins) (slot : ℕ)
    (bound : slot < (trees (family.params (A c).1) ⟨PUnit.unit, (A c).2⟩).length)
    (v : MixedMerkleTree.Knowledge.Position)
    (member : v ∈ MixedMerkleTree.Knowledge.positions (treeAt family A slot c).height 0 (fun _ => false)) :
    (slot, v) ∈ positions family A c := by
  classical
  have shapes := trees_shapes (family.params (A c).1) ⟨PUnit.unit, (A c).2⟩
  have lengths := congrArg List.length shapes
  simp only [List.length_map] at lengths
  have shapeBound : slot < (treeShapes (family.params (A c).1).schedule
      (family.params (A c).1).semanticRowWords).length := lengths ▸ bound
  have shape := congrArg (fun xs : List (ℕ × ℕ × ℕ) => xs[slot]?.getD (0, 0, 0)) shapes
  simp only [List.getElem?_map, List.getElem?_eq_getElem bound,
    List.getElem?_eq_getElem shapeBound, Option.map_some, Option.getD_some] at shape
  have height : (treeAt family A slot c).height =
      ((treeShapes (family.params (A c).1).schedule (family.params (A c).1).semanticRowWords)[slot]).1 := by
    simpa only [treeAt, List.getElem?_eq_getElem bound, Option.getD_some] using congrArg Prod.fst shape
  apply Finset.mem_image.mpr
  refine ⟨(⟨slot, shapeBound⟩, v), ?_, rfl⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨⟨slot, shapeBound⟩, Finset.mem_univ _, Finset.mem_image.mpr ⟨v, ?_, rfl⟩⟩
  simpa only [height, Fin.getElem_fin] using member

/-- Without a selected node failure, every verified path operation equals its uniform prediction. -/
theorem opening_op_eq_prediction {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) (slot : ℕ)
    (bound : slot < (trees (family.params (A c).1) ⟨PUnit.unit, (A c).2⟩).length)
    (good : ¬ NodeBad hash family A X c)
    (o : MixedMerkleTree.Knowledge.Opening (List K) Commit.Digest)
    (ho : o ∈ (merkleAdversary hash family A slot c).2)
    (verified : o.Verifies (Commit.leafWith hash) (Commit.pairWith hash) (treeAt family A slot c).height 0
      (fun _ => false) (merkleAdversary hash family A slot c).1)
    (v : MixedMerkleTree.Knowledge.Position)
    (member : v ∈ MixedMerkleTree.Knowledge.positions (treeAt family A slot c).height 0 (fun _ => false))
    (q : Commit.Op)
    (hq : q ∈ o.ops (Commit.leafWith hash) (Commit.pairWith hash) [] (treeAt family A slot c).height 0 v) :
    q = X v (nodeAdversary hash family A X slot v) c := by
  classical
  induction v using (measure Position.rank).wf.induction generalizing q with
  | h v ih =>
    have valid := (MixedMerkleTree.Knowledge.mem_positions _ _ _ v).mp member
    have onPath : o.index >>> ((treeAt family A slot c).height - v.depth) = v.index := by
      by_contra different
      simp only [MixedMerkleTree.Knowledge.Opening.ops, different, ↓reduceIte, List.not_mem_nil] at hq
    rw [o.ops_eq_singleton (Commit.leafWith hash) (Commit.pairWith hash) [] _ 0 (fun _ => false) _ verified v valid onPath,
      List.mem_singleton] at hq
    subst q
    have target : (Commit.answerWith hash) (o.opAt (Commit.leafWith hash) (Commit.pairWith hash) [] (treeAt family A slot c).height 0 v) =
        (nodeAdversary hash family A X slot v c).1 := by
      rw [nodeAdversary]
      dsimp only
      cases hp : v.parent 0 (fun _ => false) with
      | none => exact o.cap_answer (Commit.leafWith hash) (Commit.pairWith hash) [] _ 0 (fun _ => false) _ verified v valid onPath hp
      | some pair =>
        obtain ⟨parent, right⟩ := pair
        dsimp only
        have parentMember := MixedMerkleTree.Knowledge.parent_mem_positions _ 0 (fun _ => false) v parent right member hp
        have parentValid := (MixedMerkleTree.Knowledge.mem_positions _ _ _ parent).mp parentMember
        have parentPath := o.parent_path _ 0 (fun _ => false) v parent right valid onPath hp
        have parentOp : o.opAt (Commit.leafWith hash) (Commit.pairWith hash) [] (treeAt family A slot c).height 0 parent ∈
            o.ops (Commit.leafWith hash) (Commit.pairWith hash) [] (treeAt family A slot c).height 0 parent := by
          rw [o.ops_eq_singleton (Commit.leafWith hash) (Commit.pairWith hash) [] _ 0 (fun _ => false) _ verified parent parentValid parentPath]
          exact List.mem_singleton_self _
        have predicted := ih parent (Position.parent_rank_lt _ _ _ _ _ hp) parentMember _ parentOp
        rw [← predicted]
        exact o.parent_edge (Commit.leafWith hash) (Commit.pairWith hash) [] _ 0 (fun _ => false) _ verified v parent right valid onPath hp
    by_contra different
    apply good
    refine ⟨(slot, v), position_mem family A c slot bound v member, _, ?_, target, different⟩
    rw [nodeAdversary]
    simp only [MixedMerkleTree.Knowledge.revealedOps, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
    refine ⟨o, ⟨ho, verified⟩, ?_⟩
    rw [o.ops_eq_singleton (Commit.leafWith hash) (Commit.pairWith hash) [] _ 0 (fun _ => false) _ verified v valid onPath]
    exact List.mem_singleton_self _

/-- Accepted queried leaves equal the uniform extractor's image at their selected tree height. -/
theorem openedLeaves_eq {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) (slot : ℕ)
    (bound : slot < (trees (family.params (A c).1) ⟨PUnit.unit, (A c).2⟩).length)
    (good : ¬ NodeBad hash family A X c) (accepted : (treeAt family A slot c).accepts hash)
    (index : ℕ) (queried : index ∈ (treeAt family A slot c).opening.queries) :
    (treeAt family A slot c).openedLeaves hash index = leaves hash family A X c slot index := by
  let tree := treeAt family A slot c
  change Commit.accepts hash tree.height tree.rowWords tree.leafWords tree.opening.queries tree.opening.batch tree.root = true at accepted
  cases expanded : Commit.expand hash tree.height tree.rowWords tree.leafWords tree.opening.queries tree.opening.batch with
  | none => simp only [Commit.accepts, expanded, Bool.false_eq_true] at accepted
  | some pair =>
    obtain ⟨digest, paths⟩ := pair
    have same : digest = tree.root := by simpa only [Commit.accepts, expanded, beq_iff_eq] using accepted
    subst digest
    have checks := Commit.accepted_openings_verify hash _ _ _ _ _ _ paths expanded
    obtain ⟨path, member, position⟩ := List.mem_map.mp (checks.1.symm ▸ queried)
    have found : (paths.find? (fun p => p.index == index)).isSome :=
      List.find?_isSome.mpr ⟨path, member, beq_iff_eq.mpr position⟩
    obtain ⟨selected, selectedEq⟩ := Option.isSome_iff_exists.mp found
    have selectedMem := List.mem_of_find?_eq_some selectedEq
    have selectedIndex : selected.index = index := beq_iff_eq.mp (List.find?_some (p := fun p : Commit.Path => p.index == index) (a := selected) selectedEq)
    have verified := checks.2 selected selectedMem
    have inMixed : selected.toMixed ∈ (merkleAdversary hash family A slot c).2 := by
      simpa only [merkleAdversary, Commit.mixedAdversary, tree, expanded] using
        List.mem_map.mpr ⟨selected, selectedMem, rfl⟩
    have valid : (Position.mk tree.height selected.index .leaf).Valid tree.height 0 (fun _ => false) :=
      ⟨verified.1, Nat.le_refl _, verified.2.2.1, rfl⟩
    have predicted := opening_op_eq_prediction hash family A X c slot bound good selected.toMixed inMixed
      (by simpa only [merkleAdversary, Commit.mixedAdversary, tree] using verified)
      ⟨tree.height, selected.index, .leaf⟩ ((MixedMerkleTree.Knowledge.mem_positions _ _ _ _).mpr valid)
      (.inl selected.leaf) (by simp only [MixedMerkleTree.Knowledge.Opening.ops, Commit.Path.toMixed, tree,
        Nat.sub_self, Nat.shiftRight_zero, ↓reduceIte, List.mem_singleton])
    have checked : MixedMerkleTree.Knowledge.checkPositionPath (Commit.leafWith hash) (Commit.pairWith hash) []
        tree.height 0 (fun _ => false) (merkleAdversary hash family A slot c).1
        (fun v => X v (nodeAdversary hash family A X slot v) c)
        ⟨tree.height, selected.index, .leaf⟩ = true := by
      open MixedMerkleTree.Knowledge in
      simp only [checkPositionPath, Bool.and_eq_true_iff, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨Nat.zero_le _, ?_⟩, ?_⟩
      · simp only [merkleAdversary, Commit.mixedAdversary, List.length_singleton, Nat.pow_zero]
      · intro u hu
        have verifies : selected.toMixed.Verifies (Commit.leafWith hash) (Commit.pairWith hash) tree.height 0
            (fun _ => false) (merkleAdversary hash family A slot c).1 := by
          simpa only [merkleAdversary, Commit.mixedAdversary, tree] using verified
        obtain ⟨uv, ui⟩ := selected.toMixed.extractionPath_valid tree.height 0 (fun _ => false)
          ⟨tree.height, selected.index, .leaf⟩ valid
          (by simp only [Commit.Path.toMixed, Nat.sub_self, Nat.shiftRight_zero]) u hu
        have opMember : selected.toMixed.opAt (Commit.leafWith hash) (Commit.pairWith hash) [] tree.height 0 u ∈
            selected.toMixed.ops (Commit.leafWith hash) (Commit.pairWith hash) [] tree.height 0 u := by
          rw [selected.toMixed.ops_eq_singleton (Commit.leafWith hash) (Commit.pairWith hash) [] tree.height 0
            (fun _ => false) _ verifies u uv ui]
          exact List.mem_singleton_self _
        have equal := opening_op_eq_prediction hash family A X c slot bound good selected.toMixed inMixed
          verifies u ((mem_positions _ _ _ _).mpr uv) _ opMember
        refine ⟨?_, ?_⟩
        · rw [← equal]
          cases u with | mk depth index stage => cases stage <;> rfl
        · have target : answer (Commit.leafWith hash) (Commit.pairWith hash)
              (X u (nodeAdversary hash family A X slot u) c) = (nodeAdversary hash family A X slot u c).1 := by
            rw [← equal]
            rw [nodeAdversary]
            dsimp only
            cases hp : u.parent 0 (fun _ => false) with
            | none =>
                exact selected.toMixed.cap_answer (Commit.leafWith hash) (Commit.pairWith hash) []
                  tree.height 0 (fun _ => false) _ verifies u uv ui hp
            | some pair =>
              obtain ⟨parent, right⟩ := pair
              have pv := parent_mem_positions tree.height 0 (fun _ => false) u parent right
                ((mem_positions _ _ _ _).mpr uv) hp
              have pi := selected.toMixed.parent_path tree.height 0 (fun _ => false)
                u parent right uv ui hp
              have pm : selected.toMixed.opAt (Commit.leafWith hash) (Commit.pairWith hash) [] tree.height 0 parent ∈
                  selected.toMixed.ops (Commit.leafWith hash) (Commit.pairWith hash) [] tree.height 0 parent := by
                rw [selected.toMixed.ops_eq_singleton (Commit.leafWith hash) (Commit.pairWith hash) [] tree.height 0
                  (fun _ => false) _ verifies parent ((mem_positions _ _ _ _).mp pv) pi]
                exact List.mem_singleton_self _
              have pe := opening_op_eq_prediction hash family A X c slot bound good selected.toMixed inMixed
                verifies parent pv _ pm
              dsimp only
              rw [← pe]
              exact selected.toMixed.parent_edge (Commit.leafWith hash) (Commit.pairWith hash) [] tree.height 0
                (fun _ => false) _ verifies u parent right uv ui hp
          exact target.trans (by rw [nodeAdversary]; cases u.parent 0 (fun _ => false) <;> rfl)
    have payload := congrArg (MixedMerkleTree.Knowledge.opPayload ([] : List K)) predicted
    have indexBound : index < 2 ^ tree.height := selectedIndex ▸ verified.2.2.1
    rw [selectedIndex] at checked
    dsimp only [leaves]
    change tree.openedLeaves hash index =
      if index < 2 ^ tree.height then
        if MixedMerkleTree.Knowledge.checkPositionPath (Commit.leafWith hash) (Commit.pairWith hash) []
            tree.height 0 (fun _ => false) (merkleAdversary hash family A slot c).1
            (fun v => X v (nodeAdversary hash family A X slot v) c) ⟨tree.height, index, .leaf⟩ then
          some (MixedMerkleTree.Knowledge.opPayload []
            (X ⟨tree.height, index, .leaf⟩ (nodeAdversary hash family A X slot ⟨tree.height, index, .leaf⟩) c))
        else none
      else none
    simp only [TreeOpening.openedLeaves, expanded, selectedEq, Option.map_some,
      indexBound, ↓reduceIte, checked]
    rw [selectedIndex] at payload
    exact congrArg some payload

/-- Absence of selected node failures gives every sampled-column agreement required by WHIR. -/
theorem leafAgreement {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins)
    (accepted : openingAccept hash (family.params (A c).1) ⟨PUnit.unit, (A c).2⟩)
    (good : ¬ NodeBad hash family A X c) :
    Compiled.LeafAgreement (fun _ tree => tree.openedLeaves hash) (fun slot _ => leaves hash family A X c slot)
      0 (trees (family.params (A c).1) ⟨PUnit.unit, (A c).2⟩) := by
  apply Compiled.LeafAgreement.of_forall
  intro slot bound query queried
  have treeEq : treeAt family A slot c = (trees (family.params (A c).1) ⟨PUnit.unit, (A c).2⟩)[slot] := by
    simp only [treeAt, List.getElem?_eq_getElem bound, Option.getD_some]
  simpa only [Nat.zero_add, treeEq] using openedLeaves_eq hash family A X c slot bound good
    (by rw [treeEq]; exact accepted.2.2.2 _ (List.getElem_mem bound)) query (by simpa only [treeEq] using queried)

/-- Exact binding error for the selected layouts, without a fixed tree-shape union. -/
noncomputable def merkleError {S Coins : Type} [SampleableType Coins] (family : Family S)
    (A : Coins → Proof family) (X : ExtractorMap Coins (List K) Commit.Digest) : ℝ≥0∞ :=
  Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[NodeBad Commit.hash family A X c]

/-- Rank-local CI binds both the announcement and the public input through its statement key. -/
noncomputable def ciRel {S Coins : Type} [SampleableType Coins] (family : Family S)
    (bytecode : ByteArray) (A : Coins → Proof family)
    (X : ExtractorMap Coins (List K) Commit.Digest) (rank : ℕ) : ℝ≥0∞ :=
  StandardBcs.ciRel (coin family) (fun s => Compose.inputState (family.params s))
    (fun s => certificate (family.params s)) (fun c => toProof family (A c))
    (messages Commit.hash family A X) (challengeTable family bytecode) rank

/-- The actual escape event uses the chosen statement's own authored rank bound. -/
def CIBad {S Coins : Type} (family : Family S) (challenges : Challenges family)
    (A : Coins → Proof family) (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) : Prop :=
  ∃ rank < count (family.params (A c).1),
    StandardBcs.escapeAt (coin family (A c).1) (certificate (family.params (A c).1)).extractor
      (A c).2.1 (messages hash family A X c)
      (StateRestoration.Table.fibre challenges (A c).1) rank

/-- Exact CI error over the selected statement's finite challenge schedule. -/
noncomputable def ciError {S Coins : Type} [SampleableType Coins] (family : Family S)
    (bytecode : ByteArray) (A : Coins → Proof family)
    (X : ExtractorMap Coins (List K) Commit.Digest) : ℝ≥0∞ :=
  Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[CIBad Commit.hash family (challengeTable family bytecode) A X c]

/-- The shared-message extractor equals the certificate's backward maps on its singleton terminal. -/
theorem compositeExtractor_eq {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) :
    compositeExtractor hash family A X c =
      (certificate (family.params (A c).1)).extractor.extractWitness
        (StandardBcs.extractedPath (coin family (A c).1) (A c).2.1 (messages hash family A X c))
        (terminalForPath (family.params (A c).1) _) :=
  extractWitness_cast _ _ (certificate_extractor (family.params (A c).1)) _ _

/-- The parts of verification that extraction reads: consistency of the transcript with the challenge
table and authenticated acceptance of the opening. -/
def openingVerify {S : Type} (family : Family S) (challenges : Challenges family) (proof : Proof family) :
    Prop :=
  CorrelationIntractable.Consistent (StandardBcs.compiledCoin Commit.Digest (coin family proof.1))
      (StateRestoration.Table.fibre challenges proof.1) proof.2.1 ∧
    openingAccept hash (family.params proof.1) ⟨PUnit.unit, proof.2⟩

/-- Verification includes the parts that extraction reads. -/
theorem verify_openingVerify {S : Type} (family : Family S) (challenges : Challenges family)
    (bytecode : ByteArray) (proof : Proof family) (verified : verify hash family challenges bytecode proof) :
    openingVerify hash family challenges proof :=
  ⟨verified.1, verified.2.1⟩

/-- Acceptance with invalid extracted knowledge exposes a node or CI escape on the same coins. -/
theorem failure_events {S Coins : Type} (family : Family S) (challenges : Challenges family)
    (A : Coins → Proof family) (X : ExtractorMap Coins (List K) Commit.Digest)
    (c : Coins) (bad : openingVerify hash family challenges (A c) ∧
      ¬ (Compose.inputState (family.params (A c).1)).holds (compositeExtractor hash family A X c)) :
    NodeBad hash family A X c ∨ CIBad hash family challenges A X c := by
  classical
  by_cases failed : NodeBad hash family A X c
  · exact Or.inl failed
  have accepted := bad.1
  have terminal := (terminal_holds_iff (family.params (A c).1) _
    (terminalForPath (family.params (A c).1) _)).mpr
    (authenticated_acceptance_of_leafAgreement hash (family.params (A c).1) ⟨PUnit.unit, (A c).2⟩
      (leaves hash family A X c) accepted.2 (leafAgreement hash family A X c accepted.2 failed))
  have failure := bad.2
  rw [compositeExtractor_eq] at failure
  obtain ⟨rank, bounded, escape⟩ := StandardBcs.extraction_failure_implies_escapeAt
    (coin family (A c).1) (certificate (family.params (A c).1)) (A c).2.1 (messages hash family A X c)
    (StateRestoration.Table.fibre challenges (A c).1)
    accepted.1 (terminalForPath (family.params (A c).1) _) terminal failure
  exact Or.inr ⟨rank, bounded.trans_le (challenge_bound (family.params (A c).1) PUnit.unit _), escape⟩

end Generic

/-- Keccak verification with the production challenge table is the concrete verifier at the
selected statement's parameters. -/
theorem verify_iff {S : Type} (family : Family S) (bytecode : ByteArray) (proof : Proof family) :
    verify Commit.hash family (challengeTable family bytecode) bytecode proof ↔
      Compiled.verify (family.params proof.1) bytecode ⟨PUnit.unit, proof.2⟩ := Iff.rfl

/-- Statement-uniform knowledge soundness permits adversarial layout and input selection. -/
theorem knowledgeSoundness {S Coins : Type} [SampleableType Coins] (family : Family S)
    (bytecode : ByteArray) (A : Coins → Proof family)
    (X : ExtractorMap Coins (List K) Commit.Digest) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      verify Commit.hash family (challengeTable family bytecode) bytecode (A c) ∧
        ¬ (Compose.inputState (family.params (A c).1)).holds (compositeExtractor Commit.hash family A X c)] ≤
      merkleError family A X + ciError family bytecode A X := by
  exact (prEvent_mono ($ᵗ Coins : ProbComp Coins) _ _
    (fun c bad => failure_events Commit.hash family (challengeTable family bytecode) A X c
      ⟨verify_openingVerify Commit.hash family _ bytecode _ bad.1, bad.2⟩)).trans
    (prEvent_or_le _ _ _)

/-- Indexed CI budgets apply to the complete dependent adversary at every challenge rank. -/
def LeanVmCIRel {S Coins : Type} [SampleableType Coins] (family : Family S) (bytecode : ByteArray)
    (X : ExtractorMap Coins (List K) Commit.Digest) (εr : (Coins → Proof family) → ℕ → ℝ≥0∞) : Prop :=
  ∀ A rank, ciRel family bytecode A X rank ≤ εr A rank

/-- Commitment positions that occur for some coins of this dependent adversary. -/
abbrev PositionIndex {S Coins : Type} (family : Family S) (A : Coins → Proof family) :=
  {position : ℕ × MixedMerkleTree.Knowledge.Position // ∃ c, position ∈ positions family A c}

/-- Challenge ranks that occur for some selected statement of this dependent adversary. -/
abbrev RankIndex {S Coins : Type} (family : Family S) (A : Coins → Proof family) :=
  {rank : ℕ // ∃ c, rank < count (family.params (A c).1)}

/-- The union of finite selected index sets over a finite coin carrier is a finite type. -/
noncomputable abbrev attainableFintype {ι Coins : Type} [Finite Coins]
    (indices : Coins → Finset ι) : Fintype {i : ι // ∃ c, i ∈ indices c} := by
  classical
  let : Fintype Coins := Fintype.ofFinite Coins
  let all := Finset.univ.biUnion indices
  exact Fintype.ofInjective (fun i => (⟨i.val, by
    obtain ⟨c, member⟩ := i.property
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, member⟩⟩ : {i // i ∈ all}))
    (fun a b equal => Subtype.ext (show a.val = b.val from
      congrArg (fun i : {i // i ∈ all} => i.val) equal))

/-- The attainable-position union bound charges the uniform node adversaries. -/
theorem merkleError_le {S Coins : Type} [SampleableType Coins] (family : Family S)
    (A : Coins → Proof family) (X : ExtractorMap Coins (List K) Commit.Digest)
    (ε : NodeAdversary Coins (List K) Commit.Digest → ℝ≥0∞)
    (nodes : KeccakNodeExtractable X ε) :
    merkleError family A X ≤ ∑' position : PositionIndex family A,
      ε (nodeAdversary Commit.hash family A X position.val.1 position.val.2) := by
  classical
  let : Fintype (PositionIndex family A) := attainableFintype (positions family A)
  rw [tsum_fintype]
  refine (prEvent_mono ($ᵗ Coins : ProbComp Coins) _
    (fun c => ∃ position : PositionIndex family A,
      MixedMerkleTree.Knowledge.NodeBad Commit.answer
        (nodeAdversary Commit.hash family A X position.val.1 position.val.2)
        (X position.val.2 (nodeAdversary Commit.hash family A X position.val.1 position.val.2)) c) ?_).trans
    ((prEvent_exists_le _ _).trans (Finset.sum_le_sum fun position _ => nodes _ _))
  intro c ⟨position, member, bad⟩
  exact ⟨⟨position, c, member⟩, bad⟩

/-- The attainable-rank union bound charges the exact selected statement's CI games. -/
theorem ciError_le {S Coins : Type} [SampleableType Coins] (family : Family S)
    (bytecode : ByteArray) (A : Coins → Proof family) (X : ExtractorMap Coins (List K) Commit.Digest)
    (εr : ℕ → ℝ≥0∞)
    (ci : ∀ rank, ciRel family bytecode A X rank ≤ εr rank) :
    ciError family bytecode A X ≤ ∑' rank : RankIndex family A, εr rank.val := by
  classical
  let : Fintype (RankIndex family A) := by
    simpa only [RankIndex, Finset.mem_range] using
      attainableFintype (fun c => Finset.range (count (family.params (A c).1)))
  rw [tsum_fintype]
  refine (prEvent_mono ($ᵗ Coins : ProbComp Coins) _
    (fun c => ∃ rank : RankIndex family A,
      StandardBcs.escapeAt (coin family (A c).1) (certificate (family.params (A c).1)).extractor
        (A c).2.1 (messages Commit.hash family A X c)
        (StateRestoration.Table.fibre (challengeTable family bytecode) (A c).1) rank.val) ?_).trans
    ((prEvent_exists_le _ _).trans (Finset.sum_le_sum fun rank _ => ci rank.val))
  intro c ⟨rank, bounded, escape⟩
  exact ⟨⟨rank, c, bounded⟩, escape⟩

/-- Per-node and per-rank assumptions bound the varying selected finite schedules. -/
theorem knowledgeSoundness_of_assumptions {S Coins : Type} [SampleableType Coins] (family : Family S)
    (bytecode : ByteArray) (A : Coins → Proof family) (X : ExtractorMap Coins (List K) Commit.Digest)
    (ε : NodeAdversary Coins (List K) Commit.Digest → ℝ≥0∞)
    (εr : (Coins → Proof family) → ℕ → ℝ≥0∞)
    (nodes : KeccakNodeExtractable X ε) (ci : LeanVmCIRel family bytecode X εr) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      verify Commit.hash family (challengeTable family bytecode) bytecode (A c) ∧
        ¬ (Compose.inputState (family.params (A c).1)).holds (compositeExtractor Commit.hash family A X c)] ≤
      (∑' position : PositionIndex family A,
        ε (nodeAdversary Commit.hash family A X position.val.1 position.val.2)) + ∑' rank : RankIndex family A, εr A rank.val := by
  exact (knowledgeSoundness family bytecode A X).trans
    (add_le_add (merkleError_le family A X ε nodes) (ciError_le family bytecode A X (εr A) (ci A)))

/-- Valid stack knowledge represents an execution at the selected layout and public input. -/
theorem extracted_execution {S Coins : Type} (family : Family S)
    (wellFormed : Arithmetization.WellFormedBytecode family.program) (A : Coins → Proof family)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins)
    (known : (Compose.inputState (family.params (A c).1)).holds (compositeExtractor Commit.hash family A X c)) :
    let assignment := ((family.params (A c).1).stack.interpret (compositeExtractor Commit.hash family A X c)).execution
    ∃ result : Arithmetization.RecoveredExecution assignment,
      Arithmetization.recoverExecution assignment = some result ∧ result.Correct (family.publicInput (A c).1) := by
  exact Arithmetization.recoverExecution_complete wellFormed
    (Compose.stackValid_satisfiedBy (family.params (A c).1).stack _ _
      ((Compose.inputState_iff (family.params (A c).1) _).mp known))

/-- Accepted layout-varying proofs without represented executions have the same exact bound. -/
theorem executionSoundness {S Coins : Type} [SampleableType Coins] (family : Family S)
    (bytecode : ByteArray) (wellFormed : Arithmetization.WellFormedBytecode family.program)
    (A : Coins → Proof family) (X : ExtractorMap Coins (List K) Commit.Digest) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      verify Commit.hash family (challengeTable family bytecode) bytecode (A c) ∧
        ¬ (let assignment := ((family.params (A c).1).stack.interpret (compositeExtractor Commit.hash family A X c)).execution
           ∃ result : Arithmetization.RecoveredExecution assignment,
             Arithmetization.recoverExecution assignment = some result ∧ result.Correct (family.publicInput (A c).1))] ≤
      merkleError family A X + ciError family bytecode A X := by
  refine (prEvent_mono ($ᵗ Coins : ProbComp Coins) _ _ ?_).trans (knowledgeSoundness family bytecode A X)
  intro c bad
  exact ⟨bad.1, fun known => bad.2 (extracted_execution family wellFormed A X c known)⟩

/-- The extractor returns a dependent stack at the chosen statement, for every coin carrier. -/
abbrev ExtractorFamily {S : Type} (family : Family S) :=
  {Coins : Type} → (A : Coins → Proof family) → (c : Coins) → Whir.Table K (family.vars (A c).1)

/-- An indexed knowledge bound quantifies over adversarial statement and protocol selection. -/
structure KnowledgeBound {S : Type} (family : Family S) (bytecode : ByteArray)
    (extract : ExtractorFamily family) where
  /-- Error assigned to the complete dependent adversary. -/
  err : {Coins : Type} → [SampleableType Coins] → (Coins → Proof family) → ℝ≥0∞
  /-- The extracted stack is tested against the chosen statement's own input relation. -/
  sound : ∀ {Coins : Type} [SampleableType Coins] (A : Coins → Proof family),
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      verify Commit.hash family (challengeTable family bytecode) bytecode (A c) ∧
        ¬ (Compose.inputState (family.params (A c).1)).holds (extract A c)] ≤ err A

/-- The compiled indexed theorem supplies the uniform bound used by recursion. -/
noncomputable def knowledgeBound {S : Type} (family : Family S) (bytecode : ByteArray)
    (X : {Coins : Type} → ExtractorMap Coins (List K) Commit.Digest) :
    KnowledgeBound family bytecode (fun A c => compositeExtractor Commit.hash family A X c) where
  err A := merkleError family A X + ciError family bytecode A X
  sound A := knowledgeSoundness family bytecode A X

/-- Framing recovers a prefix while retaining the whole selected statement in the CI key. -/
theorem observer_encode_injective {S : Type} (family : Family S)
    (queries : ∀ s, positiveQueries (family.params s).schedule) :
    Function.Injective (WireObserver.encode (fun s => (presentation (family.params s)).observer)) :=
  WireObserver.encode_injective _ (fun s => observer_framed (family.params s) (queries s))

end LeanVmSecurity.Compiled.Indexed
