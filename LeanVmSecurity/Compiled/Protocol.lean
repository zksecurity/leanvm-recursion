/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.Whir

/-! Concrete commitment paths, Merkle extraction and the verifier's opened-word view. The
announced query lists are checked against the WHIR path, and authentication hints are not
absorbed into the challenge table. Public setup and the statement are fixed before a proof. -/

set_option Elab.async false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

@[expose] public section
namespace LeanVmSecurity.Compiled

open LeanVmSecurity.Field LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp
open StandardBcs StateRestoration
open MixedMerkleTree.Knowledge (ExtractorMap extractedLeaves nodeFail derivedAdversary)
open scoped ENNReal


/-- One pruned opening batch with the column list the verifier must reproduce. -/
structure OpeningBatch where
  /-- Query positions, including duplicates, in the verifier's sampling order. -/
  queries : List ℕ
  /-- Wire rows and shared sibling hashes. -/
  batch : Commit.Pruned

/-- Authentication data ordered by the corresponding commitment occurrences. -/
abbrev Openings := List OpeningBatch

/-- Missing authentication data decode to an empty, rejecting Merkle batch. -/
def openingAt (openings : Openings) (index : ℕ) : OpeningBatch :=
  openings[index]?.getD ⟨[], ⟨[], []⟩⟩

/-- A single concrete root, tree shape and opening batch on a compiled path. -/
structure TreeOpening where
  /-- Root transmitted at this commitment occurrence. -/
  root : Commit.Digest
  /-- Binary tree height. -/
  height : ℕ
  /-- Transmitted row width. -/
  rowWords : ℕ
  /-- Reconstructed leaf width. -/
  leafWords : ℕ
  /-- Authentication data for this commitment. -/
  opening : OpeningBatch

/-- Acceptance of a single root's checked pruned batch under a raw-byte hash. -/
def TreeOpening.accepts (hash : ByteArray → Commit.Digest) (tree : TreeOpening) : Prop :=
  Commit.accepts hash tree.height tree.rowWords tree.leafWords tree.opening.queries
    tree.opening.batch tree.root = true

/-- Reconstructed leaves preserve the absence of missing or malformed paths. -/
@[macro_inline] def TreeOpening.openedLeaves (hash : ByteArray → Commit.Digest) (tree : TreeOpening) :
    ℕ → Option (List K) :=
  match Commit.expand hash tree.height tree.rowWords tree.leafWords tree.opening.queries tree.opening.batch with
  | none => fun _ => none
  | some (_, paths) => fun index =>
      (paths.find? fun path => path.index == index).map Commit.Path.leaf

/-- Read the root and shape at every PCS commitment occurrence. -/
def Presentation.trees : {original : Protocol} → (presentation : Presentation original) →
    (compile Commit.Digest presentation.coin).tree.ExecutionPath → Openings → ℕ → List TreeOpening
  | _, .refine wire _, path, openings, index => wire.trees path openings index
  | _, .done, _, _, _ => []
  | _, @Presentation.sender _ _ _ _ next, path, openings, index =>
      (next path.1).trees path.2 openings index
  | _, @Presentation.reveal _ _ _ _ _ next, path, openings, index => next.trees path.2 openings index
  | _, @Presentation.merkle _ _ _ _ layout next, path, openings, index =>
      ⟨path.1, layout.height, layout.rowWords, layout.leafWords, openingAt openings index⟩ ::
        next.trees path.2 openings (index + 1)
  | _, @Presentation.announce _ _ _ _ _ next, path, openings, index => (next path.1).trees path.2 openings index
  | _, .grind _ next, path, openings, index => next.trees path.2 openings index
  | _, @Presentation.challenge _ _ _ _ _ _ _ _ next, path, openings, index => next.trees path.2 openings index

/-- Reconstruct the original oracle words solely from the supplied authentication rows. -/
def Presentation.openedMessages (hash : ByteArray → Commit.Digest) : {original : Protocol} → (presentation : Presentation original) →
    (path : (compile Commit.Digest presentation.coin).tree.ExecutionPath) →
    Openings → ℕ → ExtractedMessages presentation.coin path
  | _, .refine wire _, path, openings, index => wire.openedMessages hash path openings index
  | _, .done, _, _, _ => fun index => nomatch index
  | _, @Presentation.sender _ _ _ _ next, path, openings, index =>
      (next path.1).openedMessages hash path.2 openings index
  | _, @Presentation.reveal _ _ _ _ _ next, path, openings, index => next.openedMessages hash path.2 openings index
  | _, @Presentation.merkle _ _ _ _ layout next, path, openings, index => fun occurrence =>
      match occurrence with
      | .inl _ => layout.decode
          (TreeOpening.openedLeaves hash
            ⟨path.1, layout.height, layout.rowWords, layout.leafWords, openingAt openings index⟩)
      | .inr occurrence => next.openedMessages hash path.2 openings (index + 1) occurrence
  | _, @Presentation.announce _ _ _ _ _ next, path, openings, index => (next path.1).openedMessages hash path.2 openings index
  | _, .grind _ next, path, openings, index => next.openedMessages hash path.2 openings index
  | _, @Presentation.challenge _ _ _ _ _ _ _ _ next, path, openings, index => next.openedMessages hash path.2 openings index

/-- The verifier's ideal path, using its own decoded opening rows for oracle answers. -/
def Presentation.openedPath (hash : ByteArray → Commit.Digest) {original : Protocol}
    (presentation : Presentation original)
    (path : (compile Commit.Digest presentation.coin).tree.ExecutionPath) (openings : Openings) :
    original.tree.ExecutionPath :=
  presentation.originalPath
    (extractedPath presentation.coin path (presentation.openedMessages hash path openings 0))

/-- The authored WHIR query list for each encoded word, in commitment order. -/
def whirQueries : {n : ℕ} → (schedule : Whir.Schedule K n) →
    (Whir.opening E schedule).tree.ExecutionPath → List (List ℕ)
  | _, .last lanes tail encoding queries, path =>
      let round := Whir.readRounds (Whir.transition E (.last lanes tail encoding queries))
        lanes 0 path.2
      [List.ofFn fun i : Fin queries => (round.2.2.2.2.1 i).val]
  | _, .more lanes encoding queries rest, path =>
      let round := Whir.readRounds (Whir.transition E (.more lanes encoding queries rest))
        lanes 0 path.2
      let after := round.2.2.2
      (List.ofFn fun i : Fin queries => (after.2.2.2.1 i).val) ::
        whirQueries rest after.2.2.2.2

/-- Public-coin IOP compiled with one Keccak root per initial or folded RS word. -/
def coin {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) := (presentation params).coin

/-- A proof carries its full compiled path and only the pruned opening batches beside it. -/
abbrev Proof {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) :=
  FSProof PUnit Commit.Digest Openings (fun _ => coin params)

/-- The ordered Merkle objects produced by one proof. -/
def trees {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (proof : Proof params) : List TreeOpening :=
  (presentation params).trees proof.2.1 proof.2.2 0

/-- Run the composed verifier using only the authenticated rows, and check the exact query
positions and number of batches, so no prover-selected oracle queries are trusted. -/
def openingAccept (hash : ByteArray → Commit.Digest) {prog : Semantics.Program}
    {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (proof : Proof params) : Prop :=
  let path := (presentation params).openedPath hash proof.2.1 proof.2.2
  let parts := Compose.executionParts params path
  Compose.Accepts params path ∧
    proof.2.2.map OpeningBatch.queries = whirQueries params.schedule parts.2 ∧
    proof.2.2.length = (trees params proof).length ∧
    ∀ tree ∈ trees params proof, tree.accepts hash

/-- Fixed public height and widths at each commitment occurrence. -/
def treeShapes {n : ℕ} (schedule : Whir.Schedule K n) (liveRows : ℕ) : List (ℕ × ℕ × ℕ) :=
  ((baseLayout schedule liveRows).height, (baseLayout schedule liveRows).rowWords, (baseLayout schedule liveRows).leafWords) ::
    later schedule
where
  /-- Later encoded levels have three limbs per extension-field row. -/
  later : {n : ℕ} → Whir.Schedule K n → List (ℕ × ℕ × ℕ)
    | _, .last .. => []
    | _, .more _ _ _ rest =>
      ((extensionLayout rest).height, (extensionLayout rest).rowWords,
        (extensionLayout rest).leafWords) :: later rest

/-- A presentation has a fixed list of Merkle shapes along every public branch. -/
def Presentation.HasShapes : {original : Protocol} → Presentation original →
    List (ℕ × ℕ × ℕ) → Prop
  | _, .refine wire _, shapes => wire.HasShapes shapes
  | _, .done, shapes => shapes = []
  | _, @Presentation.sender _ _ _ _ next, shapes => ∀ move, (next move).HasShapes shapes
  | _, @Presentation.reveal _ _ _ _ _ next, shapes => next.HasShapes shapes
  | _, @Presentation.merkle _ _ _ _ layout next, shapes =>
      ∃ tail, shapes = (layout.height, layout.rowWords, layout.leafWords) :: tail ∧ next.HasShapes tail
  | _, @Presentation.announce _ _ _ _ _ next, shapes => ∀ move, (next move).HasShapes shapes
  | _, .grind _ next, shapes => next.HasShapes shapes
  | _, @Presentation.challenge _ _ _ _ _ _ _ _ next, shapes => next.HasShapes shapes

/-- A fixed shape profile is preserved when presentations are appended. -/
theorem Presentation.HasShapes.append {first second : Protocol}
    (presentation : Presentation first) (suffix : Presentation second)
    {before after : List (ℕ × ℕ × ℕ)} (head : presentation.HasShapes before)
    (tail : suffix.HasShapes after) : (presentation.append suffix).HasShapes (before ++ after) := by
  induction presentation generalizing before with
  | refine wire projection ih => exact ih head
  | done => exact head ▸ tail
  | sender encode next ih => exact fun move => ih move (head move)
  | reveal encode next ih => exact ih head
  | merkle layout next ih =>
      obtain ⟨rest, rfl, shapes⟩ := head
      exact ⟨rest ++ after, rfl, ih shapes⟩
  | announce encode valid next ih => exact fun move => ih move (head move)
  | grind bits next ih => exact ih head
  | challenge move shape draw next ih => exact ih head

/-- Reading commitments realizes a presentation's fixed shape profile. -/
theorem Presentation.HasShapes.trees {original : Protocol} (presentation : Presentation original)
    {shapes : List (ℕ × ℕ × ℕ)} (fixed : presentation.HasShapes shapes)
    (path : (compile Commit.Digest presentation.coin).tree.ExecutionPath)
    (openings : Openings) (offset : ℕ) :
    ((presentation.trees path openings offset).map
      (fun tree => (tree.height, tree.rowWords, tree.leafWords))) = shapes := by
  induction presentation generalizing shapes offset with
  | refine wire projection ih => exact ih fixed path offset
  | done => exact fixed.symm
  | sender encode next ih => exact ih path.1 (fixed path.1) path.2 offset
  | reveal encode next ih => exact ih fixed path.2 offset
  | merkle layout next ih =>
      obtain ⟨rest, rfl, shapes⟩ := fixed
      exact congrArg (List.cons (layout.height, layout.rowWords, layout.leafWords))
        (ih shapes path.2 (offset + 1))
  | announce encode valid next ih => exact ih path.1 (fixed path.1) path.2 offset
  | grind bits next ih => exact ih fixed path.2 offset
  | challenge move shape draw next ih => exact ih fixed path.2 offset

/-- Public scalar-round blocks introduce no additional commitments. -/
theorem whirRounds_shapes {tail : Protocol} (suffix : Presentation tail)
    {shapes : List (ℕ × ℕ × ℕ)} (fixed : suffix.HasShapes shapes) (rounds : ℕ) :
    (whirRounds suffix rounds).HasShapes shapes := by
  induction rounds with
  | zero => exact fixed
  | succ rounds ih => exact fun _ => ih

/-- The outer proof reveals coefficients and introduces no Merkle word. -/
theorem outerPresentation_shapes (prog : Semantics.Program) (layout : LeanVmSecurity.Protocol.Layout)
    (packs : ℕ) : (outerPresentation prog layout packs).HasShapes [] := by
  have rounds {tail : Protocol} (suffix : Presentation tail) (h : suffix.HasShapes [])
      (degree count : ℕ) : (grandRounds degree suffix count).HasShapes [] := by
    induction count with
    | zero => exact h
    | succ count ih => exact ih
  have interpolate {tail : Protocol} (suffix : Presentation tail) (h : suffix.HasShapes [])
      (count : ℕ) : (interpolation suffix count).HasShapes [] := by
    induction count with
    | zero => exact h
    | succ count ih => exact ih
  have product {tail : Protocol} (suffix : Presentation tail) (h : suffix.HasShapes [])
      (layers : List ℕ) (used : ℕ) : (grandProduct suffix layers used).HasShapes [] := by
    induction layers generalizing used with
    | nil => exact h
    | cons lanes rest ih => exact rounds _ (fun _ => interpolate _ (ih _) lanes) _ _
  have bus : (busPresentation prog layout).HasShapes [] :=
    fun _ => product _ (fun _ => rfl) _ _
  have tableRounds (count : ℕ) : (tableRounds count).HasShapes [] := by
    induction count with
    | zero => exact fun _ => rfl
    | succ count ih => exact ih
  have gkr (steps : List Keccak.Gkr.WireStep) : (gkrPresentation steps).HasShapes [] := by
    induction steps with
    | nil => rfl
    | cons step rest ih => cases step with
      | message _ => exact fun _ => ih
      | challenge _ => exact ih
  have ring (count : ℕ) : (ringPresentation count).HasShapes [] := by
    induction count with
    | zero => rfl
    | succ count ih => exact ih
  have first := Presentation.HasShapes.append (busPresentation prog layout)
    (tablePresentation layout) bus (tableRounds layout.maxHeight)
  have second := Presentation.HasShapes.append
    ((busPresentation prog layout).append (tablePresentation layout))
    (.challenge (rest := fun _ : E => Protocol.done) id (fun _ => rfl) scalarDraw .done) first rfl
  have third := Presentation.HasShapes.append
    (((busPresentation prog layout).append (tablePresentation layout)).append
      (.challenge (rest := fun _ : E => Protocol.done) id (fun _ => rfl) scalarDraw .done))
    (gkrPresentation (Compose.gkrSteps packs)) second (gkr _)
  exact Presentation.HasShapes.append _ (ringPresentation 6) third (ring 6)

/-- WHIR commits precisely its successor encoded words, in schedule order. -/
theorem whirPresentation_shapes {n : ℕ} (schedule : Whir.Schedule K n) :
    (whirPresentation schedule).HasShapes (treeShapes.later schedule) := by
  change (whirWirePresentation schedule).HasShapes _
  induction schedule with
  | last lanes tail encoding queries =>
      apply whirRounds_shapes
      exact fun _ _ => whirRounds_shapes .done rfl tail
  | more lanes encoding queries rest ih =>
      apply whirRounds_shapes
      exact fun _ => ⟨_, rfl, fun _ _ => ih⟩

/-- Commitment occurrences on every path have exactly the fixed schedule's tree shapes. -/
theorem trees_shapes {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (proof : Proof params) :
    (trees params proof).map (fun tree => (tree.height, tree.rowWords, tree.leafWords)) =
      treeShapes params.schedule params.semanticRowWords := by
  apply Presentation.HasShapes.trees
  exact fun _ => ⟨_, rfl, (outerPresentation_shapes prog params.layout p).append _ _
    (whirPresentation_shapes params.schedule)⟩

/-- One same-coins wire adversary for an explicitly indexed commitment occurrence. -/
def merkleAdversary {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (slot : Fin (treeShapes params.schedule params.semanticRowWords).length) : Commit.Adversary Coins := fun c =>
  let tree := (trees params (A c))[slot.val]?.getD
    ⟨Vector.replicate 32 0, 0, 0, 0, ⟨[], ⟨[], []⟩⟩⟩
  (tree.root, tree.opening.queries, tree.opening.batch)

/-- Merkle positions include both the commitment occurrence and its mixed-tree position. -/
noncomputable def merklePositions {n : ℕ} (schedule : Whir.Schedule K n) (liveRows : ℕ) :
    Finset (Fin (treeShapes schedule liveRows).length × MixedMerkleTree.Knowledge.Position) :=
  (Finset.univ : Finset (Fin (treeShapes schedule liveRows).length)).biUnion fun slot =>
    (MixedMerkleTree.Knowledge.positions ((treeShapes schedule liveRows)[slot]).1 0 (fun _ => false)).image
      (fun position => (slot, position))

/-- The derived Keccak node adversary at a concrete commitment and tree position. -/
def nodeAdversary {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (X : ExtractorMap Coins (List K) Commit.Digest)
    (position : Fin (treeShapes params.schedule params.semanticRowWords).length × MixedMerkleTree.Knowledge.Position) :=
  let shape := (treeShapes params.schedule params.semanticRowWords)[position.1]
  derivedAdversary Commit.hashLeaf Commit.compress [] shape.1 0 (fun _ => false)
    (Commit.mixedAdversary Commit.hash shape.1 shape.2.1 shape.2.2
      (merkleAdversary params A position.1)) X position.2

/-- Extract and materialize VCVio's hash-consistent leaf mask for one commitment occurrence. -/
@[macro_inline] def merkleLeaves {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (X : ExtractorMap Coins (List K) Commit.Digest)
    (slot : Fin (treeShapes params.schedule params.semanticRowWords).length) (c : Coins) :
    ℕ → Option (List K) :=
  let shape := (treeShapes params.schedule params.semanticRowWords)[slot]
  let extracted := MixedMerkleTree.Knowledge.extractedMask Commit.hashLeaf Commit.compress []
    shape.1 0 (fun _ => false)
    (Commit.mixedAdversary Commit.hash shape.1 shape.2.1 shape.2.2 (merkleAdversary params A slot)) X c
  let leaves := Array.ofFn extracted
  fun i => if h : i < 2 ^ shape.1 then leaves[i]'(by simpa only [leaves, Array.size_ofFn] using h) else none

/-- Materialization preserves VCVio's exact mask, including every hidden column. -/
theorem merkleLeaves_eq {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (X : ExtractorMap Coins (List K) Commit.Digest)
    (slot : Fin (treeShapes params.schedule params.semanticRowWords).length) (c : Coins) :
    merkleLeaves params A X slot c =
      let shape := (treeShapes params.schedule params.semanticRowWords)[slot]
      fun i => if bound : i < 2 ^ shape.1 then
        MixedMerkleTree.Knowledge.extractedMask Commit.hashLeaf Commit.compress [] shape.1 0
          (fun _ => false) (Commit.mixedAdversary Commit.hash shape.1 shape.2.1 shape.2.2
            (merkleAdversary params A slot)) X c ⟨i, bound⟩
      else none := by
  funext i
  unfold merkleLeaves
  split_ifs <;> simp only [Array.getElem_ofFn]

/-- Decode each committed word from the top-down Merkle extractor, preserving its occurrence
index and its base-field or extension-field leaf layout. -/
def Presentation.messages : {original : Protocol} → (presentation : Presentation original) →
    (path : (compile Commit.Digest presentation.coin).tree.ExecutionPath) →
    (ℕ → ℕ → Option (List K)) → ℕ → ExtractedMessages presentation.coin path
  | _, .refine wire _, path, leaves, slot => wire.messages path leaves slot
  | _, .done, _, _, _ => fun index => nomatch index
  | _, @Presentation.sender _ _ _ _ next, path, leaves, slot => (next path.1).messages path.2 leaves slot
  | _, @Presentation.reveal _ _ _ _ _ next, path, leaves, slot => next.messages path.2 leaves slot
  | _, @Presentation.merkle _ _ _ _ layout next, path, leaves, slot => fun occurrence =>
      match occurrence with
      | .inl _ => layout.decode (leaves slot)
      | .inr occurrence => next.messages path.2 leaves (slot + 1) occurrence
  | _, @Presentation.announce _ _ _ _ _ next, path, leaves, slot => (next path.1).messages path.2 leaves slot
  | _, .grind _ next, path, leaves, slot => next.messages path.2 leaves slot
  | _, @Presentation.challenge _ _ _ _ _ _ _ _ next, path, leaves, slot => next.messages path.2 leaves slot

/-- The `StandardBcs` message extractor is exactly VCVio extraction through the leaf layouts. -/
@[macro_inline] def messages {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) :
    ExtractedMessages (coin params) (A c).2.1 :=
  let images := Vector.ofFn fun slot : Fin (treeShapes params.schedule params.semanticRowWords).length =>
    merkleLeaves params A X slot c
  (presentation params).messages (A c).2.1 (fun index =>
    if bound : index < (treeShapes params.schedule params.semanticRowWords).length then
      images[index] else fun _ => none) 0

/-- Sharing complete occurrence images preserves the original message map. -/
theorem messages_eq {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) :
    messages params A X c =
      (presentation params).messages (A c).2.1 (fun index =>
        if bound : index < (treeShapes params.schedule params.semanticRowWords).length then
          merkleLeaves params A X ⟨index, bound⟩ c else fun _ => none) 0 := by
  simp only [messages, Vector.getElem_ofFn]

/-- A verifying supplied Merkle leaf differs from the extractor at some commitment occurrence. -/
def Disagree {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) : Prop :=
  ∃ slot : Fin (treeShapes params.schedule params.semanticRowWords).length,
    let shape := (treeShapes params.schedule params.semanticRowWords)[slot]
    Commit.Disagree Commit.hash shape.1 shape.2.1 shape.2.2 (merkleAdversary params A slot) X c

/-- Compiled disagreement exposes a node failure in the fixed commitment schedule. -/
theorem disagreement_implies_nodeBad {prog : Semantics.Program} {input : Semantics.PublicInput}
    {M p : ℕ} (params : Compose.Parameters prog input M p) {Coins : Type}
    (A : Coins → Proof params) (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins)
    (disagree : Disagree params A X c) :
    ∃ position ∈ merklePositions params.schedule params.semanticRowWords,
      MixedMerkleTree.Knowledge.NodeBad Commit.answer (nodeAdversary params A X position)
        (X position.2 (nodeAdversary params A X position)) c := by
  obtain ⟨slot, disagree⟩ := disagree
  obtain ⟨position, member, bad⟩ := Commit.disagreement_implies_nodeBad Commit.hash
    ((treeShapes params.schedule params.semanticRowWords)[slot]).1
    ((treeShapes params.schedule params.semanticRowWords)[slot]).2.1
    ((treeShapes params.schedule params.semanticRowWords)[slot]).2.2
    (merkleAdversary params A slot) X c disagree
  exact ⟨(slot, position), Finset.mem_biUnion.mpr
    ⟨slot, Finset.mem_univ _, Finset.mem_image.mpr ⟨position, member, rfl⟩⟩, bad⟩

/-- The total binding error is the finite sum of Keccak node-failure probabilities. -/
noncomputable def merkleError {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) {Coins : Type} [SampleableType Coins]
    (A : Coins → Proof params) (X : ExtractorMap Coins (List K) Commit.Digest) : ℝ≥0∞ :=
  ∑ position ∈ merklePositions params.schedule params.semanticRowWords,
    nodeFail Commit.answer (nodeAdversary params A X position) (X position.2 (nodeAdversary params A X position))

/-- The pruned-opening transfer lemmas and VCVio's mixed-tree knowledge bound bound disagreement
by the explicit sum over commitment occurrences and their node positions. -/
theorem disagreement_bound {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) {Coins : Type} [SampleableType Coins]
    (A : Coins → Proof params) (X : ExtractorMap Coins (List K) Commit.Digest) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[Disagree params A X c] ≤ merkleError params A X := by
  classical
  let slots := Finset.univ (α := Fin (treeShapes params.schedule params.semanticRowWords).length)
  calc
    _ ≤ ∑ slot ∈ slots, Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
        let shape := (treeShapes params.schedule params.semanticRowWords)[slot]
        Commit.Disagree Commit.hash shape.1 shape.2.1 shape.2.2 (merkleAdversary params A slot) X c] := by
      refine (prEvent_mono ($ᵗ Coins : ProbComp Coins) _ _ ?_).trans
        (prEvent_exists_finset_le slots ($ᵗ Coins : ProbComp Coins)
          (fun slot c => let shape := (treeShapes params.schedule params.semanticRowWords)[slot]
            Commit.Disagree Commit.hash shape.1 shape.2.1 shape.2.2 (merkleAdversary params A slot) X c))
      intro c disagree
      obtain ⟨slot, failure⟩ := disagree
      exact ⟨slot, Finset.mem_univ slot, failure⟩
    _ ≤ ∑ slot ∈ slots, ∑ v ∈ MixedMerkleTree.Knowledge.positions
        ((treeShapes params.schedule params.semanticRowWords)[slot]).1 0 (fun _ => false),
        nodeFail Commit.answer (nodeAdversary params A X (slot, v))
          (X v (nodeAdversary params A X (slot, v))) :=
      Finset.sum_le_sum fun slot _ => Commit.disagreement_bound Commit.hash
        ((treeShapes params.schedule params.semanticRowWords)[slot]).1 ((treeShapes params.schedule params.semanticRowWords)[slot]).2.1
        ((treeShapes params.schedule params.semanticRowWords)[slot]).2.2 (merkleAdversary params A slot) X
    _ = merkleError params A X := by
      unfold merkleError merklePositions
      rw [Finset.sum_biUnion]
      · apply Finset.sum_congr rfl
        intro slot _
        rw [Finset.sum_image]
        intro a _ b _ equal
        exact (Prod.mk.inj equal).2
      · intro a _ b _ different
        apply Finset.disjoint_left.mpr
        intro position ha hb
        obtain ⟨va, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨vb, _, equal⟩ := Finset.mem_image.mp hb
        exact different (Prod.mk.inj equal).1.symm

end LeanVmSecurity.Compiled
