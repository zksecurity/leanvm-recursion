/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.Presentation

/-! Concrete commitment paths, Merkle extraction and the verifier's opened-word view. The
announced query lists are checked against the WHIR path, and authentication hints are not
absorbed into the challenge table. Public setup and the statement are fixed before a proof. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

@[expose] public section
namespace LeanVmSecurity.Compiled

open LeanVmSecurity.Field LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp
open StandardBcs StateRestoration
open MixedMerkleTree.Knowledge (ExtractorMap extractedLeaves nodeFail derivedAdversary)
open scoped ENNReal

noncomputable section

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

/-- Acceptance of a single root's checked pruned batch. -/
def TreeOpening.accepts (tree : TreeOpening) : Prop :=
  Commit.accepts tree.height tree.rowWords tree.leafWords tree.opening.queries
    tree.opening.batch tree.root = true

/-- Reconstructed leaves, with absent or malformed paths interpreted as zero data. -/
def TreeOpening.openedLeaves (tree : TreeOpening) (index : ℕ) : List K :=
  match Commit.expand tree.height tree.rowWords tree.leafWords tree.opening.queries tree.opening.batch with
  | none => []
  | some (_, paths) => ((paths.find? fun path => path.index == index).map Commit.Path.leaf).getD []

/-- Read the root and shape at every PCS commitment occurrence. -/
def Presentation.trees : {original : Protocol} → (presentation : Presentation original) →
    (compile Commit.Digest presentation.coin).tree.ExecutionPath → Openings → ℕ → List TreeOpening
  | _, .done, _, _, _ => []
  | _, @Presentation.sender _ _ _ _ next, path, openings, index =>
      (next path.1).trees path.2 openings index
  | _, @Presentation.reveal _ _ _ _ _ next, path, openings, index => next.trees path.2 openings index
  | _, @Presentation.merkle _ _ _ _ layout next, path, openings, index =>
      ⟨path.1, layout.height, layout.rowWords, layout.leafWords, openingAt openings index⟩ ::
        next.trees path.2 openings (index + 1)
  | _, .grind _ next, path, openings, index => next.trees path.2 openings index
  | _, @Presentation.challenge _ _ _ _ _ _ _ _ next, path, openings, index => next.trees path.2 openings index

/-- Reconstruct the original oracle words solely from the supplied authentication rows. -/
def Presentation.openedMessages : {original : Protocol} → (presentation : Presentation original) →
    (path : (compile Commit.Digest presentation.coin).tree.ExecutionPath) →
    Openings → ℕ → ExtractedMessages presentation.coin path
  | _, .done, _, _, _ => fun index => nomatch index
  | _, @Presentation.sender _ _ _ _ next, path, openings, index =>
      (next path.1).openedMessages path.2 openings index
  | _, @Presentation.reveal _ _ _ _ _ next, path, openings, index => next.openedMessages path.2 openings index
  | _, @Presentation.merkle _ _ _ _ layout next, path, openings, index => fun occurrence =>
      match occurrence with
      | .inl _ => layout.decode
          (TreeOpening.openedLeaves
            ⟨path.1, layout.height, layout.rowWords, layout.leafWords, openingAt openings index⟩)
      | .inr occurrence => next.openedMessages path.2 openings (index + 1) occurrence
  | _, .grind _ next, path, openings, index => next.openedMessages path.2 openings index
  | _, @Presentation.challenge _ _ _ _ _ _ _ _ next, path, openings, index => next.openedMessages path.2 openings index

/-- The verifier's ideal path, using its own decoded opening rows for oracle answers. -/
def Presentation.openedPath {original : Protocol} (presentation : Presentation original)
    (path : (compile Commit.Digest presentation.coin).tree.ExecutionPath) (openings : Openings) :
    original.tree.ExecutionPath :=
  presentation.originalPath
    (extractedPath presentation.coin path (presentation.openedMessages path openings 0))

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
def openingAccept {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (proof : Proof params) : Prop :=
  let path := (presentation params).openedPath proof.2.1 proof.2.2
  let parts := Compose.executionParts params path
  Compose.Accepts params path ∧
    proof.2.2.map OpeningBatch.queries = whirQueries params.schedule parts.2 ∧
    proof.2.2.length = (trees params proof).length ∧
    ∀ tree ∈ trees params proof, tree.accepts

/-- Fixed public height and widths at each commitment occurrence. -/
def treeShapes {n : ℕ} (schedule : Whir.Schedule K n) : List (ℕ × ℕ × ℕ) :=
  ((baseLayout schedule).height, (baseLayout schedule).rowWords, (baseLayout schedule).leafWords) ::
    later schedule
where
  /-- Later encoded levels have three limbs per extension-field row. -/
  later : {n : ℕ} → Whir.Schedule K n → List (ℕ × ℕ × ℕ)
    | _, .last .. => []
    | _, .more _ _ _ rest =>
      ((extensionLayout rest).height, (extensionLayout rest).rowWords,
        (extensionLayout rest).leafWords) :: later rest

/-- Commitment occurrences on every path have exactly the fixed schedule's tree shapes. -/
theorem trees_shapes {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (proof : Proof params) :
    (trees params proof).map (fun tree => (tree.height, tree.rowWords, tree.leafWords)) =
      treeShapes params.schedule := by
  sorry

/-- One same-coins wire adversary for an explicitly indexed commitment occurrence. -/
def merkleAdversary {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (slot : Fin (treeShapes params.schedule).length) : Commit.Adversary Coins := fun c =>
  let tree := (trees params (A c))[slot.val]?.getD
    ⟨Vector.replicate 32 0, 0, 0, 0, ⟨[], ⟨[], []⟩⟩⟩
  (tree.root, tree.opening.queries, tree.opening.batch)

/-- Merkle positions include both the commitment occurrence and its mixed-tree position. -/
def merklePositions {n : ℕ} (schedule : Whir.Schedule K n) :
    Finset (Fin (treeShapes schedule).length × MixedMerkleTree.Knowledge.Position) :=
  (Finset.univ : Finset (Fin (treeShapes schedule).length)).biUnion fun slot =>
    (MixedMerkleTree.Knowledge.positions ((treeShapes schedule)[slot]).1 0 (fun _ => false)).image
      (fun position => (slot, position))

/-- The derived Keccak node adversary at a concrete commitment and tree position. -/
def nodeAdversary {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (X : ExtractorMap Coins (List K) Commit.Digest)
    (position : Fin (treeShapes params.schedule).length × MixedMerkleTree.Knowledge.Position) :=
  let shape := (treeShapes params.schedule)[position.1]
  derivedAdversary Commit.hashLeaf Commit.compress [] shape.1 0 (fun _ => false)
    (Commit.mixedAdversary shape.1 shape.2.1 shape.2.2
      (merkleAdversary params A position.1)) X position.2

/-- Extract the complete leaf image for one explicit commitment occurrence. -/
def merkleLeaves {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (X : ExtractorMap Coins (List K) Commit.Digest)
    (slot : Fin (treeShapes params.schedule).length) (c : Coins) : ℕ → List K :=
  let shape := (treeShapes params.schedule)[slot]
  extractedLeaves Commit.hashLeaf Commit.compress [] shape.1 0 (fun _ => false)
    (Commit.mixedAdversary shape.1 shape.2.1 shape.2.2 (merkleAdversary params A slot)) X c

/-- Decode each committed word from the top-down Merkle extractor, preserving its occurrence
index and its base-field or extension-field leaf layout. -/
def Presentation.messages : {original : Protocol} → (presentation : Presentation original) →
    (path : (compile Commit.Digest presentation.coin).tree.ExecutionPath) →
    (ℕ → ℕ → List K) → ℕ → ExtractedMessages presentation.coin path
  | _, .done, _, _, _ => fun index => nomatch index
  | _, @Presentation.sender _ _ _ _ next, path, leaves, slot => (next path.1).messages path.2 leaves slot
  | _, @Presentation.reveal _ _ _ _ _ next, path, leaves, slot => next.messages path.2 leaves slot
  | _, @Presentation.merkle _ _ _ _ layout next, path, leaves, slot => fun occurrence =>
      match occurrence with
      | .inl _ => layout.decode (leaves slot)
      | .inr occurrence => next.messages path.2 leaves (slot + 1) occurrence
  | _, .grind _ next, path, leaves, slot => next.messages path.2 leaves slot
  | _, @Presentation.challenge _ _ _ _ _ _ _ _ next, path, leaves, slot => next.messages path.2 leaves slot

/-- The `StandardBcs` message extractor is exactly VCVio extraction through the leaf layouts. -/
def messages {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) :
    ExtractedMessages (coin params) (A c).2.1 :=
  (presentation params).messages (A c).2.1 (fun index =>
    if bound : index < (treeShapes params.schedule).length then
      merkleLeaves params A X ⟨index, bound⟩ c else fun _ => []) 0

/-- A verifying supplied Merkle leaf differs from the extractor at some commitment occurrence. -/
def Disagree {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) : Prop :=
  ∃ slot : Fin (treeShapes params.schedule).length,
    let shape := (treeShapes params.schedule)[slot]
    Commit.Disagree shape.1 shape.2.1 shape.2.2 (merkleAdversary params A slot) X c

/-- The total binding error is the finite sum of Keccak node-failure probabilities. -/
def merkleError {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) {Coins : Type} [SampleableType Coins]
    (A : Coins → Proof params) (X : ExtractorMap Coins (List K) Commit.Digest) : ℝ≥0∞ :=
  ∑ position ∈ merklePositions params.schedule,
    nodeFail Commit.answer (nodeAdversary params A X position) (X (nodeAdversary params A X position))

/-- The pruned-opening transfer lemmas and VCVio's mixed-tree knowledge bound bound disagreement
by the explicit sum over commitment occurrences and their node positions. -/
theorem disagreement_bound {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) {Coins : Type} [SampleableType Coins]
    (A : Coins → Proof params) (X : ExtractorMap Coins (List K) Commit.Digest) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[Disagree params A X c] ≤ merkleError params A X := by
  sorry

end
end LeanVmSecurity.Compiled
