/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.Transfer

/-! Accepted authentication batches transfer the composed verifier to the extracted words. -/

set_option Elab.async false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

@[expose] public section
namespace LeanVmSecurity.Compiled

open LeanVmSecurity.Field LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security
open StandardBcs

noncomputable section

/-- Authentication transfers acceptance to any complete leaf images agreeing at the sampled columns. -/
theorem authenticated_acceptance_of_leafAgreement (hash : ByteArray → Commit.Digest) {prog : Semantics.Program} {input : Semantics.PublicInput}
    {M p : ℕ} (params : Compose.Parameters prog input M p) (proof : Proof params)
    (leafImage : ℕ → ℕ → Option (List K)) (accepted : openingAccept hash params proof)
    (agreement : LeafAgreement (fun _ tree => tree.openedLeaves hash)
      (fun index _ => leafImage index) 0 (trees params proof)) :
    Compose.Accepts params ((presentation params).originalPath
      (StandardBcs.extractedPath (coin params) proof.2.1
        ((presentation params).messages proof.2.1 leafImage 0))) := by
  let openings := proof.2.2
  let first : ℕ → TreeOpening → ℕ → Option (List K) := fun _ tree => tree.openedLeaves hash
  let leaves := leafImage
  let second : ℕ → TreeOpening → ℕ → Option (List K) := fun index _ => leaves index
  let rootTree : TreeOpening := ⟨proof.2.1.2.1, (baseLayout params.schedule params.semanticRowWords).height,
    (baseLayout params.schedule params.semanticRowWords).rowWords, (baseLayout params.schedule params.semanticRowWords).leafWords, openingAt openings 0⟩
  obtain ⟨outer, whir, tree_eq, parsed⟩ :=
    (outerPresentation prog params.layout p).append_split (whirPresentation params.schedule)
      (outerPresentation_shapes prog params.layout p) proof.2.1.2.2 openings 1
  let out := (Compose.outerReduction params.stack input).output outer
  have fullAgreement := agreement
  change (∀ index ∈ rootTree.opening.queries, first 0 rootTree index = second 0 rootTree index) ∧
    LeafAgreement first second 1
      (((outerPresentation prog params.layout p).append (whirPresentation params.schedule)).trees
        proof.2.1.2.2 openings 1) at fullAgreement
  rw [tree_eq] at fullAgreement
  have queried := congrArg (List.map OpeningBatch.queries)
    (trees_openings params proof accepted.2.2.1)
  simp only [List.map_map] at queried
  have queryLists := queried.trans accepted.2.1
  change (trees params proof).map (fun tree => tree.opening.queries) =
    whirQueries params.schedule (Compose.executionParts params
      ((presentation params).originalPath (StandardBcs.extractedPath (coin params) proof.2.1
        ((presentation params).openedMessages hash proof.2.1 openings 0)))).2 at queryLists
  erw [Presentation.reconstruct_opened] at queryLists
  change (rootTree :: ((outerPresentation prog params.layout p).append (whirPresentation params.schedule)).trees
      proof.2.1.2.2 openings 1).map (fun tree => tree.opening.queries) =
    whirQueries params.schedule (Compose.splitPath (Compose.outerProtocol prog params.layout p)
      (Whir.opening E params.schedule)
      (((outerPresentation prog params.layout p).append (whirPresentation params.schedule)).reconstruct
        proof.2.1.2.2 openings first 1)).2 at queryLists
  rw [tree_eq, parsed] at queryLists
  have whir_eq := whir_accepts_congr params.schedule whir openings first second 1
    (Whir.mapMasked (algebraMap K E) ((baseLayout params.schedule params.semanticRowWords).decode (first 0 rootTree)))
    (Whir.mapMasked (algebraMap K E) ((baseLayout params.schedule params.semanticRowWords).decode (second 0 rootTree)))
    (out.claims params.stack input) rootTree.opening.queries queryLists
    (fun column member => by
      unfold Whir.mapMasked
      rw [baseLayout_congr params.schedule params.semanticRowWords _ _ column
        (fullAgreement.1 column.val member)])
    fullAgreement.2
  have acceptedOriginal := accepted.1
  change Compose.Accepts params ((presentation params).originalPath
    (StandardBcs.extractedPath (coin params) proof.2.1
      ((presentation params).openedMessages hash proof.2.1 openings 0))) at acceptedOriginal
  erw [Presentation.reconstruct_opened] at acceptedOriginal
  simp only [Compose.Accepts, Compose.executionParts] at acceptedOriginal
  erw [parsed first] at acceptedOriginal
  change Compose.publicAccepted params.stack out.1.1.1.2 out.1.2 ∧
    Whir.accepts (algebraMap K E) params.schedule
      (Whir.mapMasked (algebraMap K E) ((baseLayout params.schedule params.semanticRowWords).decode (first 0 rootTree)))
      (out.claims params.stack input)
      ((whirPresentation params.schedule).reconstruct whir openings first 1) = true at acceptedOriginal
  change Compose.Accepts params ((presentation params).originalPath
    (StandardBcs.extractedPath (coin params) proof.2.1
      ((presentation params).messages proof.2.1 leaves 0)))
  erw [Presentation.reconstruct_messages (openings := openings)]
  simp only [Compose.Accepts, Compose.executionParts]
  erw [parsed second]
  exact ⟨acceptedOriginal.1, whir_eq ▸ acceptedOriginal.2⟩


/-- Authentication transfers composed acceptance to the identical same-coins extracted path. -/
theorem authenticated_acceptance {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (X : MixedMerkleTree.Knowledge.ExtractorMap Coins (List K) Commit.Digest) (c : Coins)
    (accepted : openingAccept Commit.hash params (A c)) (agreement : ¬ Disagree params A X c) :
    Compose.Accepts params ((presentation params).originalPath
      (StandardBcs.extractedPath (coin params) (A c).2.1 (messages params A X c))) := by
  rw [messages_eq]
  exact authenticated_acceptance_of_leafAgreement Commit.hash params (A c) _ accepted
    (leafAgreement params A X c accepted agreement)


end
end LeanVmSecurity.Compiled
