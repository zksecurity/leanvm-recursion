/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.Transcript

/-! The compiled verifier reads the commitment hash only through the Merkle expansions of the proof's
trees. -/

set_option autoImplicit false

@[expose] public section
namespace LeanVmSecurity.Compiled
open LeanVmSecurity.Field
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs

/-- Two hashes expand a tree opening identically. -/
def ExpandsAgree (hash other : ByteArray → Commit.Digest) (tree : TreeOpening) : Prop :=
  Commit.expand hash tree.height tree.rowWords tree.leafWords tree.opening.queries tree.opening.batch =
    Commit.expand other tree.height tree.rowWords tree.leafWords tree.opening.queries tree.opening.batch

/-- Opened leaves read the hash only through the tree's expansion. -/
theorem TreeOpening.openedLeaves_congr (hash other : ByteArray → Commit.Digest) (tree : TreeOpening)
    (agree : ExpandsAgree hash other tree) : tree.openedLeaves hash = tree.openedLeaves other := by
  unfold TreeOpening.openedLeaves
  rw [agree]

/-- The opened messages read the hash only through the expansions of the presentation's trees. -/
theorem Presentation.openedMessages_congr (hash other : ByteArray → Commit.Digest) {original : Protocol}
    (presentation : Presentation original)
    (path : (compile Commit.Digest presentation.coin).tree.ExecutionPath) (openings : Openings) (slot : ℕ)
    (agree : ∀ tree ∈ presentation.trees path openings slot, ExpandsAgree hash other tree) :
    presentation.openedMessages hash path openings slot = presentation.openedMessages other path openings slot := by
  induction presentation generalizing slot with
  | refine wire projection ih => exact ih path slot agree
  | done => funext i; exact nomatch i
  | sender encode next ih => exact ih path.1 path.2 slot agree
  | reveal encode next ih => exact ih path.2 slot agree
  | merkle layout next ih =>
      funext i
      cases i with
      | inl i =>
          exact congrArg layout.decode (TreeOpening.openedLeaves_congr hash other _ (agree _ List.mem_cons_self))
      | inr i => exact congrFun (ih path.2 (slot + 1) fun tree member => agree tree (List.mem_cons_of_mem _ member)) i
  | announce encode valid next ih => exact ih path.1 path.2 slot agree
  | grind bits next ih => exact ih path.2 slot agree
  | challenge move shape draw next ih => exact ih path.2 slot agree

/-- Compiled acceptance reads the hash only through the expansions of the proof's trees. -/
theorem accept_congr (hash other : ByteArray → Commit.Digest) {prog : Semantics.Program}
    {input : Semantics.PublicInput} {M p : ℕ} (params : Compose.Parameters prog input M p) (bytecode : ByteArray)
    (proof : Proof params) (agree : ∀ tree ∈ trees params proof, ExpandsAgree hash other tree) :
    accept hash params bytecode proof ↔ accept other params bytecode proof := by
  have accepts : ∀ tree ∈ trees params proof, tree.accepts hash ↔ tree.accepts other := by
    intro tree member
    unfold TreeOpening.accepts Commit.accepts
    rw [agree tree member]
  unfold accept openingAccept Presentation.openedPath
  rw [(presentation params).openedMessages_congr hash other proof.2.1 proof.2.2 0 agree]
  constructor
  · rintro ⟨⟨accepted, queried, counted, opened⟩, rest⟩
    exact ⟨⟨accepted, queried, counted, fun tree member => (accepts tree member).mp (opened tree member)⟩, rest⟩
  · rintro ⟨⟨accepted, queried, counted, opened⟩, rest⟩
    exact ⟨⟨accepted, queried, counted, fun tree member => (accepts tree member).mpr (opened tree member)⟩, rest⟩

end LeanVmSecurity.Compiled
