/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.Transfer
public import Mathlib.Lean.Thunk
public import Std.Data.TreeMap.Lemmas
public import LeanVmSecurity.Wire.ScalarMerkle

/-! Reconstruct oracle messages and authenticate each expanded Merkle batch once. -/

set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
set_option maxRecDepth 8192

@[expose] public section
namespace LeanVmSecurity.Wire
open LeanVmSecurity.Field LeanVmSecurity.Compiled
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs

/-- One expanded tree supplies both its complete leaf image and its root check. -/
def prepareTree (tree : TreeOpening) : (Nat → Option (List K)) × Thunk Bool :=
  let expanded := Thunk.mk fun _ => Commit.Scalar.expandScalar tree.height tree.rowWords tree.leafWords tree.opening.queries tree.opening.batch
  (fun index => match expanded.get with
    | none => none
    | some (_, paths) =>
      (paths.find? fun path => path.index == index).map Commit.Path.leaf,
   Thunk.mk fun _ => match expanded.get with
    | none => false
    | some (digest, _) => digest == tree.root)

/-- Shared tree expansion recovers the exact specification leaf image. -/
theorem prepareTree_leaves (tree : TreeOpening) : (prepareTree tree).1 = tree.openedLeaves Commit.hash := by
  funext index
  cases expanded : Commit.expand Commit.hash tree.height tree.rowWords tree.leafWords tree.opening.queries tree.opening.batch with
  | none => simp only [prepareTree, Thunk.get_mk, TreeOpening.openedLeaves, Commit.Scalar.expandScalar_eq,
      expanded]
  | some value =>
    rcases value with ⟨root, paths⟩
    simp only [prepareTree, Thunk.get_mk, TreeOpening.openedLeaves, Commit.Scalar.expandScalar_eq,
      expanded]

/-- Shared tree expansion performs the exact authenticated-root check. -/
theorem prepareTree_root (tree : TreeOpening) : (prepareTree tree).2.get =
    Commit.accepts Commit.hash tree.height tree.rowWords tree.leafWords tree.opening.queries tree.opening.batch tree.root := by
  change (match Commit.Scalar.expandScalar tree.height tree.rowWords tree.leafWords tree.opening.queries
      tree.opening.batch with
    | none => false
    | some (digest, _) => digest == tree.root) = _
  rw [Commit.Scalar.expandScalar_eq]
  rfl

/-- Index opened rows once, preserving the first supplied row at each index. -/
def openedLeafIndex (paths : List Commit.Path) : Std.TreeMap Nat (List K) :=
  paths.foldr (fun path index => index.insert path.index path.leaf) {}
/-- Indexed row lookup equals the specification's first matching path. -/
theorem openedLeafIndex_get (paths : List Commit.Path) (i : Nat) :
    (openedLeafIndex paths)[i]? = (paths.find? fun path => path.index == i).map Commit.Path.leaf := by
  induction paths with
  | nil => rfl
  | cons path paths ih =>
    simp only [openedLeafIndex, List.foldr_cons, Std.TreeMap.getElem?_insert, List.find?_cons]
    by_cases same : path.index = i
    · simp only [same, Nat.compare_eq_eq, beq_self_eq_true, ite_true, Option.map_some]
    · simp only [Nat.compare_eq_eq, same, beq_eq_false_iff_ne.mpr same, ite_false]
      exact ih
/-- Reuse one ordered leaf index and one authenticated expansion. -/
def prepareTreeIndexed (tree : TreeOpening) : (Nat → Option (List K)) × Thunk Bool :=
  let expanded := Thunk.mk fun _ => Commit.Scalar.expandScalar tree.height tree.rowWords tree.leafWords tree.opening.queries tree.opening.batch
  let index := Thunk.mk fun _ => match expanded.get with
    | none => openedLeafIndex []
    | some (_, paths) => openedLeafIndex paths
  (fun row => index.get[row]?,
   Thunk.mk fun _ => match expanded.get with
    | none => false
    | some (digest, _) => digest == tree.root)
/-- Indexed leaf access preserves first-path selection for every supplied opening. -/
theorem prepareTreeIndexed_eq (tree : TreeOpening) : prepareTreeIndexed tree = prepareTree tree := by
  unfold prepareTreeIndexed prepareTree
  simp only [Thunk.get_mk]
  congr 1
  funext row
  cases expanded : Commit.Scalar.expandScalar tree.height tree.rowWords tree.leafWords tree.opening.queries tree.opening.batch with
  | none => rfl
  | some value =>
    rcases value with ⟨digest, paths⟩
    simp only [openedLeafIndex_get]
/-- Compile prepared trees with shared first-path lookup indexes. -/
@[csimp] theorem prepareTree_indexed : prepareTree = prepareTreeIndexed := by
  funext tree
  exact (prepareTreeIndexed_eq tree).symm

/-- A reconstructed protocol path retains its authenticated roots and commitment count. -/
structure PreparedPath (original : Protocol) where
  /-- Original oracle messages decoded from the supplied authentication rows. -/
  path : original.tree.ExecutionPath
  /-- Conjunction of the root checks, sharing all expansions with the decoded messages. -/
  authenticated : Thunk Bool
  /-- Number of encountered Merkle commitment occurrences. -/
  treeCount : Nat

/-- Parse a compiled path and reuse every Merkle expansion for decoding and authentication. -/
def preparePath : {original : Protocol} → (presentation : Presentation original) →
    (compile Commit.Digest presentation.coin).tree.ExecutionPath → Openings → Nat → PreparedPath original
  | _, .refine wire projection, path, openings, slot =>
    let rest := preparePath wire path openings slot
    ⟨projection.path rest.path, rest.authenticated, rest.treeCount⟩
  | _, .done, _, _, _ => ⟨PUnit.unit, Thunk.mk fun _ => true, 0⟩
  | _, @Presentation.sender _ _ _ _ next, path, openings, slot =>
    let rest := preparePath (next path.1) path.2 openings slot
    ⟨⟨path.1, rest.path⟩, rest.authenticated, rest.treeCount⟩
  | _, @Presentation.reveal _ _ _ _ _ next, path, openings, slot =>
    let rest := preparePath next path.2 openings slot
    ⟨⟨path.1, rest.path⟩, rest.authenticated, rest.treeCount⟩
  | _, @Presentation.merkle _ _ _ _ layout next, path, openings, slot =>
    let tree := prepareTree ⟨path.1, layout.height, layout.rowWords, layout.leafWords, openingAt openings slot⟩
    let rest := preparePath next path.2 openings (slot+1)
    ⟨⟨layout.decode tree.1, rest.path⟩, Thunk.mk (fun _ => tree.2.get && rest.authenticated.get), rest.treeCount+1⟩
  | _, @Presentation.announce _ _ _ _ _ next, path, openings, slot =>
    preparePath (next path.1) path.2 openings slot
  | _, .grind _ next, path, openings, slot => preparePath next path.2 openings slot
  | _, @Presentation.challenge _ _ _ _ _ move shape _ next, path, openings, slot =>
    let rest := preparePath next path.2 openings slot
    ⟨⟨move path.1, cast (congrArg (fun p : Protocol => p.tree.ExecutionPath)
      (shape path.1).symm) rest.path⟩, rest.authenticated, rest.treeCount⟩

/-- Direct reconstruction retains the exact typed oracle path. -/
theorem preparePath_path {original : Protocol} (presentation : Presentation original)
    (path : (compile Commit.Digest presentation.coin).tree.ExecutionPath) (openings : Openings) (slot : Nat) :
    (preparePath presentation path openings slot).path =
      presentation.reconstruct path openings (fun _ tree => tree.openedLeaves Commit.hash) slot := by
  induction presentation generalizing slot with
  | refine wire projection ih => exact congrArg projection.path (ih path slot)
  | done => rfl
  | sender encode next ih => exact congrArg (Sigma.mk path.1) (ih path.1 path.2 slot)
  | reveal encode next ih => exact congrArg (Sigma.mk path.1) (ih path.2 slot)
  | merkle layout next ih =>
    rename_i Messages inst interface rest
    change (⟨layout.decode (prepareTree ⟨path.1, layout.height, layout.rowWords, layout.leafWords, openingAt openings slot⟩).1,
      (preparePath next path.2 openings (slot+1)).path⟩ : Sigma (fun _ : Messages => rest.tree.ExecutionPath)) = _
    rw [prepareTree_leaves, ih]
    rfl
  | announce encode valid next ih => exact ih path.1 path.2 slot
  | grind bits next ih => exact ih path.2 slot
  | challenge move shape draw next ih =>
    exact congrArg (Sigma.mk (move path.1)) (congrArg
      (cast (congrArg (fun p : Protocol => p.tree.ExecutionPath) (shape path.1).symm)) (ih path.2 slot))

/-- Preparation reconstructs the exact opening-based protocol path at its first commitment. -/
theorem preparePath_opened {original : Protocol} (presentation : Presentation original)
    (path : (compile Commit.Digest presentation.coin).tree.ExecutionPath) (openings : Openings) :
    (preparePath presentation path openings 0).path = presentation.openedPath Commit.hash path openings := by
  rw [preparePath_path]
  exact (presentation.reconstruct_opened Commit.hash path openings 0).symm

/-- Prepared commitment counts equal the exact presentation tree list's length. -/
theorem preparePath_count {original : Protocol} (presentation : Presentation original)
    (path : (compile Commit.Digest presentation.coin).tree.ExecutionPath) (openings : Openings) (slot : Nat) :
    (preparePath presentation path openings slot).treeCount = (presentation.trees path openings slot).length := by
  induction presentation generalizing slot with
  | refine wire projection ih => exact ih path slot
  | done => rfl
  | sender encode next ih => exact ih path.1 path.2 slot
  | reveal encode next ih => exact ih path.2 slot
  | merkle layout next ih =>
    change (preparePath next path.2 openings (slot+1)).treeCount+1 = (next.trees path.2 openings (slot+1)).length+1
    rw [ih]
  | announce encode valid next ih => exact ih path.1 path.2 slot
  | grind bits next ih => exact ih path.2 slot
  | challenge move shape draw next ih => exact ih path.2 slot

/-- Prepared authentication checks exactly every reconstructed tree root. -/
theorem preparePath_authenticated {original : Protocol} (presentation : Presentation original)
    (path : (compile Commit.Digest presentation.coin).tree.ExecutionPath) (openings : Openings) (slot : Nat) :
    (preparePath presentation path openings slot).authenticated.get = true ↔
      ∀ tree ∈ presentation.trees path openings slot, tree.accepts Commit.hash := by
  induction presentation generalizing slot with
  | refine wire projection ih => exact ih path slot
  | done =>
    change true = true ↔ ∀ tree ∈ ([] : List TreeOpening), tree.accepts Commit.hash
    simp only [List.not_mem_nil, false_implies, implies_true]
  | sender encode next ih => exact ih path.1 path.2 slot
  | reveal encode next ih => exact ih path.2 slot
  | merkle layout next ih =>
    let tree : TreeOpening := ⟨path.1, layout.height, layout.rowWords, layout.leafWords, openingAt openings slot⟩
    change ((prepareTree tree).2.get && (preparePath next path.2 openings (slot+1)).authenticated.get) = true ↔
      ∀ item ∈ tree :: next.trees path.2 openings (slot+1), item.accepts Commit.hash
    rw [Bool.and_eq_true, ih, List.forall_mem_cons, prepareTree_root]
    rfl
  | announce encode valid next ih => exact ih path.1 path.2 slot
  | grind bits next ih => exact ih path.2 slot
  | challenge move shape draw next ih => exact ih path.2 slot

end LeanVmSecurity.Wire
