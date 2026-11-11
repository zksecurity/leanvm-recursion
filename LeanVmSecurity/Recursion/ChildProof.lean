/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Deferred
public import LeanVmSecurity.Recursion.Guest.Occurrences
public import LeanVmSecurity.Commit.Consistent

/-! Child proofs as the aggregation guest consumes them: every query occurrence keeps its full leaf
and its own sibling path. Authenticated occurrences are exactly the expansion of their pruned
proof, or their hash inputs contain an explicit Keccak collision. -/

set_option autoImplicit false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
@[expose] public section
namespace LeanVmSecurity.Recursion
open LeanVmSecurity.Field GuestReader Interaction Interaction.Oracle Interaction.Oracle.Security

/-- A node's proof as the guest consumes it: the compiled transcript, every commitment's query
occurrences and the hint. -/
structure Node.OccurrenceProof (setup : NodeSetup) where
  /-- The compiled transcript, without authentication data. -/
  path : (StandardBcs.compile Commit.Digest (Compiled.coin setup.base)).tree.ExecutionPath
  /-- Every commitment's query occurrences, in commitment order. -/
  occurrences : List OccurrenceBatch
  /-- The one scalar replacing native bytecode evaluation. -/
  bytecodeValue : E

/-- A child proof as the guest consumes it, at the child's own announcement. -/
structure OccurrenceProof (setup : Setup) where
  /-- The production configuration parsed from the child's setup scalars. -/
  announcement : Compiled.CheckedAnnouncement setup.program
  /-- Transcript, occurrences and hint at the announced dimensions. -/
  data : Node.OccurrenceProof (setup.node announcement)

/-- Every commitment's query occurrences, in commitment order. -/
def OccurrenceProof.occurrences {setup : Setup} (proof : OccurrenceProof setup) :
    List OccurrenceBatch :=
  proof.data.occurrences

/-- The semantic proof: each commitment's occurrences pruned to one full-width row per position. -/
def OccurrenceProof.pruned {setup : Setup} (proof : OccurrenceProof setup) : Proof setup :=
  let base := (setup.node proof.announcement).base
  ⟨proof.announcement, ⟨⟨proof.data.path,
    (proof.occurrences.zip (Compiled.treeShapes base.schedule base.semanticRowWords)).map
      fun pair => ⟨pair.1.queries, Commit.prune pair.2.1 pair.1.paths⟩⟩, proof.data.bytecodeValue⟩⟩

/-- The commitments of the pruned proof: roots, shapes and pruned openings. -/
def OccurrenceProof.trees {setup : Setup} (proof : OccurrenceProof setup) : List Compiled.TreeOpening :=
  Compiled.trees proof.pruned.node.base proof.pruned.compiled

/-- Every query occurrence authenticates its full leaf under its commitment's root. -/
def OccurrenceProof.Authenticated {setup : Setup} (proof : OccurrenceProof setup) : Prop :=
  List.Forall₂ (fun tree batch => batch.accepts tree.height tree.leafWords tree.root = true)
    proof.trees proof.occurrences

/-- Every commitment's pruned batch expands exactly to its occurrences. -/
def OccurrenceProof.Represented {setup : Setup} (proof : OccurrenceProof setup) : Prop :=
  List.Forall₂ (fun tree batch =>
      batch.Represents tree.height tree.rowWords tree.leafWords tree.opening.batch tree.root)
    proof.trees proof.occurrences

/-- The first Keccak collision among the inputs hashed by any commitment's occurrences. -/
def OccurrenceProof.collision {setup : Setup} (proof : OccurrenceProof setup) : ByteArray × ByteArray :=
  Commit.findCollision (proof.occurrences.map fun batch => Commit.pathCollision batch.paths)

/-- Semantic commitments store full-width rows. -/
theorem treeShapes_full {n : ℕ} (schedule : Whir.Schedule K n) :
    ∀ shape ∈ Compiled.treeShapes schedule (2 ^ schedule.lanes), shape.2.1 = shape.2.2 := by
  have later : ∀ {m : ℕ} (rest : Whir.Schedule K m),
      ∀ shape ∈ Compiled.treeShapes.later rest, shape.2.1 = shape.2.2 := by
    intro m rest
    induction rest with
    | last => simp only [Compiled.treeShapes.later, List.not_mem_nil, false_imp_iff, implies_true]
    | more lanes encoding queries rest ih =>
      intro shape member
      rcases List.mem_cons.mp member with rfl | member
      · rfl
      · exact ih shape member
  intro shape member
  rcases List.mem_cons.mp member with rfl | member
  · rfl
  · exact later schedule shape member

/-- Authenticated occurrences are exactly represented by the pruned proof, or collide in Keccak. -/
theorem OccurrenceProof.represented_or_collision {setup : Setup} (proof : OccurrenceProof setup)
    (authenticated : proof.Authenticated) :
    proof.Represented ∨ Commit.Collision Commit.hash proof.collision.1 proof.collision.2 := by
  by_cases collision : Commit.Collision Commit.hash proof.collision.1 proof.collision.2
  · exact Or.inr collision
  left
  have batchFree : ∀ batch ∈ proof.occurrences,
      ¬ Commit.Collision Commit.hash (Commit.pathCollision batch.paths).1 (Commit.pathCollision batch.paths).2 :=
    fun batch member found => collision ((Commit.findCollision_iff _).mpr
      ⟨_, List.mem_map.mpr ⟨batch, member, rfl⟩, found⟩)
  let base := (setup.node proof.announcement).base
  let shapes := Compiled.treeShapes base.schedule base.semanticRowWords
  have shaped : proof.trees.map (fun tree => (tree.height, tree.rowWords, tree.leafWords)) = shapes :=
    Compiled.trees_shapes base proof.pruned.compiled
  have lengths := authenticated.length_eq
  have shapeLength : proof.trees.length = shapes.length := by
    simpa only [List.length_map] using congrArg List.length shaped
  have openings : proof.trees.map Compiled.TreeOpening.opening =
      (proof.occurrences.zip shapes).map fun pair =>
        (⟨pair.1.queries, Commit.prune pair.2.1 pair.1.paths⟩ : Compiled.OpeningBatch) :=
    Compiled.trees_openings base proof.pruned.compiled (by
      change ((proof.occurrences.zip shapes).map _).length = proof.trees.length
      simp only [List.length_map, List.length_zip, ← lengths, ← shapeLength, Nat.min_self])
  apply List.forall₂_iff_get.mpr
  refine ⟨lengths, fun k treeBound batchBound => ?_⟩
  have accepted := (List.forall₂_iff_get.mp authenticated).2 k treeBound batchBound
  simp only [List.get_eq_getElem] at accepted ⊢
  have shapeBound : k < shapes.length := shapeLength ▸ treeBound
  have shape : ((proof.trees[k]).height, (proof.trees[k]).rowWords, (proof.trees[k]).leafWords) =
      shapes[k] := by
    have entry := List.getElem_of_eq shaped (by simpa only [List.length_map] using treeBound)
    rwa [List.getElem_map] at entry
  have opening : (proof.trees[k]).opening =
      ⟨(proof.occurrences[k]).queries, Commit.prune shapes[k].1 (proof.occurrences[k]).paths⟩ := by
    have entry := List.getElem_of_eq openings (by simpa only [List.length_map] using treeBound)
    rw [List.getElem_map, List.getElem_map, List.getElem_zip] at entry
    exact entry
  have full : (proof.trees[k]).rowWords = (proof.trees[k]).leafWords := by
    have := treeShapes_full base.schedule shapes[k] (List.getElem_mem shapeBound)
    rw [← shape] at this
    exact this
  have height : (proof.trees[k]).height = shapes[k].1 := congrArg Prod.fst shape
  simp only [OccurrenceBatch.accepts, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at accepted
  obtain ⟨nonempty, pathsAccepted⟩ := accepted
  have consistent : Commit.Consistent (proof.occurrences[k]).paths (proof.trees[k]).height
      (proof.trees[k]).root :=
    ⟨fun p member => ⟨(pathsAccepted p member).1.1.1, (pathsAccepted p member).1.2,
        (pathsAccepted p member).2⟩,
      Commit.pathCollision_injective _ (batchFree _ (List.getElem_mem batchBound))⟩
  change Commit.expand Commit.hash (proof.trees[k]).height (proof.trees[k]).rowWords (proof.trees[k]).leafWords
    (proof.occurrences[k]).queries (proof.trees[k]).opening.batch =
      some ((proof.trees[k]).root, (proof.occurrences[k]).paths)
  rw [opening, full, ← height]
  exact consistent.expand_prune nonempty fun p member => (pathsAccepted p member).1.1.2

end LeanVmSecurity.Recursion
