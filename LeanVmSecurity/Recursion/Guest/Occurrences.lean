/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Commit.Merkle
public import LeanVmSecurity.Protocol.Model

/-! Full authenticated query occurrences and their exact relation to compressed openings. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader
open LeanVmSecurity.Field

/-- An opening retains each sampled occurrence, its full leaf and its own sibling path. -/
structure OccurrenceBatch where
  /-- Paths in sampling order, including repeated query indices. -/
  paths : List Commit.Path

/-- Query positions retain their original order and every repeated occurrence. -/
def OccurrenceBatch.queries (batch : OccurrenceBatch) : List Nat := batch.paths.map (·.index)

/-- Authenticate every full leaf independently, without merging rows or path siblings. -/
def OccurrenceBatch.accepts (batch : OccurrenceBatch) (height leafWords : Nat)
    (commitment : Commit.Digest) : Bool :=
  !batch.paths.isEmpty && batch.paths.all fun path =>
    path.index < 2 ^ height && path.leaf.length == leafWords &&
      path.siblings.length == height && path.digest Commit.hash == commitment

/-- The guest's occurrence chain uses its checked inverse challenge and final challenge power. -/
def weightedOccurrences (inverseChallenge challengePower : E) (rowValue : List K → E)
    (paths : List Commit.Path) : E :=
  paths.foldl (fun accumulator path => (accumulator + rowValue path.leaf) * inverseChallenge) 0 * challengePower

/-- Repeated positions contribute twice through the exact two-step guest recurrence. -/
theorem weightedOccurrences_duplicate (inverseChallenge challengePower : E)
    (rowValue : List K → E) (path : Commit.Path) :
    weightedOccurrences inverseChallenge challengePower rowValue [path, path] =
      (rowValue path.leaf * inverseChallenge + rowValue path.leaf) * inverseChallenge * challengePower := by
  simp only [weightedOccurrences, List.foldl_cons, List.foldl_nil, zero_add]

/-- Exact compression restores the same full leaves and paths in the original occurrence order. -/
def OccurrenceBatch.Represents (batch : OccurrenceBatch) (height rowWords leafWords : Nat)
    (compressed : Commit.Pruned) (commitment : Commit.Digest) : Prop :=
  Commit.expand Commit.hash height rowWords leafWords batch.queries compressed = some (commitment, batch.paths)

/-- Exact recovery makes the compressed verifier accept the same commitment. -/
theorem OccurrenceBatch.Represents.accepts {batch : OccurrenceBatch} {height rowWords leafWords : Nat}
    {compressed : Commit.Pruned} {commitment : Commit.Digest}
    (represents : batch.Represents height rowWords leafWords compressed commitment) :
    Commit.accepts Commit.hash height rowWords leafWords batch.queries compressed commitment = true := by
  change Commit.expand Commit.hash height rowWords leafWords batch.queries compressed = some (commitment, batch.paths) at represents
  simp only [Commit.accepts, represents, beq_self_eq_true]

/-- A height-zero full leaf is accepted under its directly computed digest. -/
theorem singleton_full_leaf_accepts (leaf : List K) :
    (OccurrenceBatch.mk [⟨0, leaf, []⟩]).accepts 0 leaf.length (Commit.hashLeaf leaf) = true := by
  simp [OccurrenceBatch.accepts, Commit.Path.digest, MixedMerkleTree.climb_nil, Commit.leafWith_hash_apply]

/-- A compressed singleton reconstructs its omitted leading limb as zero. -/
theorem compressed_singleton_expands (live : K) :
    Commit.expand Commit.hash 0 1 2 [0] ⟨[[live]], []⟩ =
      some (Commit.hashLeaf [0, live], [⟨0, [0, live], []⟩]) := by
  have pos : Commit.positions [0] = [0] := by simp [Commit.positions, List.eraseDups_cons]
  simp [Commit.expand, pos, Commit.expandLevels, Commit.restoreLeaf, Commit.leafWith_hash_apply]

/-- The compressed singleton with one live limb authenticates its zero-restored image. -/
theorem compressed_singleton_root (live : K) (commitment : Commit.Digest) :
    Commit.accepts Commit.hash 0 1 2 [0] ⟨[[live]], []⟩ commitment =
      (Commit.hashLeaf [0, live] == commitment) := by
  simp only [Commit.accepts, compressed_singleton_expands]

/-- A nonzero omitted limb prevents exact recovery, independently of any hash equality. -/
theorem nonzero_prefix_not_represented (leading live : K) (nonzero : leading ≠ 0)
    (commitment : Commit.Digest) :
    ¬ (OccurrenceBatch.mk [⟨0, [leading, live], []⟩]).Represents 0 1 2 ⟨[[live]], []⟩ commitment := by
  intro represents
  change Commit.expand Commit.hash 0 1 2 [0] ⟨[[live]], []⟩ = some (commitment, [⟨0, [leading, live], []⟩]) at represents
  rw [compressed_singleton_expands] at represents
  have leaves := congrArg (fun result : Commit.Digest × List Commit.Path => result.2.map (·.leaf))
    (Option.some.inj represents)
  have same : ([0, live] : List K) = [leading, live] := by simpa only [List.map_cons, List.map_nil, List.cons.injEq, and_true] using leaves
  exact nonzero (List.cons.inj same).1.symm

/-- A changed padded leaf digest rejects compressed recovery despite full-occurrence acceptance. -/
theorem prefix_acceptance_gap (leading live : K)
    (different : Commit.hashLeaf [0, live] ≠ Commit.hashLeaf [leading, live]) :
    (OccurrenceBatch.mk [⟨0, [leading, live], []⟩]).accepts 0 2 (Commit.hashLeaf [leading, live]) = true ∧
      Commit.accepts Commit.hash 0 1 2 [0] ⟨[[live]], []⟩ (Commit.hashLeaf [leading, live]) = false := by
  refine ⟨singleton_full_leaf_accepts _, ?_⟩
  rw [compressed_singleton_root]
  exact beq_eq_false_iff_ne.mpr different

/-- A coherent two-level path authenticates every full leaf without a padding restriction. -/
theorem two_level_full_leaf_accepts (leaf : List K) :
    (OccurrenceBatch.mk [⟨0, leaf,
      [Commit.hashLeaf leaf, Commit.compress (Commit.hashLeaf leaf) (Commit.hashLeaf leaf)]⟩]).accepts
      2 leaf.length (Commit.compress
        (Commit.compress (Commit.hashLeaf leaf) (Commit.hashLeaf leaf))
        (Commit.compress (Commit.hashLeaf leaf) (Commit.hashLeaf leaf))) = true := by
  simp [OccurrenceBatch.accepts, Commit.Path.digest, MixedMerkleTree.climb_cons,
    MixedMerkleTree.climb_nil, MixedMerkleTree.inject, MixedMerkleTree.pairUp, Commit.leafWith_hash_apply,
    Commit.pairWith_hash_apply]

end LeanVmSecurity.Recursion.GuestReader
