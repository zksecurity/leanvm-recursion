/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Commit.Merkle
meta import Mathlib.Tactic.DSimpPercent
/-! Shared-sibling reconstruction with a certified scalar sponge throughout each hash. -/

set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
@[expose] public section
namespace LeanVmSecurity.Commit.Scalar
open LeanVmSecurity.Field
/-- Retain scalar lanes on addressable arrays; oversized mathematical arrays use total absorption. -/
def hashBytes (bytes : ByteArray) : ByteArray :=
  if h : bytes.size < USize.size then CompStark.Keccak.keccak256 bytes h
  else LeanVmSecurity.Keccak.hashNative bytes
/-- Addressable hashing and the total mathematical hash have identical digest bytes. -/
theorem hashBytes_eq (bytes : ByteArray) : hashBytes bytes = VCVio.Algorithms.Keccak.keccak256 bytes := by
  unfold hashBytes
  split_ifs with sized
  · exact CompStark.Keccak.keccak256_eq bytes sized
  · rw [LeanVmSecurity.Keccak.hash_native]
/-- Return the fixed-width scalar sponge digest without rebuilding a lane array per block. -/
def hash (bytes : ByteArray) : Digest :=
  ⟨(hashBytes bytes).data, by rw [hashBytes_eq]; exact VCVio.Algorithms.Keccak.squeeze_size _ _⟩
/-- Scalar hashing preserves the complete canonical digest. -/
theorem hash_eq (bytes : ByteArray) : hash bytes = Commit.hash bytes := by
  apply Vector.ext
  intro i hi
  simp only [hash, Commit.hash, hashBytes_eq]
/-- Hash the complete opened leaf image with scalar sponge lanes. -/
def hashLeaf (xs : List K) : Digest := hash (leafBytes xs)
/-- Leaf hashing preserves every byte of every supplied leaf. -/
@[csimp] theorem hashLeaf_code : Commit.hashLeaf = hashLeaf := by
  funext xs
  exact (hash_eq _).symm
/-- Hash a binary node's canonical ordered concatenation with scalar sponge lanes. -/
def compress (left right : Digest) : Digest := hash ⟨left.toArray ++ right.toArray⟩
/-- Scalar node hashing preserves the ordered binary-tree digest. -/
@[csimp] theorem compress_code : Commit.compress = compress := by
  funext left right
  exact (hash_eq _).symm
/-- Expand one shared-sibling level with scalar node hashing. -/
def expandLevelScalar : ℕ → List (ℕ × Digest) → List Digest →
    Option (List (ℕ × Digest) × List (ℕ × Digest) × List Digest)
  | _, [], hints => some ([], [], hints)
  | 0, _ :: _, _ => none
  | fuel + 1, (i, x) :: rest, hints => do
      match rest with
      | (j, y) :: tail =>
        if i % 2 = 0 ∧ j = i + 1 then
          let (parents, siblings, unused) ← expandLevelScalar fuel tail hints
          pure ((i / 2, compress x y) :: parents, (i, y) :: (j, x) :: siblings, unused)
        else
          let sibling ← hints.head?
          let (parents, siblings, unused) ← expandLevelScalar fuel rest hints.tail
          pure ((i / 2, MixedMerkleTree.pairUp compress i x sibling) :: parents,
            (i, sibling) :: siblings, unused)
      | [] =>
        let sibling ← hints.head?
        pure ([(i / 2, MixedMerkleTree.pairUp compress i x sibling)], [(i, sibling)], hints.tail)

/-- Scalar expansion retains every parent, sibling and unused hint, including failures. -/
theorem expandLevelScalar_eq (fuel : Nat) (nodes : List (Nat × Digest)) (hints : List Digest) :
    expandLevelScalar fuel nodes hints = expandLevel fuel nodes hints := by
  induction fuel generalizing nodes hints with
  | zero => cases nodes <;> rfl
  | succ fuel ih =>
    cases nodes with
    | nil => rfl
    | cons head rest =>
      rcases head with ⟨i, x⟩
      cases rest with
      | nil => simp only [expandLevelScalar.eq_4, expandLevel.eq_4, compress_code]
      | cons next tail =>
        rcases next with ⟨j, y⟩
        simp only [expandLevelScalar.eq_3, expandLevel.eq_3, ih, compress_code]
/-- Compile level expansion with scalar hashing and its exact branch behavior. -/
@[csimp] theorem expandLevel_code : expandLevel = expandLevelScalar := by
  funext fuel nodes hints
  exact (expandLevelScalar_eq fuel nodes hints).symm
/-- Expand successive shared-sibling levels with scalar node hashing. -/
def expandLevelsScalar : ℕ → ℕ → List (ℕ × Digest) → List Path → List Digest →
    Option (List (ℕ × Digest) × List Path × List Digest)
  | 0, _, nodes, paths, hints => some (nodes, paths, hints)
  | remaining + 1, level, nodes, paths, hints => do
      let (parents, siblings, unused) ← expandLevel nodes.length nodes hints
      let paths ← paths.mapM fun p ↦ do
        let sibling ← siblings.lookup (p.index >>> level)
        pure { p with siblings := p.siblings ++ [sibling] }
      expandLevelsScalar remaining (level + 1) parents paths unused

/-- Scalar multi-level expansion preserves all paths and failures. -/
theorem expandLevelsScalar_eq (remaining level : Nat) (nodes : List (Nat × Digest))
    (paths : List Path) (hints : List Digest) :
    expandLevelsScalar remaining level nodes paths hints = expandLevels remaining level nodes paths hints := by
  induction remaining generalizing level nodes paths hints with
  | zero => rfl
  | succ remaining ih => simp only [expandLevelsScalar.eq_2, expandLevels.eq_2, ih]
/-- Compile recursive Merkle expansion through the equal scalar level checker. -/
@[csimp] theorem expandLevels_code : expandLevels = expandLevelsScalar := by
  funext remaining level nodes paths hints
  exact (expandLevelsScalar_eq remaining level nodes paths hints).symm
/-- Check shape and expand a pruned opening with scalar leaf and node hashes. -/
def expandScalar (height rowWords leafWords : Nat) (queries : List Nat) (batch : Pruned) :
    Option (Digest × List Path) :=
  dsimp% only [Commit.expand] (Commit.expand height rowWords leafWords queries batch)
/-- The scalar batch checker preserves every accepted and rejected opening. -/
@[csimp] theorem expand_code : Commit.expand = expandScalar := by
  funext height rowWords leafWords queries batch
  rfl
end LeanVmSecurity.Commit.Scalar
