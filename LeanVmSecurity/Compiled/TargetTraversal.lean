/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Compiled.TargetExtraction

/-! Breadth-first exact target traversal for noninjecting commitment trees. -/

set_option autoImplicit false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
@[expose] public section
namespace LeanVmSecurity.Compiled
open LeanVmSecurity.Field MixedMerkleTree.Knowledge
/-- Materialize one binary level, sharing each parent prediction between both children. -/
def targetLevel (predict : Commit.Digest → Op (List K) Commit.Digest) (cap : List Commit.Digest) :
    (depth : Nat) → Vector Commit.Digest (2 ^ depth)
  | 0 => #v[cap.getD 0 (Commit.hashLeaf [])]
  | depth + 1 =>
    let parents := (targetLevel predict cap depth).map fun digest =>
      opChildren (Commit.hashLeaf []) (predict digest)
    Vector.ofFn fun i =>
      let pair := parents[i.val / 2]'(by have := i.isLt; simp only [pow_succ] at this; omega)
      if i.val % 2 != 0 then pair.2 else pair.1
/-- Every level entry is the original exact ancestor target. -/
theorem targetLevel_get (predict : Commit.Digest → Op (List K) Commit.Digest)
    (cap : List Commit.Digest) (depth : Nat) (i : Fin (2 ^ depth)) :
    (targetLevel predict cap depth)[i] = targetAt predict cap 0 (fun _ => false) ⟨depth, i.val, .children⟩ := by
  induction depth with
  | zero =>
    have index : i.val = 0 := by have := i.isLt; simp only [pow_zero] at this; omega
    have same : i = ⟨0, by decide⟩ := Fin.ext index
    subst i
    rw [targetLevel.eq_1, targetAt]
    rfl
  | succ depth ih =>
    rw [targetLevel.eq_2, targetAt]
    have bound : i.val / 2 < 2 ^ depth := by
      have := i.isLt
      simp only [pow_succ] at this
      omega
    rw [show Position.parent 0 (fun _ => false) ⟨depth+1, i.val, .children⟩ =
      some (⟨depth, i.val/2, .children⟩, i.val % 2 != 0) from rfl]
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_map]
    have prior := ih ⟨i.val/2, bound⟩
    simp only [Fin.getElem_fin] at prior
    rw [prior]
/-- Leaf and compression positions have the same target in a noninjecting tree. -/
theorem targetAt_leaf_children (predict : Commit.Digest → Op (List K) Commit.Digest)
    (cap : List Commit.Digest) (depth index : Nat) :
    targetAt predict cap 0 (fun _ => false) ⟨depth, index, .leaf⟩ =
      targetAt predict cap 0 (fun _ => false) ⟨depth, index, .children⟩ := by
  rw [targetAt, targetAt]
  rfl
/-- Read every payload from a shared binary level. -/
def targetPayloads (predict : Commit.Digest → Op (List K) Commit.Digest)
    (cap : List Commit.Digest) (height : Nat) : Array (List K) :=
  ((targetLevel predict cap height).map fun digest => opPayload [] (predict digest)).toArray
/-- Shared level traversal preserves every payload and its numeric order. -/
theorem targetPayloads_eq (predict : Commit.Digest → Op (List K) Commit.Digest)
    (cap : List Commit.Digest) (height : Nat) :
    targetPayloads predict cap height = Array.ofFn (fun i : Fin (2 ^ height) =>
      opPayload [] (predict (targetAt predict cap 0 (fun _ => false) ⟨height, i.val, .leaf⟩))) := by
  apply Array.ext
  · simp only [targetPayloads, Vector.size_toArray, Array.size_ofFn]
  · intro i hi hj
    simp only [targetPayloads, Vector.getElem_toArray, Vector.getElem_map, Array.getElem_ofFn]
    have level := targetLevel_get predict cap height ⟨i, by simpa only [Array.size_ofFn] using hj⟩
    simp only [Fin.getElem_fin] at level
    rw [level, targetAt_leaf_children]
end LeanVmSecurity.Compiled
