/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.TargetTree

/-! General extraction retains information that a digest-only dictionary cannot express. -/

@[expose] public section
namespace LeanVmSecurityTests.GeneralExtraction
open LeanVmSecurity LeanVmSecurity.Field LeanVmSecurity.Recursion
open MixedMerkleTree.Knowledge

/-- Two executions have the same target but carry different revealed operations. -/
def adversary : NodeAdversary Bool (List K) Commit.Digest := fun coin =>
  (Commit.hashLeaf [], [if coin then .inl [] else .inr (Commit.hashLeaf [], Commit.hashLeaf [])])

/-- A computable extractor can read the actual adversary output on the supplied coins. -/
def revealed : Extractors := fun _ A c => (A c).2.headD (.inl [])

/-- No digest-only dictionary represents this ordinary adversary-dependent extractor. -/
theorem revealed_not_target (predict : Commit.Predict) :
    (revealed : ExtractorMap Bool (List K) Commit.Digest) ≠ Compiled.targetMap predict := by
  intro equal
  have first := congrFun (congrFun (congrFun equal ⟨0, 0, .leaf⟩) adversary) false
  have second := congrFun (congrFun (congrFun equal ⟨0, 0, .leaf⟩) adversary) true
  have impossible := first.trans second.symm
  cases impossible

/-- The dictionary fast path refines the general recursive tree on every adversary and coin. -/
example (setup : Setup) (guest : GuestInterface setup) (predict : Commit.Predict)
    (depth : Nat) {Coins : Type} (A : Coins → NodeStatement setup × Proof setup) (c : Coins) :
    Extraction.tree setup guest (targetExtractors predict) depth A c =
      targetTree setup guest predict depth (A c) :=
  extraction_tree_target setup guest predict depth A c

end LeanVmSecurityTests.GeneralExtraction
