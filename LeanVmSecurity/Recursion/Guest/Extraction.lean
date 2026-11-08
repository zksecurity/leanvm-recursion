/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.TargetExtraction
public import LeanVmSecurity.Recursion.Guest.Physical

/-! Exact application extraction through the pinned physical-memory guest reader. -/

set_option autoImplicit false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
@[expose] public section
namespace LeanVmSecurity.Application
open LeanVmSecurity.Field LeanVmSecurity.Recursion MixedMerkleTree.Knowledge

/-- The exact target extractor and witness tree for the pinned concrete guest reader. -/
def extractGuestTargetsWithTree (setup : Setup)
    (predict : Commit.Digest → Op (List K) Commit.Digest)
    (fallback : NodeStatement setup × Proof setup) (parseFallback : Proof setup)
    {Coins : Type} (A : Coins → Statement setup × Wire.ProofBytes) (depth : Nat) (c : Coins) :=
  extractTargetsWithTree setup (GuestReader.interface setup) predict fallback parseFallback A depth c

/-- Share physical guest reads, child tasks and signature readout in the concrete extractor. -/
def extractGuestTargetsWithTreePrepared (setup : Setup)
    (predict : Commit.Digest → Op (List K) Commit.Digest)
    (_fallback : NodeStatement setup × Proof setup) (parseFallback : Proof setup)
    {Coins : Type} (A : Coins → Statement setup × Wire.ProofBytes) (depth : Nat) (c : Coins) :=
  let bytecode := setup.bytecode
  let result := targetTreeReadWith setup (GuestReader.readWitness setup bytecode) predict depth
    (rootAdversary setup (Wire.Recursive.parsedAdversary setup parseFallback A) c)
  (result.1, (⟨(A c).1.xmss, (A c).1.sphincs, result.2.1, result.2.2⟩ : Output))

/-- Concrete physical reads preserve the entire application output and extracted tree. -/
@[csimp] theorem extractGuestTargetsWithTree_code :
    @extractGuestTargetsWithTree = @extractGuestTargetsWithTreePrepared := by
  funext setup predict fallback parseFallback Coins A depth c
  rw [extractGuestTargetsWithTree, extractTargetsWithTree_code]
  have read : GuestReader.readWitness setup setup.bytecode =
      fun witness => (GuestReader.interface setup).read witness.interpret :=
    funext (GuestReader.readWitness_eq setup)
  simp only [extractTargetsWithTreePrepared, extractGuestTargetsWithTreePrepared, read, targetTreeRead]

end LeanVmSecurity.Application
