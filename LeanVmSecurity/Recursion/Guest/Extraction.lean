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

/-- The application extractor with shared physical guest reads and parallel child tasks. -/
def extractPrepared {Coins : Type}
    (A : Coins → Statement Aggregation.setup × Wire.ProofBytes × List ByteArray) (depth : ℕ)
    (c : Coins) : Option (Extraction Aggregation.setup) :=
  (Wire.Recursive.parseRoot Aggregation.setup (A c).1 (A c).2.1).map fun proof =>
    let root := rootNode Aggregation.setup (A c).1 proof
    let result := targetTreeReadWith Aggregation.setup (GuestReader.readWitness Aggregation.setup)
      (Wire.dictionary (Wire.listedEntries Commit.hash (A c).2.2)) depth root
    ⟨root.1, result.1, ⟨(A c).1.xmss, (A c).1.sphincs, result.2.1, result.2.2⟩⟩

/-- Sharing physical reads preserves the application extraction exactly. -/
@[csimp] theorem extract_code : @extract = @extractPrepared := by
  funext Coins A depth c
  have read : GuestReader.readWitness Aggregation.setup =
      fun witness => (GuestReader.interface Aggregation.setup).read witness.interpret :=
    funext (GuestReader.readWitness_eq Aggregation.setup)
  simp only [extract, extractPrepared, Wire.Recursive.extractTree_target, read]
  cases Wire.Recursive.parseRoot Aggregation.setup (A c).1 (A c).2.1 with
  | none => rfl
  | some proof =>
    simp only [Option.map_some]
    rw [← targetTreeRead, targetTreeRead_eq]
    rfl

end LeanVmSecurity.Application
