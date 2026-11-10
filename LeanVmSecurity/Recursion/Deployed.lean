/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.TargetTree
public import LeanVmSecurity.Recursion.Aggregation
public import LeanVmSecurity.Recursion.Guest.Reader

/-! Recursive knowledge soundness of the deployed aggregation guest. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion
open LeanVmSecurity.Field OracleComp
open scoped ENNReal

/-- Target extraction from an accepted typed root of the deployed guest yields a full execution
tree and, at a closed frontier, publication coverage, except with the five game advantages. -/
theorem knowledgeSoundness (correct : GuestCorrect (GuestReader.interface Aggregation.setup))
    {Coins : Type} [SampleableType Coins] (predict : Commit.Digest → Commit.Op)
    (A : Coins → Statement Aggregation.setup × Proof Aggregation.setup) (depth : ℕ) :
    let B := targetAdversary Aggregation.setup (GuestReader.interface Aggregation.setup) predict A depth
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      rootAccepted Aggregation.setup (A c).1 (A c).2 ∧
        ¬ TreeGood Aggregation.setup (GuestReader.interface Aggregation.setup) depth
          (rootNode Aggregation.setup (A c).1 (A c).2).1
          (targetTree Aggregation.setup (GuestReader.interface Aggregation.setup) predict depth
            (rootNode Aggregation.setup (A c).1 (A c).2))] ≤
      Adv.merkleExtract B + Adv.witnessCI B + Adv.queryCI B + Adv.batchCI B +
        Adv.collision (collisionAdversary Aggregation.setup B) :=
  treeSoundness Aggregation.setup (GuestReader.interface Aggregation.setup) correct predict A depth

end LeanVmSecurity.Recursion
