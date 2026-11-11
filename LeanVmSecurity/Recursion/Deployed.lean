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

/-- Extraction reading only the adversary's listed Keccak inputs yields, from an accepted typed root
of the deployed guest, a full execution tree and, at a closed frontier, publication coverage,
except with the four game advantages. -/
theorem knowledgeSoundness (correct : GuestCorrect (GuestReader.interface Aggregation.setup))
    {Coins : Type} [SampleableType Coins]
    (A : Coins → Statement Aggregation.setup × Proof Aggregation.setup × List ByteArray)
    (depth : ℕ) :
    let B := Extraction.adversary Aggregation.setup (GuestReader.interface Aggregation.setup)
      (fun c => listed (A c).2.2) (fun c => ((A c).1, (A c).2.1)) depth
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      rootAccepted Aggregation.setup (A c).1 (A c).2.1 ∧
        ¬ TreeGood Aggregation.setup (GuestReader.interface Aggregation.setup) depth
          (rootNode Aggregation.setup (A c).1 (A c).2.1).1
          (Extraction.extract Aggregation.setup (GuestReader.interface Aggregation.setup)
            (fun c => listed (A c).2.2) (fun c => ((A c).1, (A c).2.1)) depth c)] ≤
      Adv.aware B + Adv.witnessCI B + Adv.batchCI B +
        Adv.collision (collisionAdversary Aggregation.setup B) :=
  Extraction.knowledgeSoundness Aggregation.setup (GuestReader.interface Aggregation.setup) correct
    (fun c => listed (A c).2.2) (fun c => ((A c).1, (A c).2.1)) depth

end LeanVmSecurity.Recursion
