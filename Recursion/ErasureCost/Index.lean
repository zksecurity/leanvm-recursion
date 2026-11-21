/-
  Recursion.ErasureCost.Index

  The index of the list of hash inputs, built once, compiled.
-/

module

public import Recursion.ErasureCost.Marked

/-!
# The index of the list, compiled

`listedIndexOf L`: leanVM's preimage index (`preimageIndex`, compiled as `preimageIndexC`) of the
listed inputs of at most `512` bytes with their Keccak-256 digests, computed by the repository's
compiled Keccak-256 (`listedEvaluationsOf`, `Recursion/TreeProgram/Digest.lean`). Its lookup at a
length of at most `512` bytes is the list's index `listIndex keccakAnswers L`
(`Recursion/ErasureCost/IndexCost.lean`).
-/

namespace Recursion.ErasureCost

open LeanVM LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Extraction LeanVM.Extraction.Fast

public section

attribute [local instance] lexOrd

/-- **The index of the list `L`**: the preimage index of its inputs of at most `512` bytes with
their Keccak-256 digests. -/
@[expose] def listedIndexOf (L : List Bytes) : SortedMap (List UInt64 × ℕ) Hits :=
  preimageIndex (TreeProgram.listedEvaluationsOf L)

cost_compile listedIndexOfC := listedIndexOf

end

end Recursion.ErasureCost
