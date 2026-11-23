/-
  Recursion.ErasureCost.Marked

  The marked inversion of a Merkle tree through the preimage index, compiled.
-/

module

public import Recursion.ErasureCost.Decoder
public import RecursionStatement.Extractor

/-!
# The marked inversion, compiled

`markedLeaves` (`RecursionStatement/Extractor.lean`) compiled with the lookup as a closure, and
`markedLeavesIn idx`: the marked leaves through an index `idx` of the listed pairs (a sorted map
from a digest's words and a length to what the pairs answer there), whose lookup is leanVM's compiled
`preimageIn`. The word a root commits to is read off the leaves
(`markedWord_eq`).
-/

namespace Recursion.ErasureCost

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Extraction LeanVM.Extraction.Fast
open LeanVM.Protocol LeanVM.Protocol.Compile

public section

attribute [local instance] lexOrd

/-- **The marked leaves through the preimage index** `idx`. -/
@[expose] def markedLeavesIn (idx : SortedMap (List UInt64 × ℕ) Hits) (w h : ℕ) (d : Digest) :
    Array (List K) :=
  markedLeaves (preimageIn idx) w h d

cost_compile markedLeavesC measure fun _ _ h _ ↦ h := markedLeaves
cost_compile markedLeavesInC := markedLeavesIn

end

end Recursion.ErasureCost
