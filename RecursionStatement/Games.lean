/-
  RecursionStatement.Games

  The bytes a DA claim's digest hashes.
-/

module

public import RecursionStatement.Tree
public import RecursionStatement.Doom

/-!
# A DA claim's preimage

`daClaimPreimage`: the bytes a DA claim's digest hashes, the root, the challenge's three limbs and
a zero word.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node

@[expose] public section

/-- The bytes a DA claim's digest hashes: the root, the challenge's three limbs and a zero word. -/
def daClaimPreimage (claim : DaClaim) : Bytes :=
  digestBytes claim.daRoot ++ E.toBytes claim.membershipChallenge ++ List.replicate 8 0

end
end Recursion
