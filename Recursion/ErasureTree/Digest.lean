/-
  Recursion.ErasureTree.Digest

  A statement's digest under the seed, compiled.
-/

module

public import Recursion.ErasureTree.Table

/-!
# A statement's digest under the seed, compiled

`saltedDigestOf seed st s`: Keccak-256 by blocks (`keccakBytes`) of the seed's bytes, the keyed
digests of the two claim lists from the key's state `st` (`keyedDigest`), the DA digest and the
padded deferred cells. At the key's state of `seed` it is the statement's digest under `seed`
(`saltedDigestOf_eq`).
-/

namespace Recursion.ErasureTree

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Node Recursion.TreeProgram Recursion.Salted

public section

/-- **The bytes a statement's digest under the seed hashes**: the seed, the keyed digests of the
claim lists from the key's state `st`, the DA digest, the padded deferred cells. -/
@[expose] def saltedStatementBytes (seed : Digest) (st : KeccakState) (s : NodeStatement) :
    List UInt8 :=
  digestBytes seed ++ digestBytes (keyedDigest st (xmssListBytes s.claims.xmss)) ++
    digestBytes (keyedDigest st (sphincsListBytes s.claims.sphincs)) ++
    digestBytes s.claims.daDigest ++ deferredBytes s.deferredClaim

/-- **A statement's digest under the seed**, by blocks, the claim lists' digests from the key's
state `st`. -/
@[expose] def saltedDigestOf (seed : Digest) (st : KeccakState) (s : NodeStatement) : Digest :=
  keccakBytes (saltedStatementBytes seed st s)

theorem saltedStatementBytes_eq (seed : Digest) (s : NodeStatement) :
    saltedStatementBytes seed (keyState seed) s = saltedStatementPreimage seed s := by
  unfold saltedStatementBytes saltedStatementPreimage statementPreimageFrom
  rw [keyedDigest_eq, keyedDigest_eq, xmssListBytes_eq, sphincsListBytes_eq, deferredBytes_eq]

/-- **At the key's state, the digest is the statement's digest under the seed.** -/
theorem saltedDigestOf_eq (seed : Digest) (s : NodeStatement) :
    saltedDigestOf seed (keyState seed) s = saltedStatementDigest seed s := by
  rw [saltedDigestOf, saltedStatementBytes_eq, keccakBytes_eq, saltedStatementDigest]

cost_compile saltedStatementBytesC := saltedStatementBytes
cost_compile saltedDigestOfC := saltedDigestOf

end

end Recursion.ErasureTree
