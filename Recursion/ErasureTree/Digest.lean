/-
  Recursion.ErasureTree.Digest

  A statement's digest under the seed with a node count, compiled.
-/

module

public import Recursion.ErasureTree.Keyed
public import RecursionStatement.Salted.Tree

/-!
# A statement's digest under the seed, compiled

`countBytes n`: the bytes of the node count `n`, the cell `g^n` by squaring at the exponent reduced
modulo the order `2^64 - 1` of `g`, and a zero cell; it is `nodeCountBytes n` (`countBytes_eq`).

`saltedDigestOf seed st s n`: Keccak-256 by blocks (`keccakBytes`) of the seed's bytes, the keyed
digests of the two claim lists from the key's state `st` (`keyedDigest`), the DA digest, the
padded deferred cells and the count's bytes. At the key's state of `seed` it is the digest under
`seed` of the statement with the count (`saltedDigestOf_eq`).
-/

namespace Recursion.ErasureTree

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Node Recursion.TreeProgram Recursion.Salted

public section

/-- **The bytes of a node count**: the cell `g^n`, by squaring at `n` modulo `2^64 - 1`, the order
of `g`, then a zero cell. -/
@[expose] def countBytes (n : ℕ) : List UInt8 :=
  K.toBytes (LeanVM.Cost.Rewrite.powSq Parameters.g (n % 18446744073709551615)) ++ K.toBytes 0

/-- **The count's bytes are its bytes in the statement's digest.** -/
theorem countBytes_eq (n : ℕ) : countBytes n = nodeCountBytes n := by
  have h : (18446744073709551615 : ℕ) = orderOf Parameters.g := by rw [orderOf_g]; norm_num
  rw [countBytes, nodeCountBytes, LeanVM.Cost.Rewrite.powSq_eq, h, pow_mod_orderOf]

/-- **The bytes a statement's digest under the seed hashes**: the seed, the keyed digests of the
claim lists from the key's state `st`, the DA digest, the padded deferred cells, the node count's
bytes. -/
@[expose] def saltedStatementBytes (seed : Digest) (st : KeccakState) (s : NodeStatement)
    (n : ℕ) : List UInt8 :=
  digestBytes seed ++ digestBytes (keyedDigest st (xmssListBytes s.claims.xmss)) ++
    digestBytes (keyedDigest st (sphincsListBytes s.claims.sphincs)) ++
    digestBytes s.claims.daDigest ++ deferredBytes s.deferredClaim ++ countBytes n

/-- **A statement's digest under the seed** with the node count `n`, by blocks, the claim lists'
digests from the key's state `st`. -/
@[expose] def saltedDigestOf (seed : Digest) (st : KeccakState) (s : NodeStatement) (n : ℕ) :
    Digest :=
  keccakBytes (saltedStatementBytes seed st s n)

theorem saltedStatementBytes_eq (seed : Digest) (s : NodeStatement) (n : ℕ) :
    saltedStatementBytes seed (keyState seed) s n = saltedStatementPreimage seed s n := by
  unfold saltedStatementBytes saltedStatementPreimage statementPreimageFrom
  rw [keyedDigest_eq, keyedDigest_eq, xmssListBytes_eq, sphincsListBytes_eq, deferredBytes_eq,
    countBytes_eq]

/-- **At the key's state, the digest is the statement's digest with the count under the seed.** -/
theorem saltedDigestOf_eq (seed : Digest) (s : NodeStatement) (n : ℕ) :
    saltedDigestOf seed (keyState seed) s n = saltedStatementDigest seed s n := by
  rw [saltedDigestOf, saltedStatementBytes_eq, keccakBytes_eq, saltedStatementDigest]

cost_compile countBytesC := countBytes
cost_compile saltedStatementBytesC := saltedStatementBytes
cost_compile saltedDigestOfC := saltedDigestOf

end

end Recursion.ErasureTree
