/-
  Recursion.ErasureTree.DigestCost

  The price of a statement's digest under the seed.
-/

module

public import Recursion.ErasureTree.Digest
public import Recursion.ErasureTree.KeyedCost

/-!
# The price of a statement's digest under the seed

* `countBytesC_cost`: a node count's bytes, the power of `g` by squaring at the count modulo the
  order of `g`;
* `saltedStatementBytesC_cost`: the bytes the digest hashes, the claim lists' keyed digests from
  the key's state among them;
* **`saltedDigestOfC_cost`**: a statement of `nx + ns ≤ N` claims and `m ≤ M` deferred cells with a
  node count below `2^64`, within `statementDigestBudget N M`.
-/

namespace Recursion.ErasureTree

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Cost.Library LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Node
open Recursion.TreeProgram

public section

variable (P : MachineProgram)

/-- A digest's bytes, inlined in `saltedStatementBytes` (`map` of `wordBytes`, then `flatten`). -/
theorem saltedDigestPart_cost (hP : Includes P saltedStatementBytesC.costDeps) (d : Digest) :
    3 * d.toArray.size + machineCost P Auto.List.map.c30.costIdx
        [.closure statementBytesC.lam0.costIdx [], encodeValue d.toList] +
      machineCost P Auto.List.flatten.c159.costIdx [encodeValue (d.toList.map wordBytes)] ≤ 1814 := by
  have h1 := map_cost P (by includes) _ (.closure statementBytesC.lam0.costIdx [])
    (fun a ↦ RunsApp.of_spec (statementBytesC.lam0.costSpec P (by includes) a)) 337 d.toList
    (fun w _ ↦ by
      rw [appCost_fn, List.nil_append, statementBytesC.lam0.costEq P (by includes), List.length_nil]
      have := wordBytes_cost P (by includes) w
      omega)
  have h2 := flatten_map_cost P (by includes) 8 wordBytes d.toList
    (fun w _ ↦ (Bounds.wordBytes_length w).le)
  simp only [Vector.length_toList, Vector.size_toArray] at h1 h2 ⊢
  omega

/-- **A node count's bytes**: the count's limbs and `5450`. -/
theorem countBytesC_cost (hP : Includes P countBytesC.costDeps) (n : ℕ) :
    machineCost P countBytesC.costIdx [encodeValue n] ≤ limbCount n + 5450 := by
  rw [countBytesC.costEq P hP]
  have h1 := powSq_cost P (by includes) Parameters.g (n % 18446744073709551615)
    (by have := Nat.mod_lt n (show 0 < 18446744073709551615 by norm_num); omega)
  have h2 : Nat.log2 (n % 18446744073709551615) < 64 := by
    have hlt := Nat.mod_lt n (show 0 < 18446744073709551615 by norm_num)
    rcases Nat.eq_zero_or_pos (n % 18446744073709551615) with h0 | h0
    · rw [h0]
      decide
    · exact (Nat.log2_lt (by omega)).2 (by omega)
  have h3 := wordBytes_cost P (by includes)
    (LeanVM.Cost.Rewrite.powSq Parameters.g (n % 18446744073709551615)).lane
  have h4 := wordBytes_cost P (by includes) (K.lane 0)
  have h5 := append_cost P (by includes)
    (LeanVM.Cost.Rewrite.powSq Parameters.g (n % 18446744073709551615)).toBytes (K.toBytes 0)
  rw [wordBytes_toBytes_length] at h5
  omega

theorem length_countBytes (n : ℕ) : (countBytes n).length = 16 := by
  simp [countBytes, wordBytes_toBytes_length]

/-- **The bytes a statement's digest under the seed hashes**, with the node count `n`. -/
theorem saltedStatementBytesC_cost (hP : Includes P saltedStatementBytesC.costDeps) (seed : Digest)
    (st : KeccakState) (s : NodeStatement) (n : ℕ) :
    machineCost P saltedStatementBytesC.costIdx [encodeValue seed, encodeValue st, encodeValue s,
        encodeValue n] ≤
      (64 * s.claims.xmss.length / 136 + 1) * keccakBlockBudget +
        (64 * s.claims.sphincs.length / 136 + 1) * keccakBlockBudget +
        3201 * (s.claims.xmss.length + s.claims.sphincs.length) +
        2120 * s.deferredClaim.cells.length +
        limbCount n + 19399 := by
  rw [saltedStatementBytesC.costEq P hP]
  have d1 := saltedDigestPart_cost P hP seed
  have d2 := saltedDigestPart_cost P hP (keyedDigest st (xmssListBytes s.claims.xmss))
  have d3 := saltedDigestPart_cost P hP (keyedDigest st (sphincsListBytes s.claims.sphincs))
  have d4 := saltedDigestPart_cost P hP s.claims.daDigest
  have hx := xmssListBytes_cost P (by includes) s.claims.xmss
  have hs := sphincsListBytes_cost P (by includes) s.claims.sphincs
  have kx := keyedDigestC_cost P (by includes) st (xmssListBytes s.claims.xmss)
  have ks := keyedDigestC_cost P (by includes) st (sphincsListBytes s.claims.sphincs)
  rw [length_xmssListBytes] at kx
  rw [length_sphincsListBytes] at ks
  have hd := deferredBytes_cost P (by includes) s.deferredClaim
  have a1 := append_cost P (by includes) (digestBytes seed)
    (digestBytes (keyedDigest st (xmssListBytes s.claims.xmss)))
  have a2 := append_cost P (by includes)
    (digestBytes seed ++ digestBytes (keyedDigest st (xmssListBytes s.claims.xmss)))
    (digestBytes (keyedDigest st (sphincsListBytes s.claims.sphincs)))
  have a3 := append_cost P (by includes)
    (digestBytes seed ++ digestBytes (keyedDigest st (xmssListBytes s.claims.xmss)) ++
      digestBytes (keyedDigest st (sphincsListBytes s.claims.sphincs)))
    (digestBytes s.claims.daDigest)
  have a4 := append_cost P (by includes)
    (digestBytes seed ++ digestBytes (keyedDigest st (xmssListBytes s.claims.xmss)) ++
      digestBytes (keyedDigest st (sphincsListBytes s.claims.sphincs)) ++
      digestBytes s.claims.daDigest)
    (deferredBytes s.deferredClaim)
  have a5 := append_cost P (by includes)
    (digestBytes seed ++ digestBytes (keyedDigest st (xmssListBytes s.claims.xmss)) ++
      digestBytes (keyedDigest st (sphincsListBytes s.claims.sphincs)) ++
      digestBytes s.claims.daDigest ++ deferredBytes s.deferredClaim)
    (countBytes n)
  have hc := countBytesC_cost P (by includes) n
  have hdl := length_deferredBytes_le s.deferredClaim
  simp only [List.length_append, length_digestBytes] at a1 a2 a3 a4 a5
  omega

theorem length_saltedStatementBytes_le (seed : Digest) (st : KeccakState) (s : NodeStatement)
    (n : ℕ) :
    (saltedStatementBytes seed st s n).length ≤ 24 * s.deferredClaim.cells.length + 168 := by
  have := length_deferredBytes_le s.deferredClaim
  simp only [saltedStatementBytes, List.length_append, length_digestBytes, length_countBytes]
  omega

/-- **A statement's digest under the seed** with a node count below `2^64`, a statement of
`nx + ns ≤ N` claims and `m ≤ M` deferred cells: within `statementDigestBudget N M`. -/
theorem saltedDigestOfC_cost (hP : Includes P saltedDigestOfC.costDeps) (seed : Digest)
    (st : KeccakState) (s : NodeStatement) {n N M : ℕ} (hn : n < 2 ^ 64)
    (hN : s.claims.xmss.length + s.claims.sphincs.length ≤ N)
    (hM : s.deferredClaim.cells.length ≤ M) :
    machineCost P saltedDigestOfC.costIdx [encodeValue seed, encodeValue st, encodeValue s,
        encodeValue n] ≤
      statementDigestBudget N M := by
  rw [saltedDigestOfC.costEq P hP]
  have h1 := saltedStatementBytesC_cost P (by includes) seed st s n
  have h2 := keccakBytes_cost P (by includes) (saltedStatementBytes seed st s n)
  have hl := length_saltedStatementBytes_le seed st s n
  have hn1 : limbCount n = 1 := limbs_of_lt hn
  have d1 := div_add_div_le (64 * s.claims.xmss.length) (64 * s.claims.sphincs.length)
  have d2 : (64 * s.claims.xmss.length + 64 * s.claims.sphincs.length) / 136 ≤ 64 * N / 136 :=
    Nat.div_le_div_right (by omega)
  have d3 : (saltedStatementBytes seed st s n).length / 136 ≤ (24 * M + 168) / 136 :=
    Nat.div_le_div_right (by omega)
  have e : (64 * N / 136 + (24 * M + 168) / 136 + 3) * keccakBlockBudget =
      (64 * N / 136) * keccakBlockBudget + ((24 * M + 168) / 136) * keccakBlockBudget +
        3 * keccakBlockBudget := by ring
  have m1 := Nat.mul_le_mul_right keccakBlockBudget d3
  have m2 := Nat.mul_le_mul_right keccakBlockBudget (d1.trans d2)
  have e1 : (64 * s.claims.xmss.length / 136 + 1) * keccakBlockBudget +
      (64 * s.claims.sphincs.length / 136 + 1) * keccakBlockBudget =
        (64 * s.claims.xmss.length / 136 + 64 * s.claims.sphincs.length / 136) * keccakBlockBudget +
          2 * keccakBlockBudget := by ring
  have e2 : ((saltedStatementBytes seed st s n).length / 136 + 1) * keccakBlockBudget =
      ((saltedStatementBytes seed st s n).length / 136) * keccakBlockBudget +
        keccakBlockBudget := by
    ring
  unfold statementDigestBudget
  rw [e]
  omega

end

end Recursion.ErasureTree
