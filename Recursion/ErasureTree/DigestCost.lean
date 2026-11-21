/-
  Recursion.ErasureTree.DigestCost

  The price of a statement's digest under the seed.
-/

module

public import Recursion.ErasureTree.Digest
public import Recursion.ErasureTree.KeyedCost

/-!
# The price of a statement's digest under the seed

* `saltedStatementBytesC_cost`: the bytes the digest hashes, the claim lists' keyed digests from
  the key's state among them;
* **`saltedDigestOfC_cost`**: a statement of `nx + ns ≤ N` claims and `m ≤ M` deferred cells,
  within `statementDigestBudget N M`, the price `RecursionStatement/Cost.lean` gives the unkeyed
  digest.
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

/-- **The bytes a statement's digest under the seed hashes.** -/
theorem saltedStatementBytesC_cost (hP : Includes P saltedStatementBytesC.costDeps) (seed : Digest)
    (st : KeccakState) (s : NodeStatement) :
    machineCost P saltedStatementBytesC.costIdx [encodeValue seed, encodeValue st, encodeValue s] ≤
      (64 * s.claims.xmss.length / 136 + 1) * keccakBlockBudget +
        (64 * s.claims.sphincs.length / 136 + 1) * keccakBlockBudget +
        3201 * (s.claims.xmss.length + s.claims.sphincs.length) + 1856 * s.deferredClaim.cells.length +
        12274 := by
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
  simp only [List.length_append, length_digestBytes] at a1 a2 a3 a4
  omega

theorem length_saltedStatementBytes_le (seed : Digest) (st : KeccakState) (s : NodeStatement) :
    (saltedStatementBytes seed st s).length ≤ 24 * s.deferredClaim.cells.length + 152 := by
  have := length_deferredBytes_le s.deferredClaim
  simp only [saltedStatementBytes, List.length_append, length_digestBytes]
  omega

/-- **A statement's digest under the seed**, a statement of `nx + ns ≤ N` claims and `m ≤ M`
deferred cells: within `statementDigestBudget N M`. -/
theorem saltedDigestOfC_cost (hP : Includes P saltedDigestOfC.costDeps) (seed : Digest)
    (st : KeccakState) (s : NodeStatement) {N M : ℕ}
    (hN : s.claims.xmss.length + s.claims.sphincs.length ≤ N)
    (hM : s.deferredClaim.cells.length ≤ M) :
    machineCost P saltedDigestOfC.costIdx [encodeValue seed, encodeValue st, encodeValue s] ≤
      statementDigestBudget N M := by
  rw [saltedDigestOfC.costEq P hP]
  have h1 := saltedStatementBytesC_cost P (by includes) seed st s
  have h2 := keccakBytes_cost P (by includes) (saltedStatementBytes seed st s)
  have hl := length_saltedStatementBytes_le seed st s
  have d1 := div_add_div_le (64 * s.claims.xmss.length) (64 * s.claims.sphincs.length)
  have d2 : (64 * s.claims.xmss.length + 64 * s.claims.sphincs.length) / 136 ≤ 64 * N / 136 :=
    Nat.div_le_div_right (by omega)
  have d3 : (saltedStatementBytes seed st s).length / 136 ≤ (24 * M + 152) / 136 :=
    Nat.div_le_div_right (by omega)
  have e : (64 * N / 136 + (24 * M + 152) / 136 + 3) * keccakBlockBudget =
      (64 * N / 136) * keccakBlockBudget + ((24 * M + 152) / 136) * keccakBlockBudget +
        3 * keccakBlockBudget := by ring
  have m1 := Nat.mul_le_mul_right keccakBlockBudget d3
  have m2 := Nat.mul_le_mul_right keccakBlockBudget (d1.trans d2)
  have e1 : (64 * s.claims.xmss.length / 136 + 1) * keccakBlockBudget +
      (64 * s.claims.sphincs.length / 136 + 1) * keccakBlockBudget =
        (64 * s.claims.xmss.length / 136 + 64 * s.claims.sphincs.length / 136) * keccakBlockBudget +
          2 * keccakBlockBudget := by ring
  have e2 : ((saltedStatementBytes seed st s).length / 136 + 1) * keccakBlockBudget =
      ((saltedStatementBytes seed st s).length / 136) * keccakBlockBudget + keccakBlockBudget := by
    ring
  unfold statementDigestBudget
  rw [e]
  omega

end

end Recursion.ErasureTree
