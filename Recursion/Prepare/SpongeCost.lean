/-
  Recursion.Prepare.SpongeCost

  The prices of the preparation's compiled parts.
-/

module

public import Recursion.Prepare.Sponge
public import Recursion.ErasureTree.NormalizeCost
public import Recursion.ErasureTree.DigestCost

/-!
# The prices of the preparation's parts

* `xorBlockArr_cost`: a block's XOR, the block's bytes read from an array: `4867` and the block's
  length;
* `toBlocks_cost`: the blocks of `n` bytes, `6818` a whole block and `11351` for the last;
* `normOf_cost`: the normalization, `250` a unit of the raw output's size;
* `jobsOf_cost`: the hashing's inputs, `24` a unit of the normalized list's size and `3201` a claim;
* `rootBlocksOf_cost`: the root statement's preimage with its node count, and its blocks;
* `preparedOf_cost`: the prepared output, `11` an entry of the accumulator.
-/

namespace Recursion.Prepare

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Cost.Library LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Node
open Recursion.TreeProgram Recursion.ErasureTree

public section

variable (P : MachineProgram)

/-- A lane read from an array byte by byte, lane `i ≤ 16`: at most `163`. -/
theorem laneAt_cost (hP : Includes P Auto.Recursion.Prepare.laneAt.c1187.costDeps)
    (bytes : Array UInt8) (i : ℕ) (hi : i ≤ 16) :
    machineCost P Auto.Recursion.Prepare.laneAt.c1187.costIdx [encodeValue bytes, encodeValue i] ≤
      163 := by
  rw [Auto.Recursion.Prepare.laneAt.c1187.costEq P hP]
  simp only [limbs_of_lt (by omega : 8 * i < 2 ^ 64), limbs_of_lt (by omega : i < 2 ^ 64),
    limbs_of_lt (by omega : 8 * i + 1 < 2 ^ 64), limbs_of_lt (by omega : 8 * i + 2 < 2 ^ 64),
    limbs_of_lt (by omega : 8 * i + 3 < 2 ^ 64), limbs_of_lt (by omega : 8 * i + 4 < 2 ^ 64),
    limbs_of_lt (by omega : 8 * i + 5 < 2 ^ 64), limbs_of_lt (by omega : 8 * i + 6 < 2 ^ 64),
    limbs_of_lt (by omega : 8 * i + 7 < 2 ^ 64), max_self]
  omega

/-- **A block's XOR**, the bytes read from an array: at most `4867` and the block's length. -/
theorem xorBlockArr_cost (hP : Includes P xorBlockArrC.costDeps) (state : KeccakState)
    (block : List UInt8) :
    machineCost P xorBlockArrC.costIdx [encodeValue state, encodeValue block] ≤
      block.length + 4867 := by
  rw [xorBlockArrC.costEq P hP]
  have h := ofFnFrom_cost P (by includes) (n := 25) (by norm_num) _
    (.closure xorBlockArrC.lam0.costIdx [encodeValue state, encodeValue block.toArray])
    (fun a ↦ RunsApp.of_spec (xorBlockArrC.lam0.costSpec P (by includes) state block.toArray a)) 177
    (fun i ↦ by
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [xorBlockArrC.lam0.costEq P (by includes)]
      rw [limbs_of_lt (by omega : i.val < 2 ^ 64)]
      split
      · have := laneAt_cost P (by includes) block.toArray i (by omega)
        omega
      · omega) 0 (by omega)
  rw [ofFnFrom_length]
  omega

/-- **The blocks of `n` bytes**: at most `6818` a whole block and `11351` for the last. -/
theorem toBlocks_cost (hP : Includes P toBlocksC.costDeps) :
    ∀ data : List UInt8, machineCost P toBlocksC.costIdx [encodeValue data] ≤
      data.length / 136 * 6818 + 11351 := by
  intro data
  induction h : data.length using Nat.strong_induction_on generalizing data with
  | _ n ih =>
    rw [toBlocksC.costEq P hP]
    have hl := lengthLe_cost P (by includes) 135 data (by norm_num)
    split
    · next hle =>
      rw [lengthLe_eq, decide_eq_true_eq] at hle
      have hpad := padBlock_cost P (by includes) data (by omega)
      omega
    · next hle =>
      rw [lengthLe_eq, decide_eq_true_eq] at hle
      have ht := take_cost P (by includes) 136 data (by norm_num)
      have hd := drop_cost P (by includes) 136 data (by norm_num)
      have hr := ih (data.drop 136).length (by simp only [List.length_drop]; omega) (data.drop 136) rfl
      rw [List.length_drop, h] at hr
      have hq : (n - 136) / 136 + 1 = n / 136 := by omega
      have e : n / 136 * 6818 = (n - 136) / 136 * 6818 + 6818 := by rw [← hq]; ring
      omega

theorem length_toBlocks : ∀ data : List UInt8, (toBlocks data).length = data.length / 136 + 1 := by
  intro data
  induction h : data.length using Nat.strong_induction_on generalizing data with
  | _ n ih =>
    rw [toBlocks]
    split
    · next hle =>
      rw [lengthLe_eq, decide_eq_true_eq] at hle
      simp only [List.length_singleton]
      omega
    · next hle =>
      rw [lengthLe_eq, decide_eq_true_eq] at hle
      rw [List.length_cons, ih (data.drop 136).length (by simp only [List.length_drop]; omega) _ rfl,
        List.length_drop, h]
      omega

theorem length_of_mem_toBlocks : ∀ (data b : List UInt8), b ∈ toBlocks data → b.length ≤ 136 := by
  intro data
  induction h : data.length using Nat.strong_induction_on generalizing data with
  | _ n ih =>
    intro b hb
    rw [toBlocks] at hb
    split at hb
    · next hle =>
      rw [lengthLe_eq, decide_eq_true_eq] at hle
      simp only [List.mem_singleton] at hb
      subst hb
      simp only [padBlock, List.length_modify, List.length_append, List.length_replicate, rate]
      omega
    · rcases List.mem_cons.1 hb with rfl | hb
      · simp only [List.length_take]; omega
      · exact ih (data.drop 136).length (by simp_all; omega) _ rfl b hb

/-- **The normalization** of a raw output: at most `250` a unit of its size. -/
theorem normOf_cost (hP : Includes P normOfC.costDeps) (r : RawOutput) :
    machineCost P normOfC.costIdx [encodeValue r] ≤ 250 * sz r := by
  rw [normOfC.costEq P hP]
  have h1 := normStatementC_cost P (by includes) r.statement
  have h2 := normProofC_cost P (by includes) r.proof
  have h4 := normListC_cost P (by includes) r.list
  have hr := sz_rawOutput r
  have := one_le_sz r.daRoot
  omega

/-- **The listed inputs the inversions read**: at most `30` a unit of the list's size and `3`. -/
theorem listedInputs_cost (hP : Includes P listedInputsC.costDeps) :
    ∀ L : List Bytes, machineCost P listedInputsC.costIdx [encodeValue L] ≤ 30 * sz L + 3
  | [] => by rw [listedInputsC.costEq_nil P hP]; simp
  | x :: L => by
    rw [listedInputsC.costEq_cons P hP]
    have ih := listedInputs_cost hP L
    have hl := lengthLe_cost_length P (by includes) 512 x (by norm_num)
    have hs := size_bytes x
    rw [sz_cons]
    simp only [sz] at ih ⊢
    split
    · next h512 =>
      rw [lengthLe_eq, decide_eq_true_eq] at h512
      have hlen := length_cost P (by includes) x (by omega)
      have hr := readLength_cost P (by includes) x.length h512
      split <;> omega
    · split <;> omega

/-- A digest's bytes, inlined (`map` of `wordBytes`, then `flatten`): at most `1814`. -/
theorem digestPart_cost (hP : Includes P Auto.List.map.c30.costDeps)
    (hW : Includes P statementBytesC.lam0.costDeps) (hF : Includes P Auto.List.flatten.c159.costDeps)
    (d : Digest) :
    3 * d.toArray.size + machineCost P Auto.List.map.c30.costIdx
        [.closure statementBytesC.lam0.costIdx [], encodeValue d.toList] +
      machineCost P Auto.List.flatten.c159.costIdx [encodeValue (d.toList.map wordBytes)] ≤ 1814 := by
  have h1 := map_cost P hP _ (.closure statementBytesC.lam0.costIdx [])
    (fun a ↦ RunsApp.of_spec (statementBytesC.lam0.costSpec P hW a)) 337 d.toList
    (fun w _ ↦ by
      rw [appCost_fn, List.nil_append, statementBytesC.lam0.costEq P hW, List.length_nil]
      have := wordBytes_cost P (by includes) w
      omega)
  have h2 := flatten_map_cost P hF 8 wordBytes d.toList
    (fun w _ ↦ (Bounds.wordBytes_length w).le)
  simp only [Vector.length_toList, Vector.size_toArray] at h1 h2 ⊢
  omega

/-- **The key's blocks**: at most `6000`. -/
theorem keyBlocks_cost (hP : Includes P keyBlocksC.costDeps) (seed : Digest) :
    machineCost P keyBlocksC.costIdx [encodeValue seed] ≤ 6000 := by
  rw [keyBlocksC.costEq P hP]
  have d := digestPart_cost P (by includes) (by includes) (by includes) seed
  have h3 := replicate_cost P (by includes) (0 : UInt8) 104 (by norm_num)
  have h4 := append_cost P (by includes) (digestBytes seed) (List.replicate 104 (0 : UInt8))
  have h7 := replicate_cost P (by includes) (0 : UInt8) 136 (by norm_num)
  rw [length_digestBytes'] at h4
  omega

theorem length_listedInputs_le : ∀ L : List Bytes, (listedInputs L).length ≤ L.length
  | [] => by simp [listedInputs]
  | x :: L => by
    have := length_listedInputs_le L
    simp only [listedInputs, List.length_cons]
    split <;> (try simp only [List.length_cons]) <;> omega

/-- **The hashing's inputs**: the listed inputs, `30` a unit of the list's size, and the claim
lists' bytes, `3201` a claim. -/
theorem jobsOf_cost (hP : Includes P jobsOfC.costDeps) (n : NormOutput) :
    machineCost P jobsOfC.costIdx [encodeValue n] ≤
      41 * sz n.2.2.1 + 3201 * (n.1.claims.xmss.length + n.1.claims.sphincs.length) + 50 := by
  rw [jobsOfC.costEq P hP]
  have h1 := listedInputs_cost P (by includes) n.2.2.1
  have h2 := xmssListBytes_cost P (by includes) n.1.claims.xmss
  have h3 := sphincsListBytes_cost P (by includes) n.1.claims.sphincs
  have h4 := append_cost P (by includes) (listedInputs n.2.2.1) (claimJobs n.1)
  have h5 := length_listedInputs_le n.2.2.1
  have h6 := length_le_sz n.2.2.1
  omega

theorem rootBytes_length (seed : Digest) (s : NodeStatement) (acc : List (Bytes × Digest)) :
    (digestBytes seed ++ digestBytes (headDigest acc.tail) ++ digestBytes (headDigest acc) ++
      digestBytes s.claims.daDigest ++ deferredBytes s.deferredClaim).length ≤
      24 * s.deferredClaim.cells.length + 152 := by
  have := length_deferredBytes_le s.deferredClaim
  simp only [List.length_append, length_digestBytes']
  omega

theorem rootBytes_length' (seed : Digest) (s : NodeStatement) (k : ℕ)
    (acc : List (Bytes × Digest)) :
    (digestBytes seed ++ digestBytes (headDigest acc.tail) ++ digestBytes (headDigest acc) ++
      digestBytes s.claims.daDigest ++ deferredBytes s.deferredClaim ++ countBytes k).length ≤
      24 * s.deferredClaim.cells.length + 168 := by
  have := rootBytes_length seed s acc
  rw [List.length_append, length_countBytes]
  omega

/-- **The root statement's blocks**: its preimage with its node count, `2120` a deferred cell and
the count's limbs, and its blocks. -/
theorem rootBlocksOf_cost (hP : Includes P rootBlocksOfC.costDeps) (seed : Digest)
    (n : NormOutput) (acc : List (Bytes × Digest)) :
    machineCost P rootBlocksOfC.costIdx [encodeValue seed, encodeValue n, encodeValue acc] ≤
      2120 * n.1.deferredClaim.cells.length +
        (24 * n.1.deferredClaim.cells.length + 168) / 136 * 6818 + limbCount n.2.2.2 + 33500 := by
  rw [rootBlocksOfC.costEq P hP, Auto.Recursion.Prepare.rootBlocks.c1195.costEq P (by includes)]
  have d1 := digestPart_cost P (by includes) (by includes) (by includes) seed
  have d2 := digestPart_cost P (by includes) (by includes) (by includes) (headDigest acc.tail)
  have d3 := digestPart_cost P (by includes) (by includes) (by includes) (headDigest acc)
  have d4 := digestPart_cost P (by includes) (by includes) (by includes) n.1.claims.daDigest
  have hh1 := Auto.Recursion.Prepare.headDigest.c1196.costEq P (by includes) acc.tail
  have hh2 := Auto.Recursion.Prepare.headDigest.c1196.costEq P (by includes) acc
  have hd := deferredBytes_cost P (by includes) n.1.deferredClaim
  have a1 := append_cost P (by includes) (digestBytes seed) (digestBytes (headDigest acc.tail))
  have a2 := append_cost P (by includes) (digestBytes seed ++ digestBytes (headDigest acc.tail))
    (digestBytes (headDigest acc))
  have a3 := append_cost P (by includes) (digestBytes seed ++ digestBytes (headDigest acc.tail) ++
    digestBytes (headDigest acc)) (digestBytes n.1.claims.daDigest)
  have a4 := append_cost P (by includes) (digestBytes seed ++ digestBytes (headDigest acc.tail) ++
    digestBytes (headDigest acc) ++ digestBytes n.1.claims.daDigest) (deferredBytes n.1.deferredClaim)
  have a5 := append_cost P (by includes) (digestBytes seed ++ digestBytes (headDigest acc.tail) ++
    digestBytes (headDigest acc) ++ digestBytes n.1.claims.daDigest ++
      deferredBytes n.1.deferredClaim) (countBytes n.2.2.2)
  have hcb := countBytesC_cost P (by includes) n.2.2.2
  have ht := toBlocks_cost P (by includes) (digestBytes seed ++ digestBytes (headDigest acc.tail) ++
    digestBytes (headDigest acc) ++ digestBytes n.1.claims.daDigest ++
      deferredBytes n.1.deferredClaim ++ countBytes n.2.2.2)
  have hl := rootBytes_length seed n.1 acc
  have hl' := rootBytes_length' seed n.1 n.2.2.2 acc
  have hq : (digestBytes seed ++ digestBytes (headDigest acc.tail) ++ digestBytes (headDigest acc) ++
      digestBytes n.1.claims.daDigest ++ deferredBytes n.1.deferredClaim ++
        countBytes n.2.2.2).length / 136 * 6818 ≤
      (24 * n.1.deferredClaim.cells.length + 168) / 136 * 6818 :=
    Nat.mul_le_mul_right _ (Nat.div_le_div_right hl')
  have hdl := length_deferredBytes_le n.1.deferredClaim
  simp only [List.length_append, length_digestBytes'] at a1 a2 a3 a4 a5
  have hc : (List.casesOn acc 1 fun _ _ ↦ 3 : ℕ) ≤ 3 := by cases acc <;> simp
  have hc1 : (List.casesOn acc.tail 22 fun _ _ ↦ 4 : ℕ) ≤ 22 := by cases acc.tail <;> simp
  have hc2 : (List.casesOn acc 22 fun _ _ ↦ 4 : ℕ) ≤ 22 := by cases acc <;> simp
  omega

theorem revOnto_cost (hP : Includes P revOntoC.costDeps) :
    ∀ l r : List (Bytes × Digest), machineCost P revOntoC.costIdx [encodeValue l, encodeValue r] ≤
      11 * l.length + 3
  | [], r => by rw [revOntoC.costEq_nil P hP]; simp
  | p :: l, r => by
    rw [revOntoC.costEq_cons P hP]
    have := revOnto_cost hP l (p :: r)
    simp only [List.length_cons]
    omega

/-- **The prepared output**: `11` an entry of the accumulator and `80`. -/
theorem preparedOf_cost (hP : Includes P preparedOfC.costDeps) (n : NormOutput)
    (st : KeccakState) (acc : List (Bytes × Digest)) (rootSt : KeccakState) :
    machineCost P preparedOfC.costIdx [encodeValue n, encodeValue st, encodeValue acc,
      encodeValue rootSt] ≤ 11 * acc.length + 80 := by
  rw [preparedOfC.costEq P hP, listedOfC.costEq P (by includes), stateDigestC.costEq P (by includes)]
  rcases acc with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp
  · simp
  · have := revOnto_cost P (by includes) rest []
    simp only [List.length_cons] at this ⊢
    omega

end

end Recursion.Prepare
