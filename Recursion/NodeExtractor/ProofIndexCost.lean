/-
  Recursion.NodeExtractor.ProofIndexCost

  Correctness and cost bounds for `proofIndex`, `preimageInTwo`, and `backwardTopTwo`.
-/

module

public import Recursion.NodeExtractor.ProofIndexC
public import Recursion.ErasureTree.KeyedCost
public import Recursion.ErasureTree.DigestCost
public import Recursion.ErasureCost.BackwardEq
import all Recursion.ErasureCost.BackwardEq
import all Recursion.ErasureCost.BackwardCost
public import Recursion.Salted.ProofInputs
public import RecursionStatement.Salted.TreeProgram
import all LeanVM.Protocol.Extraction.Fast.Lookup
import all LeanVM.Protocol.Extraction.Fast.SortedMap

/-!
# Correctness and prices of per-proof index and two-index lookup

* `proofPairsFrom_eq_answerPairs`, `proofIndex_getD`, `preimageInTwo_eq`: the per-proof index
  holds the exact hits of `proofInputs`, and `preimageInTwo` merges hits with a list index to
  equal `listIndex` on `L ++ proofInputs seed π` at the Merkle lengths (`64`, `384`, `512`).
* `proofIndexC_cost`: per-proof index construction within `2^36 + openingLimbSum π`.
* `preimageInTwoC_cost`, `markedLeavesTwoC_cost`, `leavesOfRootsTwoC_cost`, `backwardTopTwoC_cost`:
  two-index lookup within `lookupPrice D W + lookupTwoExtra` and backward pass through two indices.
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Cost.Library LeanVM.Cost.Extractor
open LeanVM.Cost.Auto.LeanVM.Extraction.Fast
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Extraction LeanVM.Extraction.Fast
open Recursion.TreeProgram Recursion.ErasureCost Recursion.ErasureTree Recursion.Salted

public section

attribute [local instance] lexOrd

/-! ## Index correctness -/

theorem answerPairs_eq_map (prog : LeanIsaProgram) (seed : Digest) :
    ∀ L : List Bytes, (∀ x ∈ L, x ≠ ivInput prog) →
      answerPairs (keyedAnswers prog seed) L = L.map fun x ↦ (x, keyedHash seed x)
  | [], _ => rfl
  | x :: L, h => by
    have hx : x ≠ ivInput prog := h x List.mem_cons_self
    have hL := answerPairs_eq_map prog seed L fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    show (x, if x = ivInput prog then seed else keyedHash seed x) ::
        answerPairs (keyedAnswers prog seed) L =
      (x, keyedHash seed x) :: L.map fun x ↦ (x, keyedHash seed x)
    simp only [hx, ↓reduceIte, hL]

theorem proofPairsFrom_eq_answerPairs (prog : LeanIsaProgram) (seed : Digest) (π : Proof) :
    proofPairsFrom (keyState seed) π =
      answerPairs (keyedAnswers prog seed) (proofInputs seed π) := by
  rw [proofPairsFrom_eq_map, answerPairs_eq_map prog seed (proofInputs seed π)
    (fun x hx ↦ mem_proofInputs_ne_ivInput prog seed π hx)]

theorem hitsOf_append (ps qs : List (Bytes × Digest)) (k : List UInt64 × ℕ) :
    hitsOf (ps ++ qs) k = (hitsOf ps k).merge (hitsOf qs k) := by
  induction ps with
  | nil => simp [hitsOf]
  | cons p ps ih =>
    simp only [List.cons_append, hitsOf, ih, Hits.merge_assoc]

theorem answerPairs_append (H : Bytes → Option Digest) (L₁ L₂ : List Bytes) :
    answerPairs H (L₁ ++ L₂) = answerPairs H L₁ ++ answerPairs H L₂ := by
  simp [answerPairs, List.filterMap_append]

theorem proofIndex_getD (prog : LeanIsaProgram) (seed : Digest) (π : Proof)
    (k : List UInt64 × ℕ) :
    (proofIndex (keyState seed) π).getD k .none =
      hitsOf (answerPairs (keyedAnswers prog seed) (proofInputs seed π)) k := by
  rw [proofIndex, buildIndex_getD, proofPairsFrom_eq_answerPairs]

/-- **Two-index lookup equals `listIndex` on `L ++ proofInputs seed π`** at the Merkle lengths. -/
theorem preimageInTwo_eq (prog : LeanIsaProgram) (seed : Digest) (L : List Bytes)
    (idx₁ : SortedMap (List UInt64 × ℕ) Hits)
    (hidx : ∀ (d : Digest) (len : ℕ), (len = 64 ∨ len = 384 ∨ len = 512) →
      idx₁.getD (d.toList, len) .none =
        hitsOf (answerPairs (keyedAnswers prog seed) L) (d.toList, len))
    (π : Proof) (d : Digest) (len : ℕ) (hlen : len = 64 ∨ len = 384 ∨ len = 512) :
    preimageInTwo idx₁ (proofIndex (keyState seed) π) d len =
      listIndex (keyedAnswers prog seed) (L ++ proofInputs seed π) d len := by
  rw [preimageInTwo, hidx d len hlen, proofIndex_getD prog seed π, Hits.merge_comm,
    ← hitsOf_append, ← answerPairs_append, listIndex, preimage_eq_hitsOf]
  cases hitsOf (answerPairs (keyedAnswers prog seed) (L ++ proofInputs seed π)) (d.toList, len) <;>
    rfl

/-- **The backward pass through two indices** matches the extractor's backward pass on the words
under `preimageInTwo`. -/
theorem backwardTopTwo_relIdx (μ : ℕ) (hμ : μ ≤ 64)
    (idx₁ idx₂ : SortedMap (List UInt64 × ℕ) Hits) (roots : List (Digest × ℕ × ℕ))
    (levels : List Whir.Level) (lfs : List (List E)) (res : List E) :
    LanesRel (levels.headD ⟨0, 0, 0⟩).fold (μ - (levels.headD ⟨0, 0, 0⟩).fold)
      (backward μ (roots.map fun r ↦
          (r.2.1, r.2.2, markedWord (preimageInTwo idx₁ idx₂) r.1 r.2.1 r.2.2)) 0 0 levels lfs res)
      (backwardTopTwo μ idx₁ idx₂ roots levels lfs res) := by
  have hcs : roots.map (fun r ↦
        (r.2.1, r.2.2, markedWord (preimageInTwo idx₁ idx₂) r.1 r.2.1 r.2.2)) =
      wordsOf (leavesOfRootsTwo idx₁ idx₂ roots) := by
    simp only [wordsOf, leavesOfRootsTwo, List.map_map]
    rfl
  have := backwardM_rel μ hμ (leavesOfRootsTwo idx₁ idx₂ roots) levels 0 0 lfs res
  rw [Nat.zero_add, List.drop_zero] at this
  rw [hcs]
  exact this

/-! ## Shape of `proofIndex` for any `KeccakState` -/

theorem length_climbPairsAcc (st : KeccakState) :
    ∀ (node : Digest) (q : ℕ) (path : List Digest) (acc : List (Bytes × Digest)),
      (climbPairsAcc st node q path acc).length = path.length + acc.length
  | _, _, [], _ => by simp [climbPairsAcc]
  | node, q, s :: ss, acc => by
    simp only [climbPairsAcc, List.length_cons, length_climbPairsAcc st _ (q / 2) ss acc]
    omega

theorem length_openingPairsAcc (st : KeccakState) (o : Opening) (acc : List (Bytes × Digest)) :
    (openingPairsAcc st o acc).length = o.path.length + 1 + acc.length := by
  simp only [openingPairsAcc, List.length_cons, length_climbPairsAcc]
  omega

theorem length_phasePairsAcc_le (st : KeccakState) :
    ∀ (os : List Opening) (acc : List (Bytes × Digest)),
      (∀ o ∈ os, o.path.length ≤ 32) →
      (phasePairsAcc st os acc).length ≤ 33 * os.length + acc.length
  | [], _, _ => by simp [phasePairsAcc]
  | o :: os, acc, h => by
    have h1 := h o List.mem_cons_self
    have h2 := length_phasePairsAcc_le st os acc fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    simp only [phasePairsAcc, length_openingPairsAcc, List.length_cons]
    omega

theorem length_phasesPairsAcc_le (st : KeccakState) :
    ∀ (phs : List (List Opening)) (acc : List (Bytes × Digest)),
      (∀ ph ∈ phs, ph.length ≤ 256 ∧ ∀ o ∈ ph, o.path.length ≤ 32) →
      (phasesPairsAcc st phs acc).length ≤ 8448 * phs.length + acc.length
  | [], _, _ => by simp [phasesPairsAcc]
  | ph :: phs, acc, h => by
    obtain ⟨hl, ho⟩ := h ph List.mem_cons_self
    have h1 := length_phasePairsAcc_le st ph (phasesPairsAcc st phs acc) ho
    have h2 := length_phasesPairsAcc_le st phs acc fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    simp only [phasesPairsAcc, List.length_cons]
    omega

theorem length_proofPairsFrom_le (st : KeccakState) (π : Proof) :
    (proofPairsFrom st π).length ≤ 67584 := by
  unfold proofPairsFrom
  rw [openingShapedFastN_eq]
  split
  · rename_i hs
    simp only [openingShaped, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
    have h := length_phasesPairsAcc_le st π.openings [] fun ph hph ↦
      ⟨(hs.2 ph hph).1, fun o ho ↦ ((hs.2 ph hph).2 o ho).1.2⟩
    simp only [List.length_nil, Nat.add_zero] at h
    have := hs.1
    omega
  · simp

theorem mem_climbPairsAcc_len (st : KeccakState) :
    ∀ (node : Digest) (q : ℕ) (path : List Digest) (acc : List (Bytes × Digest)),
      (∀ p ∈ acc, p.1.length ≤ 512) →
      ∀ p ∈ climbPairsAcc st node q path acc, p.1.length ≤ 512
  | _, _, [], _, ha, _, hp => ha _ hp
  | node, q, s :: ss, acc, ha, p, hp => by
    simp only [climbPairsAcc, List.mem_cons] at hp
    rcases hp with rfl | hp
    · split <;> simp [ErasureTree.length_digestBytes']
    · exact mem_climbPairsAcc_len st _ (q / 2) ss acc ha p hp

theorem mem_openingPairsAcc_len (st : KeccakState) {o : Opening} (hl : o.leaf.length ≤ 64)
    {acc : List (Bytes × Digest)} (ha : ∀ p ∈ acc, p.1.length ≤ 512) :
    ∀ p ∈ openingPairsAcc st o acc, p.1.length ≤ 512 := by
  intro p hp
  simp only [openingPairsAcc, List.mem_cons] at hp
  rcases hp with rfl | hp
  · dsimp only
    have hlen : (o.leaf.flatMap K.toBytes).length = 8 * o.leaf.length := by
      simp [List.length_flatMap, length_K_toBytes', Nat.mul_comm]
    omega
  · exact mem_climbPairsAcc_len st _ o.leafIndex o.path acc ha p hp

theorem mem_phasePairsAcc_len (st : KeccakState) :
    ∀ (os : List Opening) (acc : List (Bytes × Digest)),
      (∀ o ∈ os, o.leaf.length ≤ 64) → (∀ p ∈ acc, p.1.length ≤ 512) →
      ∀ p ∈ phasePairsAcc st os acc, p.1.length ≤ 512
  | [], _, _, ha, _, hp => ha _ hp
  | o :: os, acc, ho, ha, p, hp =>
    mem_openingPairsAcc_len st (ho o List.mem_cons_self)
      (mem_phasePairsAcc_len st os acc (fun x hx ↦ ho x (List.mem_cons_of_mem _ hx)) ha) p hp

theorem mem_phasesPairsAcc_len (st : KeccakState) :
    ∀ (phs : List (List Opening)) (acc : List (Bytes × Digest)),
      (∀ ph ∈ phs, ∀ o ∈ ph, o.leaf.length ≤ 64) → (∀ p ∈ acc, p.1.length ≤ 512) →
      ∀ p ∈ phasesPairsAcc st phs acc, p.1.length ≤ 512
  | [], _, _, ha, _, hp => ha _ hp
  | ph :: phs, acc, hph, ha, p, hp =>
    mem_phasePairsAcc_len st ph _ (hph ph List.mem_cons_self)
      (mem_phasesPairsAcc_len st phs acc (fun x hx ↦ hph x (List.mem_cons_of_mem _ hx)) ha) p hp

theorem mem_proofPairsFrom_len (st : KeccakState) (π : Proof) :
    ∀ p ∈ proofPairsFrom st π, p.1.length ≤ 512 := by
  unfold proofPairsFrom
  rw [openingShapedFastN_eq]
  split
  · rename_i hs
    simp only [openingShaped, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
    exact mem_phasesPairsAcc_len st π.openings []
      (fun ph hph o ho ↦ ((hs.2 ph hph).2 o ho).1.1) (by simp)
  · simp

/-- **The per-proof index has one level** of at most `2^17 − 2` entries. -/
theorem oneLevel_proofIndex (st : KeccakState) (π : Proof) : OneLevel 17 (proofIndex st π) :=
  oneLevel_buildIndex _ (fun p hp ↦ by have := mem_proofPairsFrom_len st π p hp; omega)
    (by have := length_proofPairsFrom_le st π; omega)

/-- Every single-hit byte string stored in `proofIndex st π` has length at most `512`. -/
theorem proofIndex_hit_len (st : KeccakState) (π : Proof) (k : List UInt64 × ℕ) (x : Bytes)
    (h : (proofIndex st π).getD k .none = .one x) : x.length ≤ 512 := by
  rw [proofIndex, buildIndex_getD] at h
  have aux : ∀ ps : List (Bytes × Digest), (∀ p ∈ ps, p.1.length ≤ 512) →
      ∀ y, hitsOf ps k = .one y → y.length ≤ 512 := by
    intro ps
    induction ps with
    | nil => intro _ y hy; simp [hitsOf] at hy
    | cons p ps ih =>
      intro hps y hy
      simp only [hitsOf] at hy
      split at hy
      · cases hrest : hitsOf ps k with
        | none =>
          rw [hrest] at hy
          simp only [Hits.merge, Hits.one.injEq] at hy
          subst hy
          exact hps p List.mem_cons_self
        | one z =>
          rw [hrest] at hy
          simp only [Hits.merge] at hy
          split at hy
          · simp only [Hits.one.injEq] at hy
            subst hy
            exact hps p List.mem_cons_self
          · cases hy
        | many =>
          rw [hrest] at hy
          simp [Hits.merge] at hy
      · simp only [Hits.none_merge] at hy
        exact ih (fun q hq ↦ hps q (List.mem_cons_of_mem _ hq)) y hy
  exact aux _ (mem_proofPairsFrom_len st π) x h

/-! ## Per-proof index cost -/

variable (P : MachineProgram)

theorem openingOkFastNC_cost (hP : Includes P openingOkFastNC.costDeps) (o : Opening) :
    machineCost P openingOkFastNC.costIdx [encodeValue o] ≤ 1600 + limbCount o.leafIndex := by
  rw [openingOkFastNC.costEq P hP]
  have h1 := lengthLe_cost P (by includes) 64 o.leaf (by norm_num)
  have h2 := lengthLe_cost P (by includes) 32 o.path (by norm_num)
  have h3 : limbCount (1 <<< 32) = 1 := by decide
  rw [h3]
  split_ifs <;> omega

theorem openingsOkFastNC_cost (hP : Includes P openingsOkFastNC.costDeps) :
    ∀ os : List Opening,
      machineCost P openingsOkFastNC.costIdx [encodeValue os] ≤
        os.length * 1620 + (os.map fun o ↦ limbCount o.leafIndex).sum + 10
  | [] => by rw [openingsOkFastNC.costEq_nil P hP]; omega
  | o :: os => by
    rw [openingsOkFastNC.costEq_cons P hP]
    have h1 := openingOkFastNC_cost P (by includes) o
    have h2 := openingsOkFastNC_cost hP os
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    split <;> omega

theorem phaseOkFastNC_cost (hP : Includes P phaseOkFastNC.costDeps) (ph : List Opening) :
    machineCost P phaseOkFastNC.costIdx [encodeValue ph] ≤
      420000 + (ph.map fun o ↦ limbCount o.leafIndex).sum := by
  rw [phaseOkFastNC.costEq P hP]
  have h1 := lengthLe_cost P (by includes) 256 ph (by norm_num)
  split
  · rename_i hlen
    rw [lengthLe_eq, decide_eq_true_eq] at hlen
    have h2 := openingsOkFastNC_cost P (by includes) ph
    have h3 : ph.length * 1620 ≤ 256 * 1620 := Nat.mul_le_mul_right _ hlen
    omega
  · omega

theorem phasesOkFastNC_cost (hP : Includes P phasesOkFastNC.costDeps) :
    ∀ phs : List (List Opening),
      machineCost P phasesOkFastNC.costIdx [encodeValue phs] ≤
        phs.length * 420100 +
          (phs.map fun ph ↦ (ph.map fun o ↦ limbCount o.leafIndex).sum).sum + 10
  | [] => by rw [phasesOkFastNC.costEq_nil P hP]; omega
  | ph :: phs => by
    rw [phasesOkFastNC.costEq_cons P hP]
    have h1 := phaseOkFastNC_cost P (by includes) ph
    have h2 := phasesOkFastNC_cost hP phs
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    split <;> omega

theorem openingShapedFastNC_cost (hP : Includes P openingShapedFastNC.costDeps) (π : Proof) :
    machineCost P openingShapedFastNC.costIdx [encodeValue π] ≤
      3400000 + openingLimbSum π := by
  rw [openingShapedFastNC.costEq P hP]
  have h1 := lengthLe_cost P (by includes) 8 π.openings (by norm_num)
  split
  · rename_i hlen
    rw [lengthLe_eq, decide_eq_true_eq] at hlen
    have h2 := phasesOkFastNC_cost P (by includes) π.openings
    have h3 : π.openings.length * 420100 ≤ 8 * 420100 := Nat.mul_le_mul_right _ hlen
    unfold openingLimbSum
    omega
  · omega

theorem digestBytes_costN (hP : Includes P Auto.List.flatten.c159.costDeps)
    (hM : Includes P Auto.List.map.c30.costDeps)
    (hL : Includes P TreeProgram.statementBytesC.lam0.costDeps) (d : Digest) :
    machineCost P Auto.List.map.c30.costIdx [.closure TreeProgram.statementBytesC.lam0.costIdx [],
        encodeValue d.toList] +
      machineCost P Auto.List.flatten.c159.costIdx [encodeValue (d.toList.map wordBytes)] ≤
      1802 := by
  have h1 := map_cost P hM _ (.closure TreeProgram.statementBytesC.lam0.costIdx [])
    (fun a ↦ RunsApp.of_spec (TreeProgram.statementBytesC.lam0.costSpec P hL a)) 337 d.toList
    (fun w _ ↦ by
      rw [appCost_fn, List.nil_append, TreeProgram.statementBytesC.lam0.costEq P hL,
        List.length_nil]
      have := wordBytes_cost P (by includes) w
      omega)
  have h2 := flatten_map_cost P hP 8 wordBytes d.toList
    (fun w _ ↦ (Bounds.wordBytes_length w).le)
  simp only [Vector.length_toList] at h1 h2
  omega

theorem climbPairsAccC_cost (hP : Includes P climbPairsAccC.costDeps) (st : KeccakState) :
    ∀ (node : Digest) (q : ℕ) (path : List Digest) (acc : List (Bytes × Digest)), q < 2 ^ 64 →
      machineCost P climbPairsAccC.costIdx
          [encodeValue st, encodeValue node, encodeValue q, encodeValue path, encodeValue acc] ≤
        path.length * (keccakBlockBudget + 5000) + 10
  | _, _, [], _, _ => by rw [climbPairsAccC.costEq_nil P hP]; omega
  | node, q, s :: ss, acc, hq => by
    rw [climbPairsAccC.costEq_cons P hP, limbs_of_lt hq, limbs_of_lt (by omega : q % 2 < 2 ^ 64)]
    have d1 := digestBytes_costN P (by includes) (by includes) (by includes) node
    have d2 := digestBytes_costN P (by includes) (by includes) (by includes) s
    have a1 := append_cost P (by includes) (digestBytes node) (digestBytes s)
    have a2 := append_cost P (by includes) (digestBytes s) (digestBytes node)
    rw [ErasureTree.length_digestBytes'] at a1 a2
    have hk : ∀ inp : Bytes, inp.length = 64 →
        machineCost P keyedDigestC.costIdx [encodeValue st, encodeValue inp] ≤
          keccakBlockBudget + 38 := by
      intro inp hlen
      have := keyedDigestC_cost P (by includes) st inp
      rw [hlen] at this
      omega
    have hk1 := hk _ (by simp [ErasureTree.length_digestBytes'] :
      (digestBytes node ++ digestBytes s).length = 64)
    have hk2 := hk _ (by simp [ErasureTree.length_digestBytes'] :
      (digestBytes s ++ digestBytes node).length = 64)
    simp only [List.length_cons, Vector.size_toArray]
    have e : (ss.length + 1) * (keccakBlockBudget + 5000) =
        ss.length * (keccakBlockBudget + 5000) + (keccakBlockBudget + 5000) := by ring
    split
    · have ih := climbPairsAccC_cost hP st (keyedDigest st (digestBytes node ++ digestBytes s))
        (q / 2) ss acc (by omega)
      omega
    · have ih := climbPairsAccC_cost hP st (keyedDigest st (digestBytes s ++ digestBytes node))
        (q / 2) ss acc (by omega)
      omega

theorem openingPairsAccC_cost (hP : Includes P openingPairsAccC.costDeps) (st : KeccakState)
    (o : Opening) (acc : List (Bytes × Digest)) (hl : o.leaf.length ≤ 64) (hp : o.path.length ≤ 32)
    (hq : o.leafIndex < 2 ^ 64) :
    machineCost P openingPairsAccC.costIdx [encodeValue st, encodeValue o, encodeValue acc] ≤
      36 * keccakBlockBudget + 250000 := by
  rw [openingPairsAccC.costEq P hP]
  have hm := map_cost P (by includes) _ (.closure openOneSC.lam1.costIdx [])
    (fun k ↦ RunsApp.of_spec (openOneSC.lam1.costSpec P (by includes) k)) 361 o.leaf
    (fun k _ ↦ by
      rw [appCost_fn, List.nil_append, List.length_nil, openOneSC.lam1.costEq P (by includes)]
      have := wordBytes_cost P (by includes) k.lane
      omega)
  have hf := flatten_map_cost P (by includes) 8 K.toBytes o.leaf
    (fun k _ ↦ by simp [K.toBytes])
  have hlen : (o.leaf.flatMap K.toBytes).length = 8 * o.leaf.length := by
    simp [List.length_flatMap, length_K_toBytes', Nat.mul_comm]
  have hkd := keyedDigestC_cost P (by includes) st (o.leaf.flatMap K.toBytes)
  have hblk : (o.leaf.flatMap K.toBytes).length / 136 + 1 ≤ 4 := by omega
  have hkd' : machineCost P keyedDigestC.costIdx
      [encodeValue st, encodeValue (o.leaf.flatMap K.toBytes)] ≤ 4 * keccakBlockBudget + 38 := by
    have := Nat.mul_le_mul_right keccakBlockBudget hblk
    omega
  have hc := climbPairsAccC_cost P (by includes) st
    (keyedDigest st (o.leaf.flatMap K.toBytes)) o.leafIndex o.path acc hq
  have hc' : o.path.length * (keccakBlockBudget + 5000) ≤ 32 * (keccakBlockBudget + 5000) :=
    Nat.mul_le_mul_right _ hp
  have he : 32 * (keccakBlockBudget + 5000) = 32 * keccakBlockBudget + 160000 := by ring
  clear hkd hblk
  generalize keccakBlockBudget = KB at hkd' hc hc' he ⊢
  omega

theorem phasePairsAccC_cost (hP : Includes P phasePairsAccC.costDeps) (st : KeccakState) :
    ∀ (os : List Opening) (acc : List (Bytes × Digest)),
      (∀ o ∈ os, o.leaf.length ≤ 64 ∧ o.path.length ≤ 32 ∧ o.leafIndex < 2 ^ 64) →
      machineCost P phasePairsAccC.costIdx [encodeValue st, encodeValue os, encodeValue acc] ≤
        os.length * (36 * keccakBlockBudget + 250100) + 10
  | [], _, _ => by rw [phasePairsAccC.costEq_nil P hP]; omega
  | o :: os, acc, ho => by
    rw [phasePairsAccC.costEq_cons P hP]
    obtain ⟨h1, h2, h3⟩ := ho o List.mem_cons_self
    have hc1 := openingPairsAccC_cost P (by includes) st o (phasePairsAcc st os acc) h1 h2 h3
    have hc2 := phasePairsAccC_cost hP st os acc fun x hx ↦ ho x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons]
    generalize keccakBlockBudget = KB at hc1 hc2 ⊢
    have e : (os.length + 1) * (36 * KB + 250100) =
        os.length * (36 * KB + 250100) + (36 * KB + 250100) := by ring
    omega

theorem phasesPairsAccC_cost (hP : Includes P phasesPairsAccC.costDeps) (st : KeccakState) :
    ∀ (phs : List (List Opening)) (acc : List (Bytes × Digest)),
      (∀ ph ∈ phs, ph.length ≤ 256 ∧
        ∀ o ∈ ph, o.leaf.length ≤ 64 ∧ o.path.length ≤ 32 ∧ o.leafIndex < 2 ^ 64) →
      machineCost P phasesPairsAccC.costIdx [encodeValue st, encodeValue phs, encodeValue acc] ≤
        phs.length * (256 * (36 * keccakBlockBudget + 250100) + 100) + 10
  | [], _, _ => by rw [phasesPairsAccC.costEq_nil P hP]; omega
  | ph :: phs, acc, hph => by
    rw [phasesPairsAccC.costEq_cons P hP]
    obtain ⟨hl, ho⟩ := hph ph List.mem_cons_self
    have hc1 := phasePairsAccC_cost P (by includes) st ph (phasesPairsAcc st phs acc) ho
    have hc1' : ph.length * (36 * keccakBlockBudget + 250100) ≤
        256 * (36 * keccakBlockBudget + 250100) := Nat.mul_le_mul_right _ hl
    have hc1'' : machineCost P phasePairsAccC.costIdx
        [encodeValue st, encodeValue ph, encodeValue (phasesPairsAcc st phs acc)] ≤
        256 * (36 * keccakBlockBudget + 250100) + 10 :=
      hc1.trans (Nat.add_le_add_right hc1' 10)
    clear hc1 hc1'
    have hc2 := phasesPairsAccC_cost hP st phs acc fun x hx ↦ hph x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    set M := 256 * (36 * keccakBlockBudget + 250100)
    set K := phs.length * (M + 100)
    clear_value M K
    omega

theorem proofPairsFromC_cost (hP : Includes P proofPairsFromC.costDeps) (st : KeccakState)
    (π : Proof) :
    machineCost P proofPairsFromC.costIdx [encodeValue st, encodeValue π] ≤
      60000000000 + openingLimbSum π := by
  rw [proofPairsFromC.costEq P hP]
  have hs := openingShapedFastNC_cost P (by includes) π
  split
  · rename_i hsh
    rw [openingShapedFastN_eq] at hsh
    simp only [openingShaped, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hsh
    have hp := phasesPairsAccC_cost P (by includes) st π.openings [] fun ph hph ↦
      ⟨(hsh.2 ph hph).1, fun o ho ↦
        ⟨((hsh.2 ph hph).2 o ho).1.1, ((hsh.2 ph hph).2 o ho).1.2,
          lt_of_lt_of_le ((hsh.2 ph hph).2 o ho).2 (by norm_num)⟩⟩
    have hp' : π.openings.length * (256 * (36 * keccakBlockBudget + 250100) + 100) ≤
        8 * (256 * (36 * keccakBlockBudget + 250100) + 100) := Nat.mul_le_mul_right _ hsh.1
    have hconst : 8 * (256 * (36 * keccakBlockBudget + 250100) + 100) ≤ 59900000000 := by
      unfold keccakBlockBudget; norm_num
    have hp'' : machineCost P phasesPairsAccC.costIdx
        [encodeValue st, encodeValue π.openings, encodeValue ([] : List (Bytes × Digest))] ≤
        59900000010 :=
      hp.trans (Nat.add_le_add_right (hp'.trans hconst) 10)
    clear hp hp' hconst
    omega
  · omega

/-- **Building the per-proof index**: at most `2^36 + openingLimbSum π`. -/
theorem proofIndexC_cost (hP : Includes P proofIndexC.costDeps) (st : KeccakState) (π : Proof) :
    machineCost P proofIndexC.costIdx [encodeValue st, encodeValue π] ≤
      2 ^ 36 + openingLimbSum π := by
  rw [proofIndexC.costEq P hP]
  have h1 := proofPairsFromC_cost P (by includes) st π
  have hlen := length_proofPairsFrom_le st π
  have h2 := buildIndexC_cost P (by includes) (proofPairsFrom st π) 17 (by omega)
    (mem_proofPairsFrom_len st π)
  have h3 : buildIndexPrice (proofPairsFrom st π).length 17 ≤ buildIndexPrice 67584 17 := by
    unfold buildIndexPrice; gcongr
  have h4 : buildIndexPrice 67584 17 ≤ 2000000000 := by
    unfold buildIndexPrice; norm_num
  have h24 := h2.trans (h3.trans h4)
  omega

/-! ## Two-index lookup and backward pass cost -/

/-- **Extra cost of looking up in the per-proof index and merging hits**: one lookup in a `2^17`
index, plus a byte comparison of at most `512` bytes, plus overhead. -/
@[expose] def lookupTwoExtra : ℕ := lookupPrice 17 1 + 8020

theorem hitsMerge_cost (hP : Includes P hitsMergeC.costDeps)
    (h₁ h₂ : Hits) (hlen : ∀ x, h₁ = .one x → x.length ≤ 512) :
    machineCost P hitsMergeC.costIdx [encodeValue h₁, encodeValue h₂] ≤ 7750 := by
  cases h₁ with
  | none =>
    rw [hitsMergeC.costEq_none P hP]
    cases h₂ <;> simp
  | many =>
    rw [hitsMergeC.costEq_many P hP]
    cases h₂ <;> simp
  | one x =>
    have hx := hlen x rfl
    rw [hitsMergeC.costEq_one P hP]
    cases h₂ with
    | none => simp
    | many => simp
    | one y =>
      have hb := bytesBeq_cost_left P (by includes) x y
      dsimp only
      split_ifs <;> omega

theorem preimageInTwoC_cost (hP : Includes P preimageInTwoC.costDeps)
    (idx₁ : SortedMap (List UInt64 × ℕ) Hits) (D W : ℕ)
    (hW : ∀ x, x ≤ 2 * 2 ^ D → limbCount x ≤ W) (hidx₁ : OneLevel D idx₁)
    (st : KeccakState) (π : Proof) (d : Digest) (len : ℕ) (hlen : len < 2 ^ 64) :
    machineCost P preimageInTwoC.costIdx
        [encodeValue idx₁, encodeValue (proofIndex st π), encodeValue d, encodeValue len] + 60 ≤
      lookupPrice D W + lookupTwoExtra := by
  rw [preimageInTwoC.costEq P hP]
  obtain ⟨hlev1, hsz1, hkeys1⟩ := hidx₁
  have hg1 := getPre_cost P (by includes) idx₁ (2 ^ D) W hW
    (fun l hl ↦ by have := hsz1 l hl; omega) hkeys1 (d.toList, len) ⟨by simp, hlen⟩
  rw [Nat.log2_two_pow] at hg1
  have hlv1 : idx₁.levels.length * (20 + (162 + 9 * W) * (D + 2)) ≤
      1 * (20 + (162 + 9 * W) * (D + 2)) := Nat.mul_le_mul_right _ hlev1
  obtain ⟨hlev2, hsz2, hkeys2⟩ := oneLevel_proofIndex st π
  have hg2 := getPre_cost P (by includes) (proofIndex st π) (2 ^ 17) 1
    (limbs_le_one_of (D := 17) (by norm_num))
    (fun l hl ↦ by have := hsz2 l hl; omega) hkeys2 (d.toList, len) ⟨by simp, hlen⟩
  rw [Nat.log2_two_pow] at hg2
  have hlv2 : (proofIndex st π).levels.length * (20 + (162 + 9 * 1) * (17 + 2)) ≤
      1 * (20 + (162 + 9 * 1) * (17 + 2)) := Nat.mul_le_mul_right _ hlev2
  have hm := hitsMerge_cost P (by includes) ((proofIndex st π).getD (d.toList, len) .none)
    (idx₁.getD (d.toList, len) .none) (fun x hx ↦ proofIndex_hit_len st π (d.toList, len) x hx)
  unfold lookupTwoExtra lookupPrice
  simp only [Vector.size_toArray]
  generalize idx₁.get? (d.toList, len) = o1
  generalize (proofIndex st π).get? (d.toList, len) = o2
  generalize ((proofIndex st π).getD (d.toList, len) .none).merge
    (idx₁.getD (d.toList, len) .none) = m
  cases o1 <;> cases o2 <;> cases m <;> dsimp only <;> omega

theorem markedLeavesTwoC_cost (hP : Includes P markedLeavesTwoC.costDeps)
    (idx₁ : SortedMap (List UInt64 × ℕ) Hits) (D W : ℕ)
    (hW : ∀ x, x ≤ 2 * 2 ^ D → limbCount x ≤ W) (hidx₁ : OneLevel D idx₁)
    (st : KeccakState) (π : Proof) (w h : ℕ) (hw : w < 2 ^ 61) (hh : h < 64) (d : Digest) :
    machineCost P markedLeavesTwoC.costIdx
        [encodeValue idx₁, encodeValue (proofIndex st π), encodeValue w, encodeValue h,
          encodeValue d] + 10 ≤
      markedLeavesPrice (lookupPrice D W + lookupTwoExtra) w h := by
  rw [markedLeavesTwoC.costEq P hP]
  have hB : 10 ≤ lookupTwoExtra := by unfold lookupTwoExtra; omega
  have := markedLeavesC_cost P (by includes) (preimageInTwo idx₁ (proofIndex st π))
    (.closure markedLeavesTwoC.lam0.costIdx [encodeValue idx₁, encodeValue (proofIndex st π)])
    (fun d n ↦ RunsApp.of_spec (markedLeavesTwoC.lam0.costSpec P (by includes) _ _ d n))
    (lookupPrice D W + lookupTwoExtra - 10)
    (fun d n hn ↦ by
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [markedLeavesTwoC.lam0.costEq P (by includes)]
      have := preimageInTwoC_cost P (by includes) idx₁ D W hW hidx₁ st π d n hn
      omega)
    w hw h d hh
  have hp1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have hmul : 2 ^ h * (2 * (lookupPrice D W + lookupTwoExtra - 10) + 453 * w + 30770 + h) + 20 ≤
      2 ^ h * (2 * (lookupPrice D W + lookupTwoExtra) + 453 * w + 30770 + h) := by
    have hdiff : 2 * (lookupPrice D W + lookupTwoExtra - 10) + 20 =
        2 * (lookupPrice D W + lookupTwoExtra) := by omega
    have e1 : 2 ^ h * (2 * (lookupPrice D W + lookupTwoExtra) + 453 * w + 30770 + h) =
        2 ^ h * (2 * (lookupPrice D W + lookupTwoExtra - 10) + 453 * w + 30770 + h) +
          20 * 2 ^ h := by
      rw [← hdiff]; ring
    omega
  unfold markedLeavesPrice
  have e : 2 ^ h * ((lookupPrice D W + lookupTwoExtra - 10 + 30725) +
      (lookupPrice D W + lookupTwoExtra - 10 + 453 * w + 45) + h) =
      2 ^ h * (2 * (lookupPrice D W + lookupTwoExtra - 10) + 453 * w + 30770 + h) := by ring
  omega

theorem leavesOfRootsTwoC_cost (hP : Includes P leavesOfRootsTwoC.costDeps)
    (idx₁ : SortedMap (List UInt64 × ℕ) Hits) (D W : ℕ)
    (hW : ∀ x, x ≤ 2 * 2 ^ D → limbCount x ≤ W) (hidx₁ : OneLevel D idx₁)
    (st : KeccakState) (π : Proof) (roots : List (Digest × ℕ × ℕ))
    (hr : ∀ r ∈ roots, r.2.1 < 64 ∧ r.2.2 < 2 ^ 40) :
    machineCost P leavesOfRootsTwoC.costIdx
        [encodeValue idx₁, encodeValue (proofIndex st π), encodeValue roots] ≤
      inversionsPrice (lookupPrice D W + lookupTwoExtra)
        (roots.map fun r ↦ (r.2.1, r.2.2)) + 2 := by
  rw [leavesOfRootsTwoC.costEq P hP]
  have := map_cost_sum P (by includes) _
    (.closure leavesOfRootsTwoC.lam0.costIdx [encodeValue idx₁, encodeValue (proofIndex st π)])
    (fun r ↦ RunsApp.of_spec (leavesOfRootsTwoC.lam0.costSpec P (by includes) _ _ r))
    (fun r ↦ markedLeavesPrice (lookupPrice D W + lookupTwoExtra) r.2.2 r.2.1 + 23) roots
    (fun r hr' ↦ by
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [leavesOfRootsTwoC.lam0.costEq P (by includes)]
      have := markedLeavesTwoC_cost P (by includes) idx₁ D W hW hidx₁ st π r.2.2 r.2.1
        (by have := (hr r hr').2; omega) (hr r hr').1 r.1
      omega)
  unfold inversionsPrice
  simp only [List.map_map]
  have e : (roots.map fun r ↦
        markedLeavesPrice (lookupPrice D W + lookupTwoExtra) r.2.2 r.2.1 + 23 + 13).sum =
      (roots.map ((fun x ↦ markedLeavesPrice (lookupPrice D W + lookupTwoExtra) x.2 x.1 + 36) ∘
        fun r ↦ (r.2.1, r.2.2))).sum := by
    congr 1
  omega

theorem commitFits_leavesOfRootsTwo (idx₁ idx₂ : SortedMap (List UInt64 × ℕ) Hits)
    {roots : List (Digest × ℕ × ℕ)} (hr : ∀ r ∈ roots, r.2.1 < 64 ∧ r.2.2 < 2 ^ 40) :
    ∀ c ∈ leavesOfRootsTwo idx₁ idx₂ roots, CommitFits c := by
  intro c hc
  obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hc
  exact ⟨(hr r hr').1, (hr r hr').2, length_markedLeaves_getD_le _ _ _ _⟩

/-- **The backward pass from the roots through two indices.** -/
theorem backwardTopTwoC_cost (hP : Includes P backwardTopTwoC.costDeps) (μ : ℕ) (hμ : μ ≤ 64)
    (idx₁ : SortedMap (List UInt64 × ℕ) Hits) (D W : ℕ)
    (hW : ∀ x, x ≤ 2 * 2 ^ D → limbCount x ≤ W) (hidx₁ : OneLevel D idx₁)
    (st : KeccakState) (π : Proof) (roots : List (Digest × ℕ × ℕ))
    (hr : ∀ r ∈ roots, r.2.1 < 64 ∧ r.2.2 < 2 ^ 40)
    (levels : List Whir.Level) (hlev : levels.length ≤ 64) (lfs : List (List E))
    (hF : Fits μ 0 levels lfs) (res : List E) :
    machineCost P backwardTopTwoC.costIdx
        [encodeValue μ, encodeValue idx₁, encodeValue (proofIndex st π), encodeValue roots,
          encodeValue levels, encodeValue lfs, encodeValue res] ≤
      backwardTopPrice μ (lookupPrice D W + lookupTwoExtra)
        (levels.map fun l ↦ (l.fold, l.logInvRate)) (roots.map fun r ↦ (r.2.1, r.2.2))
        res.length + 4 := by
  rw [backwardTopTwoC.costEq P hP]
  have h1 := leavesOfRootsTwoC_cost P (by includes) idx₁ D W hW hidx₁ st π roots hr
  have h2 := backwardMC_cost P (by includes) μ hμ levels 0 0 lfs
    (leavesOfRootsTwo idx₁ (proofIndex st π) roots) res (by omega) hF
    (commitFits_leavesOfRootsTwo _ _ hr)
  have hw : (leavesOfRootsTwo idx₁ (proofIndex st π) roots).map (·.2.1) =
      (roots.map fun r ↦ (r.2.1, r.2.2)).map (·.2) := by
    simp [leavesOfRootsTwo, List.map_map, Function.comp_def]
  rw [hw] at h2
  unfold backwardTopPrice
  omega

end
end Recursion.NodeExtractor
