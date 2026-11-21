/-
  Recursion.ErasureTree.KeyedCost

  The index of the list under the keyed hash: what it answers and its price.
-/

module

public import Recursion.ErasureTree.Keyed
public import Recursion.ErasureCost.IndexCost
public import RecursionStatement.Salted.ExtractorCost
import all LeanVM.Protocol.Extraction.Fast.Lookup

/-!
# The index of the list under the keyed hash: its answers and its price

* **`keyedIndexOf_lookup`**: at the guest's IV input and a length of at most `512` bytes the index
  answers as the list's index under the seed's answers, `listIndex (keyedAnswers prog seed) L`; so
  the marked inversion through it, leaves of at most `64` words, is the extractor's
  (`markedLeavesIn_keyedIndexOf`);
* **`keyedIndexOfC_cost`**: `N` listed inputs, `N ≤ 2^D`, within `keyedIndexPrice N D W`;
* `keyedIndexLookup_cost`: a lookup in it, `N + 2 ≤ 2^D`, within `lookupPrice D W`.
-/

namespace Recursion.ErasureTree

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Cost.Extractor LeanVM.Parameters LeanVM.Semantics
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash Recursion.TreeProgram Recursion.ErasureCost Recursion.Salted

public section

attribute [local instance] lexOrd

/-! ## The answers -/

theorem mem_keyedEvaluationsOf {iv : Bytes} {seed : Digest} {st : KeccakState} {L : List Bytes}
    {p : Bytes × Digest} (hp : p ∈ keyedEvaluationsOf iv seed st L) : p.1 ∈ L ∧ p.1.length ≤ 512 := by
  induction L with
  | nil => simp [keyedEvaluationsOf] at hp
  | cons x L ih =>
    rw [keyedEvaluationsOf] at hp
    split at hp
    · next h =>
      rcases List.mem_cons.1 hp with rfl | hp
      · rw [lengthLe_eq, decide_eq_true_eq] at h
        exact ⟨List.mem_cons_self, h⟩
      · exact ⟨List.mem_cons_of_mem _ (ih hp).1, (ih hp).2⟩
    · exact ⟨List.mem_cons_of_mem _ (ih hp).1, (ih hp).2⟩

theorem length_keyedEvaluationsOf_le (iv : Bytes) (seed : Digest) (st : KeccakState)
    (L : List Bytes) : (keyedEvaluationsOf iv seed st L).length ≤ L.length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [keyedEvaluationsOf]
    split <;> simp only [List.length_cons] <;> omega

theorem hitsOf_keyedEvaluationsOf (prog : LeanIsaProgram) (seed : Digest) (L : List Bytes)
    (d : Digest) {len : ℕ} (hlen : len ≤ 512) :
    hitsOf (keyedEvaluationsOf (ivInput prog) seed (keyState seed) L) (d.toList, len) =
      hitsOf (answerPairs (keyedAnswers prog seed) L) (d.toList, len) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have hA : answerPairs (keyedAnswers prog seed) (x :: L) =
        (x, if x = ivInput prog then seed else keyedHash seed x) ::
          answerPairs (keyedAnswers prog seed) L := by
      simp [answerPairs, keyedAnswers]
    rw [keyedEvaluationsOf, hA]
    split
    · rw [hitsOf, hitsOf, ih, keyedDigest_eq]
    · next h =>
      rw [lengthLe_eq, decide_eq_true_eq] at h
      have hk : hitKey (x, if x = ivInput prog then seed else keyedHash seed x) ≠ (d.toList, len) :=
        fun hk ↦ by
          simp only [hitKey, Prod.mk.injEq] at hk
          omega
      simp only [hitsOf, hk, ↓reduceIte, Hits.none_merge, ih]

/-- **The index answers as the list's index under the seed's answers** at every length of at most
`512` bytes. -/
theorem keyedIndexOf_lookup (prog : LeanIsaProgram) (seed : Digest) (L : List Bytes) (d : Digest)
    {len : ℕ} (hlen : len ≤ 512) :
    preimageIn (keyedIndexOf (ivInput prog) seed L) d len =
      listIndex (keyedAnswers prog seed) L d len := by
  rw [keyedIndexOf, preimageIn_preimageIndex, listIndex, preimage_eq_hitsOf, preimage_eq_hitsOf,
    hitsOf_keyedEvaluationsOf prog seed L d hlen]

/-- **The marked inversion through the index under the keyed hash is the extractor's**, leaves of
at most `64` words. -/
theorem markedLeavesIn_keyedIndexOf (prog : LeanIsaProgram) (seed : Digest) (L : List Bytes)
    {w : ℕ} (hw : w ≤ 64) (h : ℕ) (d : Digest) :
    markedLeavesIn (keyedIndexOf (ivInput prog) seed L) w h d =
      markedLeaves (listIndex (keyedAnswers prog seed) L) w h d :=
  markedLeaves_congr (fun d ↦ keyedIndexOf_lookup prog seed L d (by norm_num))
    (fun d ↦ keyedIndexOf_lookup prog seed L d (by omega)) h d

/-! ## The price -/

variable (P : MachineProgram)

/-- Byte strings compared (`List.beq`, `beq.c114`): `15` per byte of the first, `7` at the end. -/
theorem bytesBeq_cost_left (hP : Includes P Auto.List.beq.c114.costDeps) :
    ∀ x y : List UInt8, machineCost P Auto.List.beq.c114.costIdx [encodeValue x, encodeValue y] ≤
      15 * x.length + 7 := by
  intro x
  induction x with
  | nil => intro y; rw [Auto.List.beq.c114.costEq_nil P hP]; cases y <;> simp
  | cons a x ih =>
    intro y
    rw [Auto.List.beq.c114.costEq_cons P hP]
    cases y with
    | nil => simp
    | cons b y =>
      have := ih y
      simp only [List.length_cons]
      split_ifs <;> omega

/-- **The key's state**: two blocks. -/
theorem keyStateC_cost (hP : Includes P keyStateC.costDeps) (seed : Digest) :
    machineCost P keyStateC.costIdx [encodeValue seed] ≤ 2 * keccakBlockBudget := by
  rw [keyStateC.costEq P hP]
  have h1 := map_cost P (by includes) _ (.closure statementBytesC.lam0.costIdx [])
    (fun a ↦ RunsApp.of_spec (statementBytesC.lam0.costSpec P (by includes) a)) 337 seed.toList
    (fun w _ ↦ by
      rw [appCost_fn, List.nil_append, statementBytesC.lam0.costEq P (by includes), List.length_nil]
      have := wordBytes_cost P (by includes) w
      omega)
  have h2 := flatten_map_cost P (by includes) 8 wordBytes seed.toList
    (fun w _ ↦ (Bounds.wordBytes_length w).le)
  have h3 := replicate_cost P (by includes) (0 : UInt8) 104 (by norm_num)
  have h4 := append_cost P (by includes) (digestBytes seed) (List.replicate 104 (0 : UInt8))
  have h5 := xorBlock_cost P (by includes) (Vector.replicate 25 0)
    (digestBytes seed ++ List.replicate 104 0)
  have h6 := keccakF_cost P (by includes) (by includes)
    (xorBlock (Vector.replicate 25 0) (digestBytes seed ++ List.replicate 104 0))
  have h7 := replicate_cost P (by includes) (0 : UInt8) 136 (by norm_num)
  have h8 := xorBlock_cost P (by includes)
    (keccakF1600 (xorBlock (Vector.replicate 25 0) (digestBytes seed ++ List.replicate 104 0)))
    (List.replicate 136 0)
  have h9 := keccakF_cost P (by includes) (by includes)
    (xorBlock (keccakF1600 (xorBlock (Vector.replicate 25 0)
      (digestBytes seed ++ List.replicate 104 0))) (List.replicate 136 0))
  rw [Auto.LeanVM.Parameters.keccakRC.c295.costEq P (by includes), length_digestBytes'] at *
  simp only [Vector.length_toList, Vector.size_toArray] at h1 h2 ⊢
  unfold keccakBlockBudget
  omega

/-- **A keyed digest of `n` bytes** from the key's state: `⌊n/136⌋ + 1` blocks and `38`. -/
theorem keyedDigestC_cost (hP : Includes P keyedDigestC.costDeps) (st : KeccakState) (x : Bytes) :
    machineCost P keyedDigestC.costIdx [encodeValue st, encodeValue x] ≤
      (x.length / 136 + 1) * keccakBlockBudget + 38 := by
  rw [keyedDigestC.costEq P hP]
  have := absorbBytes_cost P (by includes) st x
  omega

/-- **The listed inputs with their answers under the seed**: per input the test of its length and,
at most `512` bytes, its comparison with the IV input and its keyed digest. -/
theorem keyedEvaluationsOfC_cost (hP : Includes P keyedEvaluationsOfC.costDeps) (iv : Bytes)
    (seed : Digest) (st : KeccakState) :
    ∀ L : List Bytes, machineCost P keyedEvaluationsOfC.costIdx
        [encodeValue iv, encodeValue seed, encodeValue st, encodeValue L] ≤
      L.length * (4 * keccakBlockBudget + 15954) + 3
  | [] => by rw [keyedEvaluationsOfC.costEq_nil P hP]; omega
  | x :: L => by
    rw [keyedEvaluationsOfC.costEq_cons P hP]
    have hl := lengthLe_cost P (by includes) 512 x (by norm_num)
    have ih := keyedEvaluationsOfC_cost hP iv seed st L
    have hb := bytesBeq_cost_left P (by includes) x iv
    have hk := keyedDigestC_cost P (by includes) st x
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    split
    · next h =>
      rw [lengthLe_eq, decide_eq_true_eq] at h
      have : x.length / 136 + 1 ≤ 4 := by omega
      have := Nat.mul_le_mul_right keccakBlockBudget this
      split <;> omega
    · omega

/-- **The index of the list under the keyed hash** (`keyedIndexOf`), `N` listed inputs,
`N ≤ 2^D`: within `keyedIndexPrice N D W`. -/
theorem keyedIndexOfC_cost (hP : Includes P keyedIndexOfC.costDeps) (iv : Bytes) (seed : Digest)
    (L : List Bytes) (D W : ℕ) (hW : ∀ x, x ≤ 2 * 2 ^ D → limbCount x ≤ W)
    (hN : L.length ≤ 2 ^ D) :
    machineCost P keyedIndexOfC.costIdx [encodeValue iv, encodeValue seed, encodeValue L] ≤
      keyedIndexPrice L.length D W := by
  rw [keyedIndexOfC.costEq P hP]
  have h0 := keyStateC_cost P (by includes) seed
  have h1 := keyedEvaluationsOfC_cost P (by includes) iv seed (keyState seed) L
  have hl := length_keyedEvaluationsOf_le iv seed (keyState seed) L
  have h2 := preimageIndex_cost P (by includes) D 512 W hW (by norm_num)
    (keyedEvaluationsOf iv seed (keyState seed) L) (by omega)
    (fun p hp ↦ (mem_keyedEvaluationsOf hp).2)
  have h3 := Nat.mul_le_mul_right (preimageStepPrice 512 D W + 11) hl
  unfold keyedIndexPrice
  have e : L.length * (4 * keccakBlockBudget + 15954 + preimageStepPrice 512 D W + 11) =
      L.length * (4 * keccakBlockBudget + 15954) + L.length * (preimageStepPrice 512 D W + 11) := by
    ring
  omega

/-- **A lookup in the index under the keyed hash**, `N + 2 ≤ 2^D`: within `lookupPrice D W`. -/
theorem keyedIndexLookup_cost (hP : Includes P leavesOfC.lam0.costDeps) (iv : Bytes) (seed : Digest)
    (L : List Bytes) (D W : ℕ) (hW : ∀ x, x ≤ 2 * 2 ^ D → limbCount x ≤ W)
    (hN : L.length + 2 ≤ 2 ^ D) (d : Digest) (len : ℕ) (hlen : len < 2 ^ 64) :
    appCost P (.closure leavesOfC.lam0.costIdx [encodeValue (keyedIndexOf iv seed L)])
        [encodeValue d, encodeValue len] ≤ lookupPrice D W :=
  preimageLookup_cost P hP _ (fun p hp ↦ by have := (mem_keyedEvaluationsOf hp).2; omega) D W hW
    (by have := length_keyedEvaluationsOf_le iv seed (keyState seed) L; omega) d len hlen

end

end Recursion.ErasureTree
