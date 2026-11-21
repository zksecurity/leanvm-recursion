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

* **`keyedIndexOf_lookup`**: at the guest's IV input and a length the inversions read the index
  answers as the list's index under the seed's answers, `listIndex (keyedAnswers prog seed) L`; so
  the marked inversion through it, leaves of `48` or `64` words, is the extractor's
  (`markedLeavesIn_keyedIndexOf`);
* **`keyedIndexOfC_cost`**: a list of size `S` (`MachineValue.size` of its encoding), at most
  `2^D` inputs, within `keyedIndexPrice S D W`: an input costs at most its share of the size, a
  node of `64` bytes, of size `130`, the most for its size;
* `keyedIndexLookup_cost`: a lookup in it, `N + 2 ≤ 2^D`, within `lookupPrice D W`.
-/

namespace Recursion.ErasureTree

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Cost.Extractor LeanVM.Parameters LeanVM.Semantics
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash Recursion.TreeProgram Recursion.ErasureCost Recursion.Salted

public section

attribute [local instance] lexOrd

/-! ## The answers -/

theorem readLength_iff (n : ℕ) : readLength n = true ↔ n = 64 ∨ n = 384 ∨ n = 512 := by
  simp [readLength, or_assoc]

theorem mem_keyedEvaluationsOf {iv : Bytes} {seed : Digest} {st : KeccakState} {L : List Bytes}
    {p : Bytes × Digest} (hp : p ∈ keyedEvaluationsOf iv seed st L) :
    p.1 ∈ L ∧ p.1.length ≤ 512 ∧ readLength p.1.length = true := by
  induction L with
  | nil => simp [keyedEvaluationsOf] at hp
  | cons x L ih =>
    rw [keyedEvaluationsOf] at hp
    split at hp
    · next h =>
      rw [Bool.and_eq_true, lengthLe_eq, decide_eq_true_eq] at h
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨List.mem_cons_self, h⟩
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
    (d : Digest) {len : ℕ} (hlen : readLength len = true) :
    hitsOf (keyedEvaluationsOf (ivInput prog) seed (keyState seed) L) (d.toList, len) =
      hitsOf (answerPairs (keyedAnswers prog seed) L) (d.toList, len) := by
  have hl512 : len ≤ 512 := by rcases (readLength_iff len).1 hlen with h | h | h <;> omega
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
      have hk : hitKey (x, if x = ivInput prog then seed else keyedHash seed x) ≠ (d.toList, len) :=
        fun hk ↦ by
          simp only [hitKey, Prod.mk.injEq] at hk
          apply h
          rw [Bool.and_eq_true, lengthLe_eq, decide_eq_true_eq, hk.2]
          exact ⟨hl512, hlen⟩
      simp only [hitsOf, hk, ↓reduceIte, Hits.none_merge, ih]

/-- **The index answers as the list's index under the seed's answers** at the lengths the
inversions read. -/
theorem keyedIndexOf_lookup (prog : LeanIsaProgram) (seed : Digest) (L : List Bytes) (d : Digest)
    {len : ℕ} (hlen : readLength len = true) :
    preimageIn (keyedIndexOf (ivInput prog) seed L) d len =
      listIndex (keyedAnswers prog seed) L d len := by
  rw [keyedIndexOf, preimageIn_preimageIndex, listIndex, preimage_eq_hitsOf, preimage_eq_hitsOf,
    hitsOf_keyedEvaluationsOf prog seed L d hlen]

/-- **The marked inversion through the index under the keyed hash is the extractor's**, leaves of
`48` or `64` words. -/
theorem markedLeavesIn_keyedIndexOf (prog : LeanIsaProgram) (seed : Digest) (L : List Bytes)
    {w : ℕ} (hw : w = 48 ∨ w = 64) (h : ℕ) (d : Digest) :
    markedLeavesIn (keyedIndexOf (ivInput prog) seed L) w h d =
      markedLeaves (listIndex (keyedAnswers prog seed) L) w h d :=
  markedLeaves_congr (fun d ↦ keyedIndexOf_lookup prog seed L d (by decide))
    (fun d ↦ keyedIndexOf_lookup prog seed L d (by rcases hw with rfl | rfl <;> decide)) h d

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

/-- `lengthLe n l`, reading at most the list: at most `16·|l| + 10`. -/
theorem lengthLe_cost_length (hP : Includes P lengthLeC.costDeps) {α : Type} [MachineEncoding α] :
    ∀ (n : ℕ) (l : List α), n < 2 ^ 64 →
      machineCost P lengthLeC.costIdx [encodeValue n, encodeValue l] ≤ 16 * l.length + 10
  | n, [], _ => by rw [lengthLeC.costEq_nil P hP]; omega
  | 0, _ :: _, _ => by rw [lengthLeC.costEq_cons P hP]; simp only [limbs_zero, Nat.rec_zero]; simp
  | n + 1, _ :: l, hn => by
    rw [lengthLeC.costEq_cons P hP, limbs_of_lt hn]
    have := lengthLe_cost_length hP n l (by omega)
    dsimp only
    simp only [List.length_cons]
    omega

theorem size_bytes (x : Bytes) : (encodeValue x).size = 2 * x.length + 1 := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    show (MachineValue.constructor 1 [encodeValue b, encodeValue x]).size = _
    simp only [MachineValue.size, MachineValue.sizeList, ih, List.length_cons]
    rw [show (encodeValue b).size = limbCount b.toNat from rfl,
      limbs_of_lt (by have := b.toNat_lt; omega)]
    omega

theorem size_list_cons {α : Type} [MachineEncoding α] (x : α) (L : List α) :
    (encodeValue (x :: L)).size = (encodeValue x).size + (encodeValue L).size + 1 := by
  show (MachineValue.constructor 1 [encodeValue x, encodeValue L]).size = _
  simp only [MachineValue.size, MachineValue.sizeList]
  omega

theorem readLength_cost (hP : Includes P readLengthC.costDeps) (n : ℕ) (hn : n ≤ 512) :
    machineCost P readLengthC.costIdx [encodeValue n] ≤ 14 := by
  rw [readLengthC.costEq P hP, limbs_of_lt (by omega)]
  split_ifs <;> omega

/-- **The listed inputs with their answers under the seed**, per input at most its share of the
list's size at `keccakBlockBudget + 26400` per `128`: `128` times the price is at most
`(keccakBlockBudget + 26400)` times the list's size and `384`. -/
theorem keyedEvaluationsOfC_cost (hP : Includes P keyedEvaluationsOfC.costDeps) (iv : Bytes)
    (seed : Digest) (st : KeccakState) :
    ∀ L : List Bytes, 128 * machineCost P keyedEvaluationsOfC.costIdx
        [encodeValue iv, encodeValue seed, encodeValue st, encodeValue L] ≤
      (keccakBlockBudget + 26400) * (encodeValue L).size + 384
  | [] => by
    rw [keyedEvaluationsOfC.costEq_nil P hP]
    have : 1 ≤ (encodeValue ([] : List Bytes)).size := by decide
    unfold keccakBlockBudget
    omega
  | x :: L => by
    rw [keyedEvaluationsOfC.costEq_cons P hP, size_list_cons, size_bytes]
    have ih := keyedEvaluationsOfC_cost hP iv seed st L
    have hl := lengthLe_cost_length P (by includes) 512 x (by norm_num)
    have hl' := lengthLe_cost P (by includes) 512 x (by norm_num)
    have hb := bytesBeq_cost_left P (by includes) x iv
    have hk := keyedDigestC_cost P (by includes) st x
    unfold keccakBlockBudget at *
    by_cases h1 : lengthLe 512 x = true
    · have h512 : x.length ≤ 512 := by rw [lengthLe_eq, decide_eq_true_eq] at h1; exact h1
      have hlen := length_cost P (by includes) x (by omega)
      have hr := readLength_cost P (by includes) x.length h512
      simp only [h1, ↓reduceIte, Bool.true_and]
      by_cases h2 : readLength x.length = true
      · simp only [h2, ↓reduceIte]
        rcases (readLength_iff _).1 h2 with h | h | h <;> rw [h] at hk hb hl hlen hr ⊢ <;>
          norm_num at hk <;> split_ifs <;> omega
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        omega
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      have : 512 < x.length := by rw [lengthLe_eq, decide_eq_true_eq] at h1; omega
      omega

/-- The pairs: at most one per `130` of the list's size, a node of `64` bytes the smallest input
the index enters. -/
theorem length_keyedEvaluationsOf_mul (iv : Bytes) (seed : Digest) (st : KeccakState) :
    ∀ L : List Bytes, 130 * (keyedEvaluationsOf iv seed st L).length ≤ (encodeValue L).size
  | [] => by simp [keyedEvaluationsOf]
  | x :: L => by
    rw [keyedEvaluationsOf, size_list_cons, size_bytes]
    have := length_keyedEvaluationsOf_mul iv seed st L
    split
    · next h =>
      rw [Bool.and_eq_true] at h
      have : 64 ≤ x.length := by rcases (readLength_iff _).1 h.2 with h | h | h <;> omega
      simp only [List.length_cons]
      omega
    · omega

/-- **The index of the list under the keyed hash** (`keyedIndexOf`), a list of size `S` of at most
`2^D` inputs: within `keyedIndexPrice S D W`. -/
theorem keyedIndexOfC_cost (hP : Includes P keyedIndexOfC.costDeps) (iv : Bytes) (seed : Digest)
    (L : List Bytes) (D W : ℕ) (hW : ∀ x, x ≤ 2 * 2 ^ D → limbCount x ≤ W)
    (hN : L.length ≤ 2 ^ D) :
    machineCost P keyedIndexOfC.costIdx [encodeValue iv, encodeValue seed, encodeValue L] ≤
      keyedIndexPrice (encodeValue L).size D W := by
  rw [keyedIndexOfC.costEq P hP]
  have h0 := keyStateC_cost P (by includes) seed
  have h1 := keyedEvaluationsOfC_cost P (by includes) iv seed (keyState seed) L
  have hl := length_keyedEvaluationsOf_le iv seed (keyState seed) L
  have hm := length_keyedEvaluationsOf_mul iv seed (keyState seed) L
  have h2 := preimageIndex_cost P (by includes) D 512 W hW (by norm_num)
    (keyedEvaluationsOf iv seed (keyState seed) L) (by omega)
    (fun p hp ↦ (mem_keyedEvaluationsOf hp).2.1)
  have h3 : (keyedEvaluationsOf iv seed (keyState seed) L).length *
      (preimageStepPrice 512 D W + 11) ≤
      (encodeValue L).size * (preimageStepPrice 512 D W + 11) / 128 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have : (keyedEvaluationsOf iv seed (keyState seed) L).length * 128 ≤ (encodeValue L).size := by
      omega
    calc (keyedEvaluationsOf iv seed (keyState seed) L).length * (preimageStepPrice 512 D W + 11) *
          128 = (keyedEvaluationsOf iv seed (keyState seed) L).length * 128 *
            (preimageStepPrice 512 D W + 11) := by ring
      _ ≤ (encodeValue L).size * (preimageStepPrice 512 D W + 11) := Nat.mul_le_mul_right _ this
  have h4 : machineCost P keyedEvaluationsOfC.costIdx [encodeValue iv, encodeValue seed,
      encodeValue (keyState seed), encodeValue L] ≤
      (encodeValue L).size * (keccakBlockBudget + 26400) / 128 + 3 := by
    have e : (encodeValue L).size * (keccakBlockBudget + 26400) / 128 + 3 =
        ((encodeValue L).size * (keccakBlockBudget + 26400) + 3 * 128) / 128 := by
      rw [Nat.add_mul_div_right _ _ (by norm_num)]
    rw [e, Nat.le_div_iff_mul_le (by norm_num)]
    rw [Nat.mul_comm (encodeValue L).size]
    linarith
  unfold keyedIndexPrice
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
