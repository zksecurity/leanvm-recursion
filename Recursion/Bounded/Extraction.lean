/-
  Recursion.Bounded.Extraction

  The bounded reduction's budget besides the adversary's, as a closed formula in the number of
  proofs and the output's size.
-/

module

public import Recursion.NodeExtractor.Figures
public import Recursion.Bounded.Reduction

/-!
# The extraction time

For a correct guest's decoder bounds (`2^57` steps, `2^20` claims a child), the node extractor of
the guest, a depth and a number of nodes `proofs < 2^92` and an output of size `s ≤ size < 2^124`,
the salted tree extractor's budget, the records writer's, the records checker's at the bound
`2^33 · (2 proofs + 1) + 4 size` and the entry's `32` are together at most
`2^58 · (proofs + 1) + 2^39 · proofs² + 2^17 · size` (**`extraction_le`**):

* the node extractor's price at an index of at most `125` levels is at most `2^54` and `1589` a unit
  of the proof's size (`nodeBudget_le_deep`, the price at the largest program by `decide`);
* a node costs the guest decoder's `2^57`, the node extractor's `2^54` and less than `2^41` more;
* the table of `proofs` nodes, searched `16` times for each node entered, costs less than
  `2^39 · proofs²`;
* the output's size costs at most `120445` a unit: its normalization, the index of its list, the
  root statement's digest, the node extractor on the root proof and the checker's walk.
-/

namespace Recursion.Bounded

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.Compile Recursion.Salted Recursion.NodeExtractor Recursion.ErasureCost
open Recursion.ErasureTree

@[expose] public section

/-- **The node extractor's price at a proof of size `0`** at an index of `125` levels of two limbs,
at the largest program. -/
def nodeConstDeep : ℕ := nodePrice (2 ^ 34) 125 2 30 0 + 13

theorem nodeConstDeep_le : nodeConstDeep ≤ 2 ^ 54 := by
  unfold nodeConstDeep
  decide

/-- **The node extractor's price** at an index of at most `125` levels is at most
`nodeConstDeep + 1589 · s` at a proof's size `s`. -/
theorem nodeBudget_le_deep (prog : LeanIsaProgram) {D : ℕ} (hD : D ≤ 125) (s : ℕ) :
    nodeBudget prog D s ≤ nodeConstDeep + 1589 * s := by
  have hls := prog.logSize_le
  unfold maxLogBytecode at hls
  have hlen : (bytecodeWords prog).length = 16 * 2 ^ prog.logSize := by
    simp [bytecodeWords, List.length_flatMap]
    omega
  have hBL : (bytecodeWords prog).length ≤ 2 ^ 34 := by
    rw [hlen]
    have : 2 ^ prog.logSize ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hls
    omega
  have hW : Salted.indexLimbs D ≤ 2 := by unfold Salted.indexLimbs; omega
  unfold nodeBudget nodeConstDeep
  rw [nodePrice_linear]
  have hm : nodePrice (bytecodeWords prog).length D (Salted.indexLimbs D) prog.logSize 0 ≤
      nodePrice (2 ^ 34) 125 2 30 0 := by
    have hf := frontPrice_mono (r := 0) hBL
    have hl := lookupPrice_mono hD hW
    have hw := whirPrice_mono' (n := 200)
      (Hc := nodeHashPrice D (Salted.indexLimbs D) + 10) (Hc' := nodeHashPrice 125 2 + 10)
      (L := 0) (L' := 0) (by unfold nodeHashPrice; omega) le_rfl
    have hr1 : runnerTablesPrice 30 prog.logSize ≤ runnerTablesPrice 30 30 := by
      unfold runnerTablesPrice
      gcongr
    have hr2 : stackRunPrice 30 prog.logSize ≤ stackRunPrice 30 30 := by
      unfold stackRunPrice runnerStepPrice
      gcongr
    have hb : bytecodeWordsPrice prog.logSize ≤ bytecodeWordsPrice 30 := by
      unfold bytecodeWordsPrice; omega
    have h2 := Nat.mul_le_mul_right (2 ^ 29) (Nat.mul_le_mul_left 2 hl)
    unfold nodePrice replayPrice
    omega
  omega

theorem indexLevels_le_deep {size : ℕ} (h : size < 2 ^ 124) : indexLevels size ≤ 125 := by
  unfold indexLevels
  have h1 : size + 2 < 2 ^ 125 := by omega
  have h2 : Nat.log2 (size + 2) < 125 := (Nat.log2_lt (by omega)).mpr h1
  omega

theorem preimageStepPrice_le {D W : ℕ} (hD : D ≤ 125) (hW : W ≤ 2) :
    preimageStepPrice 512 D W ≤ 2900646 := by
  unfold preimageStepPrice
  have h1 : D * D ≤ 125 * 125 := Nat.mul_le_mul hD hD
  have h2 : D * (D + 2) ≤ 125 * 127 := Nat.mul_le_mul hD (by omega)
  have h3 : W * (9 * (D * (D + 2)) + 2 * (D + 1)) ≤ 2 * (9 * (125 * 127) + 2 * 126) :=
    Nat.mul_le_mul hW (by omega)
  omega

/-- **The size's part**: normalization, the index of the list, the root's decoding but the guest
decoder's bound: at most `2^55 + 120000 · s`. -/
theorem sizePart_le (G : SaltedGuest) {s : ℕ} (hs : s < 2 ^ 124) :
    250 * s + 2 * keccakBlockBudget +
      keyedIndexPrice s (indexLevels s) (indexLimbs (indexLevels s)) + 19 +
      (statementDigestBudget (s / 6) (s / 5 + 1) +
        (nodeExtractorOf G acceptedProofSize).price (indexLevels s) s + 43) ≤
      2 ^ 55 + 120000 * s := by
  have hD := indexLevels_le_deep hs
  have hW : indexLimbs (indexLevels s) ≤ 2 := by unfold indexLimbs; omega
  have hp := preimageStepPrice_le hD hW
  have hk : s * (preimageStepPrice 512 (indexLevels s) (indexLimbs (indexLevels s)) + 11) / 128 ≤
      s * (2900646 + 11) / 128 :=
    Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
  have hn := nodeBudget_le_deep G.program hD s
  have hc := nodeConstDeep_le
  rw [nodeExtractorOf_price]
  unfold keyedIndexPrice statementDigestBudget keccakBlockBudget at *
  omega

/-- **A child's decoding**: at most `2^57 + 2^54 + 2^39`. -/
theorem childDecodingPrice_le (G : SaltedGuest) {s : ℕ} (hs : s < 2 ^ 124) :
    childDecodingPrice G (nodeExtractorOf G acceptedProofSize) (2 ^ 57) (2 ^ 20) s ≤
      2 ^ 57 + 2 ^ 54 + 2 ^ 40 := by
  have hD := indexLevels_le_deep hs
  have hn := nodeBudget_le_deep G.program hD acceptedProofSize
  have hc := nodeConstDeep_le
  have hb := log2_bytecode_le G
  have ha := acceptedProofSize_eq
  unfold childDecodingPrice
  rw [nodeExtractorOf_acceptedPrice]
  unfold statementDigestBudget keccakBlockBudget at *
  omega

/-- **The extraction time**: the salted tree extractor's budget at depth and nodes `proofs`, the
records writer's, the records checker's at `2^33 · (2 proofs + 1) + 4 size` and `32`. -/
theorem extraction_le (G : SaltedGuest) {proofs size s : ℕ} (hp : proofs < 2 ^ 92)
    (hs : s ≤ size) (hsize : size < 2 ^ 124) :
    saltedTreeBudget G (nodeExtractorOf G acceptedProofSize) (2 ^ 57) (2 ^ 20) proofs proofs s +
        writerBudget proofs + checkerBudget (2 ^ 33 * (2 * proofs + 1) + 4 * size) + 32 ≤
      2 ^ 58 * (proofs + 1) + 2 ^ 39 * proofs ^ 2 + 2 ^ 17 * size := by
  set N := proofs
  set X := nodeExtractorOf G acceptedProofSize
  have hsz : 250 * s + 2 * keccakBlockBudget +
      keyedIndexPrice s (indexLevels s) (indexLimbs (indexLevels s)) + 19 +
      (statementDigestBudget (s / 6) (s / 5 + 1) + X.price (indexLevels s) s + 43) ≤
      2 ^ 55 + 120000 * s := sizePart_le G (lt_of_le_of_lt hs hsize)
  have hch : childDecodingPrice G X (2 ^ 57) (2 ^ 20) s ≤ 2 ^ 57 + 2 ^ 54 + 2 ^ 40 :=
    childDecodingPrice_le G (lt_of_le_of_lt hs hsize)
  have hK : childKeySize G X (2 ^ 20) ≤ 12241100 := by
    have hb := log2_bytecode_le G
    have ha := acceptedProofSize_eq
    unfold childKeySize
    rw [nodeExtractorOf_acceptedSize]
    omega
  have hLd : limbCount N ≤ 2 := by
    rw [limbs_le_iff (by norm_num)]
    calc N < 2 ^ 92 := hp
      _ ≤ 2 ^ (64 * 2) := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have hv : visitPrice N (childKeySize G X (2 ^ 20)) (limbCount N) ≤ N * 24482200032 + 496 := by
    unfold visitPrice
    have : N * (2000 * childKeySize G X (2 ^ 20) + limbCount N + 30) ≤ N * 24482200032 :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hm : (16 * visitPrice N (childKeySize G X (2 ^ 20)) (limbCount N) +
      childDecodingPrice G X (2 ^ 57) (2 ^ 20) s) * N ≤
      (16 * (N * 24482200032 + 496) + (2 ^ 57 + 2 ^ 54 + 2 ^ 40)) * N :=
    Nat.mul_le_mul_right _ (by omega)
  have hW : limbCount (2 ^ 33 * (2 * N + 1) + 4 * size) ≤ 2 := by
    rw [limbs_le_iff (by norm_num)]
    have hN : 2 * N + 1 ≤ 2 ^ 93 := by
      have : (2 : ℕ) ^ 93 = 2 * 2 ^ 92 := by rw [pow_succ']
      omega
    have h1 : 2 ^ 33 * (2 * N + 1) ≤ 2 ^ 33 * 2 ^ 93 := Nat.mul_le_mul_left _ hN
    have e1 : (2 : ℕ) ^ 33 * 2 ^ 93 = 2 ^ 126 := by rw [← pow_add]
    have e2 : (2 : ℕ) ^ 126 = 4 * 2 ^ 124 := by rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]
    have e3 : (2 : ℕ) ^ (64 * 2) = 4 * 2 ^ 126 := by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]
    omega
  have hc : checkerBudget (2 ^ 33 * (2 * N + 1) + 4 * size) ≤
      192 * (2 ^ 33 * (2 * N + 1) + 4 * size + 5) := by
    unfold checkerBudget
    generalize 2 ^ 33 * (2 * N + 1) + 4 * size = W at hW ⊢
    calc 64 * (W + 5) * (limbCount W + 1) ≤ 64 * (W + 5) * 3 :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 192 * (W + 5) := by ring
  have hroot : rootDecodingPrice X (2 ^ 57) s = statementDigestBudget (s / 6) (s / 5 + 1) +
      X.price (indexLevels s) s + 2 ^ 57 + 43 := by simp only [rootDecodingPrice]
  have hsq : N ^ 2 = N * N := sq N
  unfold saltedTreeBudget writerBudget
  rw [hroot]
  nlinarith

end

end Recursion.Bounded
