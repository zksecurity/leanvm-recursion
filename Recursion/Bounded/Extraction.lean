/-
  Recursion.Bounded.Extraction

  The bounded reduction's budget besides the adversary's, as a closed formula in the number of
  proofs and the output's size.
-/

module

public import Recursion.NodeExtractor.Price
public import Recursion.NodeExtractor.Accepted
public import Recursion.ErasureTree.Extracts
public import Recursion.ErasureTree.Bytecode
public import Recursion.Salted.Reduction
public import Recursion.Salted.BitLength
public import Recursion.Bounded.Evaluations

/-!
# The extraction time

For a correct guest's decoder bounds (`decoderBound` steps, `2^20` claims a child), the node
extractor of the guest, a depth and a number of nodes `proofs < 2^92` and an output of size
`s ≤ size < 2^124`, the salted tree extractor's budget, the records writer's, the records checker's
at the records' bound `recordsBound proofs size = 2^25 · proofs + 3 · size + 12` and the entry's
`32` are together at most `extractionTime proofs size`, that is
`(decoderBound + 2^54) · (proofs + 1) + 3 · 2^37 · proofs² + 2^17 · size` (**`extraction_le`**):

* the node extractor's price at an index of at most `125` levels is at most `2^54 - 2^47` and
  `1589` a unit of the proof's size (`nodeBudget_le_deep`, the price at the largest program by
  `decide`);
* a node costs the guest decoder's `decoderBound`, the node extractor's `2^54 - 2^47` and less than
  `2^41` more;
* the table of `proofs` nodes, searched `16` times for each node entered, costs less than
  `3 · 2^37 · proofs²`;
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

/-- **A unit of the output's size** at an index of `D` levels: the insertion of a listed input
into leanVM's preimage index, `preimageStepPrice 512 D 2` and `11` per `128` of the size, and
`4096` for the normalization, the sponge's rounds that ask for Keccak-f[1600], the node extractor on
the root proof and the checker's walk. -/
def sizeUnitPrice (D : ℕ) : ℕ := (LeanVM.Cost.preimageStepPrice 512 D 2 + 11) / 128 + 4096

/-- **The records' bound** at `proofs` proofs and an output of size `size`: the records of a tree
of at most `proofs` distinct nodes weigh at most `2^25 · proofs + 3 · size + 12`
(`treeRecords_weight_le`). -/
def recordsBound (proofs size : ℕ) : ℕ := 2 ^ 25 * proofs + 3 * size + 12

/-- **The extraction time** at `proofs` proofs and an output of size `size`: the guest decoder's
bound and `2^54` a proof and once, the node extractor's price on a proof of at most `2^20` bytes
and the rest of a node's visit; `3 · 2^37 · proofs²` for the table of visited nodes, searched `16`
times for each node entered; `2^17` a unit of the output's size, for its normalization, the index
of its list, the root's digest, the node extractor on the root proof and the checker's walk. -/
def extractionTime (proofs size : ℕ) : ℕ :=
  (decoderBound + 2 ^ 54) * (proofs + 1) + 3 * 2 ^ 37 * proofs ^ 2 +
    sizeUnitPrice (indexLevels size) * size

theorem nodeConstDeep_le : nodeConstDeep ≤ 2 ^ 54 - 2 ^ 47 := by
  unfold nodeConstDeep
  decide

/-- **A child's decoding**: at most the guest decoder's bound and `2^54 - 2^47 + 2^40`. -/
theorem childDecodingPrice_le (G : SaltedGuest) {s : ℕ} (hs : s < 2 ^ 124) :
    childDecodingPrice G (nodeExtractorOf G acceptedProofSize) decoderBound (2 ^ 20) s ≤
      decoderBound + (2 ^ 54 - 2 ^ 47) + 2 ^ 40 := by
  have hD := indexLevels_le_deep hs
  have hn := nodeBudget_le_deep G.program hD acceptedProofSize
  have hc := nodeConstDeep_le
  have hb := log2_bytecode_le G
  have ha := acceptedProofSize_eq
  unfold childDecodingPrice
  rw [nodeExtractorOf_acceptedPrice]
  unfold statementDigestBudget keccakBlockBudget at *
  omega

/-- **The size's part**: normalization, the index of the list, the root's decoding but the guest
decoder's bound: at most `2^54 - 2^47 + 2^30 + 120000 · s`. -/
theorem sizePart_le (G : SaltedGuest) {s : ℕ} (hs : s < 2 ^ 124) :
    250 * s + 2 * keccakBlockBudget +
      keyedIndexPrice s (indexLevels s) (indexLimbs (indexLevels s)) + 19 +
      (statementDigestBudget (s / 6) (s / 5 + 1) +
        (nodeExtractorOf G acceptedProofSize).price (indexLevels s) s + 43) ≤
      (2 ^ 54 - 2 ^ 47) + 2 ^ 30 + 120000 * s := by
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

/-- **The extraction time bounds the extractor's work**: the salted tree extractor's budget at
depth and nodes `proofs`, the records writer's, the records checker's at the records' bound and
`32`. -/
theorem extraction_le (G : SaltedGuest) {proofs size s : ℕ} (hp : proofs < 2 ^ 92)
    (hs : s ≤ size) (hsize : size < 2 ^ 124) :
    saltedTreeBudget G (nodeExtractorOf G acceptedProofSize) decoderBound (2 ^ 20) proofs proofs s +
        writerBudget proofs + checkerBudget (recordsBound proofs size) + 32 ≤
      extractionTime proofs size := by
  have hsz := sizePart_le G (lt_of_le_of_lt hs hsize)
  have hch := childDecodingPrice_le G (lt_of_le_of_lt hs hsize)
  have hK : childKeySize G (nodeExtractorOf G acceptedProofSize) (2 ^ 20) ≤ 12241100 := by
    have hb := log2_bytecode_le G
    have ha := acceptedProofSize_eq
    unfold childKeySize
    rw [nodeExtractorOf_acceptedSize]
    omega
  have hLd : limbCount proofs ≤ 2 := by
    rw [limbs_le_iff (by norm_num)]
    calc proofs < 2 ^ 92 := hp
      _ ≤ 2 ^ (64 * 2) := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have hv : visitPrice proofs (childKeySize G (nodeExtractorOf G acceptedProofSize) (2 ^ 20))
      (limbCount proofs) ≤ proofs * 24482200032 + 496 := by
    unfold visitPrice
    have : proofs * (2000 * childKeySize G (nodeExtractorOf G acceptedProofSize) (2 ^ 20) +
        limbCount proofs + 30) ≤ proofs * 24482200032 :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hW : limbCount (recordsBound proofs size) ≤ 2 := by
    rw [limbs_le_iff (by norm_num)]
    unfold recordsBound
    have h1 : 2 ^ 25 * proofs ≤ 2 ^ 25 * 2 ^ 92 := Nat.mul_le_mul_left _ hp.le
    have e1 : (2 : ℕ) ^ 25 * 2 ^ 92 = 2 ^ 117 := by rw [← pow_add]
    have e2 : (2 : ℕ) ^ (64 * 2) = 16 * 2 ^ 124 := by
      rw [show (16 : ℕ) = 2 ^ 4 from rfl, ← pow_add]
    have e3 : (2 : ℕ) ^ 124 = 128 * 2 ^ 117 := by
      rw [show (128 : ℕ) = 2 ^ 7 from rfl, ← pow_add]
    omega
  have hc : checkerBudget (recordsBound proofs size) ≤
      192 * (2 ^ 25 * proofs + 3 * size + 12 + 5) := by
    unfold checkerBudget
    generalize hR : recordsBound proofs size = W at hW ⊢
    calc 64 * (W + 5) * (limbCount W + 1) ≤ 64 * (W + 5) * 3 :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 192 * (W + 5) := by ring
      _ = _ := by rw [← hR]; rfl
  generalize hVd : visitPrice proofs (childKeySize G (nodeExtractorOf G acceptedProofSize) (2 ^ 20))
    (limbCount proofs) = v at hv
  generalize hCd : childDecodingPrice G (nodeExtractorOf G acceptedProofSize) decoderBound (2 ^ 20) s
    = c at hch
  have hm : (16 * v + c) * proofs ≤ 391715200512 * (proofs * proofs) + 22447629392674816 * proofs := by
    have : 16 * v + c ≤ 391715200512 * proofs + 22447629392674816 := by
      have hB : decoderBound = 2 ^ 52 := rfl
      rw [hB] at hch
      omega
    calc (16 * v + c) * proofs ≤ (391715200512 * proofs + 22447629392674816) * proofs :=
          Nat.mul_le_mul_right _ this
      _ = _ := by ring
  have hroot : rootDecodingPrice (nodeExtractorOf G acceptedProofSize) decoderBound s =
      statementDigestBudget (s / 6) (s / 5 + 1) +
        (nodeExtractorOf G acceptedProofSize).price (indexLevels s) s + decoderBound + 43 := by
    simp only [rootDecodingPrice]
  have hss : 120000 * s ≤ 120000 * size := Nat.mul_le_mul_left _ hs
  unfold saltedTreeBudget writerBudget extractionTime
  rw [hroot, hVd, hCd, sq]
  have hlin : (decoderBound + 2 ^ 54) * (proofs + 1) =
      22517998136852480 * proofs + 22517998136852480 := by
    rw [show decoderBound = 2 ^ 52 from rfl]; ring
  have e : (2 : ℕ) ^ 54 - 2 ^ 47 + 2 ^ 30 = 17873662094868480 := by norm_num
  rw [e] at hsz
  have hB : decoderBound = 2 ^ 52 := rfl
  omega
end

end Recursion.Bounded
