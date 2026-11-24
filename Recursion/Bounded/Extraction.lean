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
public import Recursion.Prepare.Price
public import Recursion.Record.Price

/-!
# The extraction time

For a correct guest's decoder bounds (`decoderBound` steps, `2^20` claims a child), the node
extractor of the guest, a depth and a number of nodes `1 ≤ proofs < 2^92`, an index of at most
`2^D` entries, `D ≤ 125`, and a raw output of size `s ≤ size`, the preparation's price besides its
calls' charges, the salted tree extractor's budget, the records writer's, the record reader's
fixed part and the reduction's own `90` are together at most `extractionTime proofs size`, that
is `(decoderBound + 2^51 - 2^47) · proofs + 4289 · size` (**`extraction_le`**):

* the node extractor's price at an index of at most `2^125` entries is at most `2^51 - 2^49` and
  `1589` a unit of the proof's size (`nodeBudget_le_deep`, the price at the largest program by
  `decide`);
* a visit of the walk, its key, a lookup in the sorted set of the nodes met and an insertion, is
  at most `2^44` in a tree of fewer than `2^92` nodes (`visitPrice_le`);
* a node costs the guest decoder's `decoderBound`, the node extractor's `2^51 - 2^49`, `16`
  visits of its children and less than `2^41` more; the root costs its `17` visits instead of a
  child's `16`, and its other terms at most a child's;
* a unit of the output's size costs at most `4289`: `2700` for the preparation's steps
  (`preparationPrice_le`) and `1589` for the node extractor on the root proof.

The preparation's calls are not in the extraction time: at most `preparationCallsBound size`, a
`12`th of the size and `7` (`preparationCalls_le`), each at the price of a call.
-/

namespace Recursion.Bounded

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.Compile Recursion.Salted Recursion.NodeExtractor Recursion.ErasureCost
open Recursion.ErasureTree

@[expose] public section

/-- **The node extractor's price at a proof of size `0`** at an index of at most `2^125` entries, two limbs a position,
at the largest program. -/
def nodeConstDeep : ℕ := nodePrice (2 ^ 34) 125 2 30 0 + 13

/-- **The node extractor's price** at an index of at most `2^125` entries is at most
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
    have hr2 : extractedRunPrice 30 prog.logSize ≤ extractedRunPrice 30 30 := by
      unfold extractedRunPrice runnerStepPrice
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

theorem indexLevels_mono {s t : ℕ} (h : s ≤ t) : indexLevels s ≤ indexLevels t := by
  unfold indexLevels
  simp only [Nat.log2_eq_log_two]
  exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1

/-- **The records' bound** at `proofs` proofs and a root statement and proof of size at most
`size`: the records of a tree of at most `proofs` distinct nodes with an empty list weigh at most
`2^25 · proofs + size + 12` (`treeRecords_weight_le`). -/
def recordsBound (proofs size : ℕ) : ℕ := 2 ^ 25 * proofs + size + 12

/-- **The preparation's calls** on an output of size at most `size`: one a block it hashes, at most
`size / 12 + 7` (`preparationCalls_le`). -/
def preparationCallsBound (size : ℕ) : ℕ := size / 12 + 7

/-- **The extraction time** at `proofs` proofs and an output of size `size`: the guest decoder's
bound and `2^51 - 2^47` a proof, the node extractor's price on a proof of at most `2^20` bytes,
the visits of a node's children and the rest of a node's visit; `4289` a unit of the output's
size, for the preparation and the node extractor on the root proof. -/
def extractionTime (proofs size : ℕ) : ℕ :=
  (decoderBound + 2 ^ 51 - 2 ^ 47) * proofs + 4289 * size

theorem nodeConstDeep_le : nodeConstDeep ≤ 2 ^ 51 - 2 ^ 49 := by
  unfold nodeConstDeep
  decide

/-- **A visit of the walk** in a tree of fewer than `2^92` nodes, children's statements and proofs
of size at most `12241100` together and levels of at most `2` limbs: at most `2^44`. -/
theorem visitPrice_le {N K Ld : ℕ} (hN : N < 2 ^ 92) (hK : K ≤ 12241100) (hLd : Ld ≤ 2) :
    visitPrice N K Ld ≤ 2 ^ 44 := by
  have hD : seenLevels N ≤ 92 := by
    unfold seenLevels
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · simp
    · have := (Nat.log2_lt (by omega)).mpr hN
      omega
  have hW : seenLimbs N ≤ 2 := by unfold seenLimbs; omega
  have hL : seenKeySize K Ld ≤ 36723302 := by unfold seenKeySize; omega
  calc visitPrice N K Ld ≤ 220 * 12241100 + 92 * (20 + (40 + 52 * 36723302 + 9 * 2) * (92 + 2)) +
        (52 * 36723302 + 37) * 92 + (32 + 2 * 2) * (92 + 1) + 18 * 2 + 600 := by
        unfold visitPrice
        gcongr
    _ ≤ 2 ^ 44 := by norm_num

/-- **A child's decoding** at an index of at most `2^125` entries: at most the guest decoder's
bound and `2^51 - 2^49 + 2^40`. -/
theorem childDecodingPrice_le (G : SaltedGuest) {D : ℕ} (hD : D ≤ 125) :
    childDecodingPrice G (nodeExtractorOf G acceptedProofSize) decoderBound (2 ^ 20) D ≤
      decoderBound + (2 ^ 51 - 2 ^ 49) + 2 ^ 40 := by
  have hn := nodeBudget_le_deep G.program hD acceptedProofSize
  have hc := nodeConstDeep_le
  have hb := log2_bytecode_le G
  have ha := acceptedProofSize_eq
  unfold childDecodingPrice
  rw [nodeExtractorOf_acceptedPrice]
  unfold statementDigestBudget keccakBlockBudget at *
  omega

/-- **The extraction time bounds the extractor's work**: the preparation's price on a raw output
of size at most `size`, the salted tree extractor's budget at depth and nodes `proofs`, from `1`
on, and an index of at most `2^D` entries, `D ≤ 125`, the records writer's, the record reader's
fixed part and `90`. -/
theorem extraction_le (G : SaltedGuest) {proofs size D : ℕ} (r : Recursion.ErasureTree.RawOutput)
    (hp1 : 1 ≤ proofs) (hp : proofs < 2 ^ 92) (hD : D ≤ 125) (hs : (encodeValue r).size ≤ size)
    (hprep : Prepare.preparationPrice r ≤ 2700 * (encodeValue r).size + 300000) :
    Prepare.preparationPrice r +
        saltedTreeBudget G (nodeExtractorOf G acceptedProofSize) decoderBound (2 ^ 20) proofs proofs
          D (encodeValue r).size +
        writerBudget proofs + Record.readFixedPrice D + 90 ≤
      extractionTime proofs size := by
  set s := (encodeValue r).size
  have hch := childDecodingPrice_le G hD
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
  have hv := visitPrice_le hp hK hLd
  have hn := nodeBudget_le_deep G.program hD s
  have hc := nodeConstDeep_le
  generalize hVd : visitPrice proofs (childKeySize G (nodeExtractorOf G acceptedProofSize) (2 ^ 20))
    (limbCount proofs) = v at hv
  generalize hCd :
    childDecodingPrice G (nodeExtractorOf G acceptedProofSize) decoderBound (2 ^ 20) D = c at hch
  have hB : decoderBound = 2 ^ 51 := rfl
  rw [hB] at hch
  have hm : (16 * v + c) * (proofs - 1) ≤
      (16 * 2 ^ 44 + 2 ^ 51 + (2 ^ 51 - 2 ^ 49) + 2 ^ 40) * (proofs - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hroot : rootDecodingPrice (nodeExtractorOf G acceptedProofSize) decoderBound D s =
      nodeBudget G.program D s + decoderBound + 43 := by
    simp only [rootDecodingPrice, nodeExtractorOf_price]
  have hss : 4289 * s ≤ 4289 * size := Nat.mul_le_mul_left _ hs
  unfold saltedTreeBudget writerBudget extractionTime Record.readFixedPrice
  rw [hroot, hVd, hCd]
  have hlin : (decoderBound + 2 ^ 51 - 2 ^ 47) * proofs =
      4362862139015168 * (proofs - 1) + 4362862139015168 := by
    rw [hB]
    obtain ⟨q, rfl⟩ : ∃ q, proofs = q + 1 := ⟨proofs - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  rw [hlin, hB]
  have e2 : (16 * 2 ^ 44 + 2 ^ 51 + (2 ^ 51 - 2 ^ 49) + 2 ^ 40 : ℕ) = 4223224162287616 := by
    norm_num
  rw [e2] at hm
  have e3 : (2 : ℕ) ^ 51 - 2 ^ 49 = 1688849860263936 := by norm_num
  rw [e3] at hc
  omega

end

end Recursion.Bounded
