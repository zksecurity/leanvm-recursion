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

/-!
# The extraction time

For a correct guest's decoder bounds (`decoderBound` steps, `2^20` claims a child), the node
extractor of the guest, a number of proofs `0 < proofs < 2^92`, a walk of at most `proofs` nodes and
a raw output of size `s ≤ size < 2^124`, the preparation's price besides its calls' charges, the
salted tree extractor's budget, the records writer's, the records checker's at the records' bound
`recordsBound proofs size = 10 · 2^22 · proofs + 3 · size + 12` and the finish's `40` are together
at most `extractionTime proofs size`, that is
`(decoderBound + 2^51 - 2^47) · proofs + sizeUnitPrice (indexLevels size) · size`
(**`extraction_le`**):

* the node extractor's price at an index of at most `2^125` entries is at most `2^51 - 2^49` and
  `1590` a unit of the proof's size (`nodeBudget_le_deep`, the price at the largest program by
  `decide`);
* a step of the walk, the node's entry and its children's visits, is at most `2800`;
* a node costs the guest decoder's `decoderBound`, the node extractor's `2^51 - 2^49`, a step of
  the walk and less than `2^41` more; the root costs its decoding at the output's size, its other
  terms at most a child's;
* a unit of the output's size costs at most `sizeUnitPrice D` at an index of at most `2^D`
  entries: a listed input's share of the index built in one go, and `4900` for the preparation's
  steps (`preparationPrice_le`, at most `2700`), the node extractor on the root proof (`1590`),
  the tree's root opening-shape check (`20`) and the checker's walk (`576`).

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
`nodeConstDeep + 1590 · s` at a proof's size `s`. -/
theorem nodeBudget_le_deep (prog : LeanIsaProgram) {D : ℕ} (hD : D ≤ 125) (s : ℕ) :
    nodeBudget prog D s ≤ nodeConstDeep + 1590 * s := by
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
    have h2 := Nat.mul_le_mul_right (2 ^ 29)
      (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hl lookupTwoExtra))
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

/-- **The records' bound** at `proofs` proofs and an output of size `size`: the records of the
first `proofs` nodes of a tree weigh at most `10 · 2^22 · proofs + 3 · size + 12`
(`treeRecords_weight_le`). -/
def recordsBound (proofs size : ℕ) : ℕ := 10 * 2 ^ 22 * proofs + 3 * size + 12

/-- **A unit of the output's size** at an index of at most `2^D` entries: a listed input's share of the index
built in one go, `210·D + 11858` per `128` of the size, and `4900` for the preparation's steps
besides its calls' charges (its normalization, the hashing of the listed inputs, the claim lists and
the deferred cells, each block asking for Keccak-f[1600]), the node extractor on the root proof and
the checker's walk. -/
def sizeUnitPrice (D : ℕ) : ℕ := (210 * D + 11858) / 128 + 4900

/-- **The preparation's calls** on an output of size at most `size`: one a block it hashes, at most
`size / 12 + 7` (`preparationCalls_le`). -/
def preparationCallsBound (size : ℕ) : ℕ := size / 12 + 7

/-- **The extraction time** at `proofs` proofs and an output of size `size`, for a walk of at most
`proofs` nodes: the guest decoder's bound and `2^51 - 2^47` a node, the node extractor's price
on a proof of at most `2^20` bytes, a step of the walk and the rest of a node's share;
`sizeUnitPrice` at the index's levels a unit of the output's size, for the preparation, the index
of its listed pairs, the node extractor on the root proof and the checker's walk. -/
def extractionTime (proofs size : ℕ) : ℕ :=
  (decoderBound + 2 ^ 51 - 2 ^ 47) * proofs + sizeUnitPrice (indexLevels size) * size

theorem nodeConstDeep_le : nodeConstDeep ≤ 2 ^ 51 - 2 ^ 49 := by
  unfold nodeConstDeep
  decide

/-- **A child's decoding**: at most the guest decoder's bound and `2^51 - 2^49 + 2^40`. -/
theorem childDecodingPrice_le (G : SaltedGuest) {s : ℕ} (hs : s < 2 ^ 124) :
    childDecodingPrice G (nodeExtractorOf G acceptedProofSize) decoderBound (2 ^ 20) s ≤
      decoderBound + (2 ^ 51 - 2 ^ 49) + 2 ^ 40 := by
  have hD := indexLevels_le_deep hs
  have hn := nodeBudget_le_deep G.program hD acceptedProofSize
  have hc := nodeConstDeep_le
  have hb := log2_bytecode_le G
  have ha := acceptedProofSize_eq
  unfold childDecodingPrice
  rw [nodeExtractorOf_acceptedPrice]
  unfold statementDigestBudget keccakBlockBudget at *
  omega

/-- **The size's part**: the index of the listed pairs and the root's decoding but the guest
decoder's bound: at most `2^51 - 2^49 + 2^30` and, a unit of the size, the index's share and
`1591`. -/
theorem sizePart_le (G : SaltedGuest) {s : ℕ} (hs : s < 2 ^ 124) :
    listIndexPrice s (indexLevels s) +
      ((nodeExtractorOf G acceptedProofSize).price (indexLevels s) s + 43) ≤
      (2 ^ 51 - 2 ^ 49) + 2 ^ 30 + ((210 * indexLevels s + 11858) / 128 + 1591) * s := by
  have hD := indexLevels_le_deep hs
  unfold listIndexPrice
  generalize 210 * indexLevels s + 11858 = X
  have hk : s * X / 128 ≤ X / 128 * s + s := by
    have hX : X ≤ 128 * (X / 128) + 127 := by omega
    have : s * X ≤ 128 * (X / 128 * s + s) := by nlinarith
    omega
  have hn := nodeBudget_le_deep G.program hD s
  have hc := nodeConstDeep_le
  rw [nodeExtractorOf_price]
  have e : (X / 128 + 1591) * s = X / 128 * s + 1591 * s := by ring
  rw [e]
  omega

/-- **The extraction time bounds the extractor's work**: the preparation's price on a raw output
of size at most `size`, the salted tree extractor's budget at `proofs` nodes, the records writer's
on as many nodes, the records checker's at the records' bound and `40`, from one proof on. -/
theorem extraction_le (G : SaltedGuest) {proofs size : ℕ} (r : Recursion.ErasureTree.RawOutput)
    (hp1 : 0 < proofs) (hp : proofs < 2 ^ 92) (hs : (encodeValue r).size ≤ size)
    (hsize : size < 2 ^ 124)
    (hprep : Prepare.preparationPrice r ≤ 2700 * (encodeValue r).size + 300000) :
    Prepare.preparationPrice r +
        saltedTreeBudget G (nodeExtractorOf G acceptedProofSize) decoderBound (2 ^ 20) proofs
          (encodeValue r).size +
        writerBudget proofs + checkerBudget (recordsBound proofs size) + 40 ≤
      extractionTime proofs size := by
  set s := (encodeValue r).size
  have hsz := sizePart_le G (lt_of_le_of_lt hs hsize)
  have hch := childDecodingPrice_le G (lt_of_le_of_lt hs hsize)
  have hW : limbCount (recordsBound proofs size) ≤ 2 := by
    rw [limbs_le_iff (by norm_num)]
    unfold recordsBound
    have h1 : 10 * 2 ^ 22 * proofs ≤ 10 * 2 ^ 22 * 2 ^ 92 := Nat.mul_le_mul_left _ hp.le
    have e2 : (2 : ℕ) ^ (64 * 2) = 16 * 2 ^ 124 := by
      rw [show (16 : ℕ) = 2 ^ 4 from rfl, ← pow_add]
    have e3 : (10 : ℕ) * 2 ^ 22 * 2 ^ 92 ≤ 2 ^ 124 := by norm_num
    omega
  have hc : checkerBudget (recordsBound proofs size) ≤ 192 * (recordsBound proofs size + 5) := by
    unfold checkerBudget
    generalize recordsBound proofs size = W at hW ⊢
    calc 64 * (W + 5) * (limbCount W + 1) ≤ 64 * (W + 5) * 3 :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 192 * (W + 5) := by ring
  have hws : walkStepPrice proofs ≤ 2800 := by
    have : limbCount proofs ≤ 2 := by
      rw [limbs_le_iff (by norm_num)]
      calc proofs < 2 ^ 92 := hp
        _ < 2 ^ (64 * 2) := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
    unfold walkStepPrice
    omega
  have hwm : walkStepPrice proofs * proofs ≤ 2800 * proofs :=
    Nat.mul_le_mul_right _ hws
  generalize hCd : childDecodingPrice G (nodeExtractorOf G acceptedProofSize) decoderBound (2 ^ 20) s
    = c at hch
  have hB : decoderBound = 2 ^ 51 := rfl
  rw [hB] at hch
  have hm : c * (proofs - 1) ≤ (2 ^ 51 + (2 ^ 51 - 2 ^ 49) + 2 ^ 40) * (proofs - 1) :=
    Nat.mul_le_mul_right _ hch
  have hroot : rootDecodingPrice (nodeExtractorOf G acceptedProofSize) decoderBound s =
      (nodeExtractorOf G acceptedProofSize).price (indexLevels s) s + decoderBound + 43 := by
    simp only [rootDecodingPrice]
  -- the size's terms at the index's levels of `size`
  have hDs := indexLevels_mono hs
  have hX : (210 * indexLevels s + 11858) / 128 ≤ (210 * indexLevels size + 11858) / 128 :=
    Nat.div_le_div_right (by omega)
  set U := (210 * indexLevels size + 11858) / 128
  have hUs : ((210 * indexLevels s + 11858) / 128 + 1591) * s ≤ U * size + 1591 * size := by
    calc _ ≤ (U + 1591) * size := Nat.mul_le_mul (Nat.add_le_add_right hX 1591) hs
      _ = U * size + 1591 * size := by ring
  have hunit : sizeUnitPrice (indexLevels size) * size = U * size + 4900 * size := by
    unfold sizeUnitPrice; ring
  have hET : extractionTime proofs size =
      4362862139015168 * proofs + (U * size + 4900 * size) := by
    rw [extractionTime, hunit, hB]
    norm_num
  have hTB : saltedTreeBudget G (nodeExtractorOf G acceptedProofSize) decoderBound (2 ^ 20)
      proofs s = listIndexPrice s (indexLevels s) +
        rootDecodingPrice (nodeExtractorOf G acceptedProofSize) decoderBound s +
        childDecodingPrice G (nodeExtractorOf G acceptedProofSize) decoderBound (2 ^ 20) s *
          (proofs - 1) + walkStepPrice proofs * proofs +
        proofInputsNodePrice * proofs + 20 * s + 200 := rfl
  have hrb : recordsBound proofs size = 10 * 2 ^ 22 * proofs + 3 * size + 12 := rfl
  obtain ⟨p, rfl⟩ : ∃ p, proofs = p + 1 := ⟨proofs - 1, by omega⟩
  rw [hET, hTB, hCd, hroot, hB, writerBudget, proofInputsNodePrice]
  simp only [Nat.add_sub_cancel] at hm ⊢
  have e : (2 : ℕ) ^ 51 - 2 ^ 49 + 2 ^ 30 = 1688850934005760 := by norm_num
  rw [e] at hsz
  have e2 : (2 ^ 51 + (2 ^ 51 - 2 ^ 49) + 2 ^ 40 : ℕ) = 3941749185576960 := by norm_num
  rw [e2] at hm
  omega

end

end Recursion.Bounded
