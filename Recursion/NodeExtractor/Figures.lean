/-
  Recursion.NodeExtractor.Figures

  The node extractor's prices evaluated, and the figures at the node extractor.
-/

module

public import Recursion.NodeExtractor.Soundness
public import Recursion.ErasureTree.Figures

/-!
# The figures at the node extractor

* `nodeBudget_le`: at an index of at most `51` levels, the node extractor's price at a proof's size
  `s` is at most `nodeConst + 1589 · s` (`1589 = 7 · 227`: seven query phases of at most `226`
  openings, each a leaf index compared at its limbs), and `nodeConst ≤ 2^54 - 1589 · 2^20`
  (`nodeConst_le`, by `decide`).
* `NodeFiguresBounds X B C`: the figures' bounds (`FiguresBounds`) with the node extractor's price
  at a proof's size `s` at most `2^54 + 2^11 · s` in place of `2^54`; the node extractor at an
  accepted size `S ≤ 2^20` meets them (`nodeExtractor_figuresBounds`).
* **`saltedNodeFigures`**: the figures of `SaltedFigures` (at most `2^-63` for trees of `40`
  distinct nodes on outputs of size at most `2^45`, `2^-60` for `273` on `2^48`, `2^-58` for
  `1,300` on `2^50`) at the node extractor `nodeExtractorOf G S`, for a bound `S ≤ 2^20` on the
  accepted proofs' size.
* **`saltedNodeProgramFigures`**: the same figures at `nodeExtractorOf G acceptedProofSize`, the
  bound on the accepted proofs' size proved (`acceptedWithin`, `acceptedProofSize_le`).
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Semantics Recursion.Salted Recursion.ErasureCost
open Recursion.ErasureTree
open scoped ENNReal

@[expose] public section

/-! ## The node extractor's price -/

theorem whirPrice_linear (n Hc L : ℕ) : whirPrice n Hc L = whirPrice n Hc 0 + 1589 * L := by
  unfold whirPrice levelsPrice levelMidPrice levelFinPrice midStepPrice finStepPrice queryPrice
    openPhasePrice
  ring

theorem nodePrice_linear (BL D W ℓ L : ℕ) :
    nodePrice BL D W ℓ L = nodePrice BL D W ℓ 0 + 1589 * L := by
  unfold nodePrice replayPrice
  rw [whirPrice_linear _ _ L]
  ring

theorem frontPrice_mono {BL BL' r : ℕ} (h : BL ≤ BL') : frontPrice BL r ≤ frontPrice BL' r := by
  unfold frontPrice readSizesPrice afterSizesPrice afterCommitPrice busPrice
  gcongr

/-- **The node extractor's price at a proof of size `0`**, at the largest shape: a bytecode of
`2^34` words, an index of `51` levels of one limb, a program of `2^30` instructions. -/
def nodeConst : ℕ := nodePrice (2 ^ 34) 51 1 30 0 + 13

theorem nodeConst_le : nodeConst + 1589 * 2 ^ 20 ≤ 2 ^ 54 := by
  unfold nodeConst
  decide

/-- **The node extractor's price** at an index of at most `51` levels is at most
`nodeConst + 1589 · s` at a proof's size `s`. -/
theorem nodeBudget_le (prog : LeanIsaProgram) {D : ℕ} (hD : D ≤ 51) (s : ℕ) :
    nodeBudget prog D s ≤ nodeConst + 1589 * s := by
  have hls := prog.logSize_le
  unfold maxLogBytecode at hls
  have hlen : (bytecodeWords prog).length = 16 * 2 ^ prog.logSize := by
    simp [bytecodeWords, List.length_flatMap]
    omega
  have hBL : (bytecodeWords prog).length ≤ 2 ^ 34 := by
    rw [hlen]
    have : 2 ^ prog.logSize ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hls
    omega
  have hW : Salted.indexLimbs D ≤ 1 := by unfold Salted.indexLimbs; omega
  unfold nodeBudget nodeConst
  rw [nodePrice_linear]
  have hp2 : 2 ^ prog.logSize ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hls
  have hm : nodePrice (bytecodeWords prog).length D (Salted.indexLimbs D) prog.logSize 0 ≤
      nodePrice (2 ^ 34) 51 1 30 0 := by
    have hf := frontPrice_mono (r := 0) hBL
    have hl := lookupPrice_mono hD hW
    have hw := whirPrice_mono' (n := 200)
      (Hc := nodeHashPrice D (Salted.indexLimbs D) + 10) (Hc' := nodeHashPrice 51 1 + 10)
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

/-! ## The figures' bounds at the node extractor -/

/-- **The figures' bounds at the node extractor**: `FiguresBounds` with the price at a proof's size
`s` at most `2^54 + 2^11 · s`. -/
def NodeFiguresBounds (X : NodeExtractor) (B C : ℕ) : Prop :=
  B ≤ 2 ^ 57 ∧ C ≤ 2 ^ 20 ∧ (∀ D s, D ≤ 51 → s ≤ 2 ^ 50 → X.price D s ≤ 2 ^ 54 + 2 ^ 11 * s) ∧
    (∀ D, D ≤ 51 → X.acceptedPrice D ≤ 2 ^ 54) ∧ X.acceptedSize ≤ 2 ^ 20

attribute [local irreducible] nodeProgramOf nodeBudget in
theorem nodeExtractor_figuresBounds (G : SaltedGuest) {B C S : ℕ} (hB : B ≤ 2 ^ 57)
    (hC : C ≤ 2 ^ 20) (hS : S ≤ 2 ^ 20) : NodeFiguresBounds (nodeExtractorOf G S) B C := by
  have hc := nodeConst_le
  refine ⟨hB, hC, fun D s hD _ ↦ ?_, fun D hD ↦ ?_, ?_⟩
  · rw [nodeExtractorOf_price]
    have := nodeBudget_le G.program hD s
    omega
  · rw [nodeExtractorOf_acceptedPrice]
    have := nodeBudget_le G.program hD S
    omega
  · rw [nodeExtractorOf_acceptedSize]; exact hS

/-! ## The tree extractor's budget -/

/-- **The budget at the node extractor's figures**: `figuresBudget` with the root's node extractor
at `2^54 + 2^11 · S`. -/
def nodeFiguresBudget (n S : ℕ) : ℕ :=
  250 * S + 2 * keccakBlockBudget + keyedIndexPrice S 51 1 + 19 +
    (statementDigestBudget (S / 6) (S / 5 + 1) + 2 ^ 54 + 2 ^ 11 * S + 2 ^ 57 + 43) +
    17 * visitPrice n (11 * 2 ^ 20 + 5 * 34 + 15 + 2 ^ 20) 1 +
    (16 * visitPrice n (11 * 2 ^ 20 + 5 * 34 + 15 + 2 ^ 20) 1 +
      (statementDigestBudget (2 ^ 20) 35 + 2 ^ 54 + 2 ^ 57 + 43)) * n + 108

theorem saltedTreeBudget_le' (G : SaltedGuest) (X : NodeExtractor) {B C depth : ℕ}
    (hb : NodeFiguresBounds X B C) (hd : depth < 2 ^ 64) (n : ℕ) {S size : ℕ} (hs : size ≤ S)
    (hS : S ≤ 2 ^ 50) : saltedTreeBudget G X B C depth n size ≤ nodeFiguresBudget n S := by
  obtain ⟨hB, hC, hXp, hXa, hXs⟩ := hb
  have hD := indexLevels_le (hs.trans hS)
  have hW : indexLimbs (indexLevels size) ≤ 1 := by unfold indexLimbs; omega
  have hlb := log2_bytecode_le G
  have hLd : limbCount depth ≤ 1 := by rw [limbs_le_iff (by norm_num)]; omega
  have hK : childKeySize G X C ≤ 11 * 2 ^ 20 + 5 * 34 + 15 + 2 ^ 20 := by
    unfold childKeySize; omega
  have hroot : rootDecodingPrice X B size ≤
      statementDigestBudget (S / 6) (S / 5 + 1) + 2 ^ 54 + 2 ^ 11 * S + 2 ^ 57 + 43 := by
    have hp := hXp _ size hD (hs.trans hS)
    have h6 : size / 6 ≤ S / 6 := Nat.div_le_div_right hs
    have h5 : size / 5 ≤ S / 5 := Nat.div_le_div_right hs
    have h11 : 2 ^ 11 * size ≤ 2 ^ 11 * S := Nat.mul_le_mul_left _ hs
    have hsd : statementDigestBudget (size / 6) (size / 5 + 1) ≤
        statementDigestBudget (S / 6) (S / 5 + 1) := by
      unfold statementDigestBudget
      gcongr
    unfold rootDecodingPrice
    omega
  have hchild : childDecodingPrice G X B C size ≤
      statementDigestBudget (2 ^ 20) 35 + 2 ^ 54 + 2 ^ 57 + 43 := by
    unfold childDecodingPrice statementDigestBudget
    have := hXa _ hD
    gcongr <;> omega
  have hidx : keyedIndexPrice size (indexLevels size) (indexLimbs (indexLevels size)) ≤
      keyedIndexPrice S 51 1 := by
    unfold keyedIndexPrice preimageStepPrice
    gcongr
  have hvis : visitPrice n (childKeySize G X C) (limbCount depth) ≤
      visitPrice n (11 * 2 ^ 20 + 5 * 34 + 15 + 2 ^ 20) 1 := by
    unfold visitPrice; gcongr
  unfold saltedTreeBudget nodeFiguresBudget
  gcongr

/-! ## The figures -/

/-- **Soundness of salted aggregation at a figure, at the node extractor**: `SaltedFiguresAt` at
`nodeExtractorOf G S` for a bound `S ≤ 2^20` on the accepted proofs' size, the decoder's bounds
`B ≤ 2^57` and `C ≤ 2^20`. -/
def SaltedNodeFiguresAt (nodes sizeLog boundLog : ℕ) : Prop :=
  ∀ G : SaltedGuest, G.KnowledgeSound → ∀ B C : ℕ, G.DecodesWithin B C → B ≤ 2 ^ 57 →
    C ≤ 2 ^ 20 → ∀ S : ℕ, AcceptedWithin G S → S ≤ 2 ^ 20 → ∃ extractor : MachineProgram,
    (∀ (P : MachineProgram) (budget : ℕ),
      let S := P.bitLength
      let e := (budget : ℝ≥0∞) / (1 : ℕ) + checkEvaluations G P budget
      Pr[salt | ∃ r ∈ P.recordsOutput G budget salt, WinsCollision G salt r.collisions] ≤
          collisionBound S e ∧
        Pr[salt | ∃ r ∈ P.recordsOutput G budget salt, WinsProof G salt r.proofs] ≤
          zeroTestBound proofError S e ∧
        Pr[salt | ∃ r ∈ P.recordsOutput G budget salt, WinsBatching G salt r.batchings] ≤
          zeroTestBound batchingError S e ∧
        Pr[salt | ∃ r ∈ P.recordsOutput G budget salt, WinsMembership G salt r.matrices] ≤
          zeroTestBound membershipError S e) →
    ∀ (A : MachineProgram) (depth budget : ℕ), depth < 2 ^ 64 → budget ≤ 2 ^ 60 →
      (∀ salt output, A.outputWithinBudget budget (encodeValue (saltInput G salt)) = some output →
        output.size ≤ 2 ^ sizeLog) →
      A.bitLength + reductionBits extractor depth ≤ 2 ^ 64 →
      checkEvaluations G (reductionProgram A extractor depth)
          (saltedReductionBudget G (nodeExtractorOf G S) B C A depth nodes budget) ≤ 2 ^ 60 →
      Pr[salt | ∃ o ∈ A.treeOutput budget (saltInput G salt), SaltedRootAccepted G salt o ∧
          ¬ ClaimsHeldAt G salt depth o ∧ ¬ BreaksAwarenessAt G salt depth o ∧
          AtMostDistinctNodes nodes (saltedTree G (seedOfSalt G.program salt) depth o)] ≤
        2⁻¹ ^ boundLog

theorem saltedNodeFiguresAt_of (nodes sizeLog boundLog k : ℕ)
    (hbud : ∀ (G : SaltedGuest) (X : NodeExtractor) (B C depth : ℕ), NodeFiguresBounds X B C →
      depth < 2 ^ 64 → ∀ size, size ≤ 2 ^ sizeLog →
        saltedTreeBudget G X B C depth nodes size + 2 ^ 61 + writerBudget nodes + 16 ≤ 3 * 2 ^ k)
    (hbound : ∀ (S : ℕ) (e : ℝ≥0∞), S ≤ 2 ^ 64 → e ≤ 3 * 2 ^ k →
      2 * e * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) + 44 * e ^ 2 * 2⁻¹ ^ 256 + 8 * e ^ 2 * 2⁻¹ ^ 508 +
        4 * adviceBound S e ≤ 2⁻¹ ^ boundLog) :
    SaltedNodeFiguresAt nodes sizeLog boundLog := by
  intro G hKS B C hdec hB hC S hacc hS
  have hb := nodeExtractor_figuresBounds G hB hC hS
  set X := nodeExtractorOf G S
  obtain ⟨ext, h⟩ := saltedAggregationSoundnessOfNodeExtractor G hKS B C hdec X
    (nodeExtractorOf_extracts G S hacc)
  refine ⟨ext, fun hyp A depth budget hd hbg hsize hSb hcheck ↦ ?_⟩
  refine (h 1 hyp A depth nodes budget).trans (hbound _ _ hSb ?_)
  have hon : saltedExtractorBudgetOn G X B C A depth nodes budget ≤
      3 * 2 ^ k - 2 ^ 61 - writerBudget nodes - 16 := by
    unfold saltedExtractorBudgetOn
    refine Finset.sup_le fun salt _ ↦ ?_
    rcases hA : A.outputWithinBudget budget (encodeValue (saltInput G salt)) with _ | output
    · simp
    · simp only [Option.map_some, Option.getD_some]
      have := hbud G X B C depth hb hd output.size (hsize salt output hA)
      omega
  have hbud0 := hbud G X B C depth hb hd 0 (Nat.zero_le _)
  have hN : saltedReductionBudget G X B C A depth nodes budget +
      checkEvaluations G (reductionProgram A ext depth)
        (saltedReductionBudget G X B C A depth nodes budget) ≤ 3 * 2 ^ k := by
    have : (2 : ℕ) ^ 61 = 2 * 2 ^ 60 := by norm_num
    have hrb : saltedReductionBudget G X B C A depth nodes budget ≤ 3 * 2 ^ k - 2 ^ 60 := by
      unfold saltedReductionBudget
      omega
    omega
  calc ((saltedReductionBudget G X B C A depth nodes budget : ℕ) : ℝ≥0∞) / ((1 : ℕ) : ℝ≥0∞) +
        (checkEvaluations G (reductionProgram A ext depth)
          (saltedReductionBudget G X B C A depth nodes budget) : ℝ≥0∞)
      = ((saltedReductionBudget G X B C A depth nodes budget +
          checkEvaluations G (reductionProgram A ext depth)
            (saltedReductionBudget G X B C A depth nodes budget) : ℕ) : ℝ≥0∞) := by
        rw [Nat.cast_one, div_one, Nat.cast_add]
    _ ≤ ((3 * 2 ^ k : ℕ) : ℝ≥0∞) := Nat.cast_le.2 hN
    _ = 3 * 2 ^ k := by push_cast; rfl

/-- **The figures at the node extractor.** -/
def SaltedNodeFigures : Prop :=
  SaltedNodeFiguresAt 40 45 63 ∧ SaltedNodeFiguresAt 273 48 60 ∧ SaltedNodeFiguresAt 1300 50 58

theorem saltedNodeFigures : SaltedNodeFigures := by
  refine ⟨saltedNodeFiguresAt_of 40 45 63 62 (fun G X B C depth hb hd size hs ↦ ?_) bound_le_63,
    saltedNodeFiguresAt_of 273 48 60 65 (fun G X B C depth hb hd size hs ↦ ?_) bound_le_60,
    saltedNodeFiguresAt_of 1300 50 58 67 (fun G X B C depth hb hd size hs ↦ ?_) bound_le_58⟩
  · have h := (saltedTreeBudget_le' G X hb hd 40 hs (by norm_num)).trans
      (show nodeFiguresBudget 40 (2 ^ 45) ≤ 9 * 2 ^ 60 by
        unfold nodeFiguresBudget keyedIndexPrice preimageStepPrice
          statementDigestBudget visitPrice keccakBlockBudget
        norm_num)
    unfold writerBudget; omega
  · have h := (saltedTreeBudget_le' G X hb hd 273 hs (by norm_num)).trans
      (show nodeFiguresBudget 273 (2 ^ 48) ≤ 2 ^ 66 by
        unfold nodeFiguresBudget keyedIndexPrice preimageStepPrice
          statementDigestBudget visitPrice keccakBlockBudget
        norm_num)
    unfold writerBudget; omega
  · have h := (saltedTreeBudget_le' G X hb hd 1300 hs le_rfl).trans
      (show nodeFiguresBudget 1300 (2 ^ 50) ≤ 9 * 2 ^ 65 by
        unfold nodeFiguresBudget keyedIndexPrice preimageStepPrice
          statementDigestBudget visitPrice keccakBlockBudget
        norm_num)
    unfold writerBudget; omega

/-- **Soundness of salted aggregation at a figure, at the node extractor program**:
`SaltedFiguresAt` at `nodeExtractorOf G acceptedProofSize`, the decoder's bounds `B ≤ 2^57` and
`C ≤ 2^20`. -/
def SaltedNodeProgramFiguresAt (nodes sizeLog boundLog : ℕ) : Prop :=
  ∀ G : SaltedGuest, G.KnowledgeSound → ∀ B C : ℕ, G.DecodesWithin B C → B ≤ 2 ^ 57 →
    C ≤ 2 ^ 20 → ∃ extractor : MachineProgram,
    (∀ (P : MachineProgram) (budget : ℕ),
      let S := P.bitLength
      let e := (budget : ℝ≥0∞) / (1 : ℕ) + checkEvaluations G P budget
      Pr[salt | ∃ r ∈ P.recordsOutput G budget salt, WinsCollision G salt r.collisions] ≤
          collisionBound S e ∧
        Pr[salt | ∃ r ∈ P.recordsOutput G budget salt, WinsProof G salt r.proofs] ≤
          zeroTestBound proofError S e ∧
        Pr[salt | ∃ r ∈ P.recordsOutput G budget salt, WinsBatching G salt r.batchings] ≤
          zeroTestBound batchingError S e ∧
        Pr[salt | ∃ r ∈ P.recordsOutput G budget salt, WinsMembership G salt r.matrices] ≤
          zeroTestBound membershipError S e) →
    ∀ (A : MachineProgram) (depth budget : ℕ), depth < 2 ^ 64 → budget ≤ 2 ^ 60 →
      (∀ salt output, A.outputWithinBudget budget (encodeValue (saltInput G salt)) = some output →
        output.size ≤ 2 ^ sizeLog) →
      A.bitLength + reductionBits extractor depth ≤ 2 ^ 64 →
      checkEvaluations G (reductionProgram A extractor depth)
          (saltedReductionBudget G (nodeExtractorOf G acceptedProofSize) B C A depth nodes
            budget) ≤ 2 ^ 60 →
      Pr[salt | ∃ o ∈ A.treeOutput budget (saltInput G salt), SaltedRootAccepted G salt o ∧
          ¬ ClaimsHeldAt G salt depth o ∧ ¬ BreaksAwarenessAt G salt depth o ∧
          AtMostDistinctNodes nodes (saltedTree G (seedOfSalt G.program salt) depth o)] ≤
        2⁻¹ ^ boundLog

theorem saltedNodeProgramFiguresAt_of {nodes sizeLog boundLog : ℕ}
    (h : SaltedNodeFiguresAt nodes sizeLog boundLog) :
    SaltedNodeProgramFiguresAt nodes sizeLog boundLog :=
  fun G hKS B C hdec hB hC ↦ h G hKS B C hdec hB hC _ (acceptedWithin G) acceptedProofSize_le

/-- **The figures at the node extractor program.** -/
def SaltedNodeProgramFigures : Prop :=
  SaltedNodeProgramFiguresAt 40 45 63 ∧ SaltedNodeProgramFiguresAt 273 48 60 ∧
    SaltedNodeProgramFiguresAt 1300 50 58

theorem saltedNodeProgramFigures : SaltedNodeProgramFigures :=
  ⟨saltedNodeProgramFiguresAt_of saltedNodeFigures.1,
    saltedNodeProgramFiguresAt_of saltedNodeFigures.2.1,
    saltedNodeProgramFiguresAt_of saltedNodeFigures.2.2⟩

end

end Recursion.NodeExtractor
