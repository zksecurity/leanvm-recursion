/-
  Recursion.ErasureTree.Figures

  The salted tree extractor's budget and the resulting bound at leanVM's largest shape, evaluated.
-/

module

public import Recursion.ErasureTree.Soundness
public import RecursionStatement.Salted.Figures
public import LeanVM.Cost.Bounds.Assembly

/-!
# The figures, evaluated

* `log2_bytecode_le`: a guest's bytecode has at most `2^34` words, so a deferred claim's point at
  most `34` coordinates;
* `saltedTreeBudget_le`: within the figures' bounds the budget is at most `figuresBudget`, the
  formula at the bounds' values, at an output of size at most `S ≤ 2^50`;
* **`saltedTreeBudgetFigures`**: `figuresBudget` evaluated at the three trees;
* `bound_le_63`, `bound_le_60`, `bound_le_58`: the bound of `saltedAggregationSoundness` at
  `S ≤ 2^64` bits and `e ≤ 3·2^62`, `3·2^65`, `3·2^67` evaluations;
* **`saltedFigures`**: the bounds of the three trees.
-/

namespace Recursion.ErasureTree

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Protocol Recursion.Salted Recursion.ErasureCost
open scoped ENNReal

public section

/-- A guest's bytecode has at most `2^34` words. -/
theorem log2_bytecode_le (G : SaltedGuest) : Nat.log2 G.bytecode.length ≤ 34 := by
  rw [SaltedGuest.bytecode, Bounds.bytecodeWords_length]
  have h := G.program.logSize_le
  unfold maxLogBytecode at h
  have hpos : 16 * 2 ^ G.program.logSize ≠ 0 := by positivity
  rw [← Nat.lt_succ_iff, Nat.log2_lt hpos]
  calc 16 * 2 ^ G.program.logSize ≤ 16 * 2 ^ 30 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
        (by norm_num) h)
    _ < 2 ^ Nat.succ 34 := by norm_num

theorem log2_le_of_le {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · exact (Nat.le_log2 (by omega)).2 (le_trans (Nat.log2_self_le (by omega)) h)

theorem indexLevels_le {size : ℕ} (h : size ≤ 2 ^ 50) : indexLevels size ≤ 51 := by
  unfold indexLevels
  have := log2_le_of_le (show size + 2 ≤ 2 ^ 50 + 2 by omega)
  have h50 : Nat.log2 (2 ^ 50 + 2) = 50 := by rw [Nat.log2_eq_iff (by norm_num)]; norm_num
  omega

/-- **The budget at the figures' bounds**: `n` distinct nodes, an output of size at most `S`. -/
@[expose] def figuresBudget (n S : ℕ) : ℕ :=
  250 * S + 2 * keccakBlockBudget + keyedIndexPrice S 51 1 + 19 +
    (statementDigestBudget (S / 6) (S / 5 + 1) + 2 ^ 54 + 2 ^ 57 + 43) +
    17 * visitPrice n (11 * 2 ^ 20 + 5 * 34 + 15 + 2 ^ 20) 1 +
    (16 * visitPrice n (11 * 2 ^ 20 + 5 * 34 + 15 + 2 ^ 20) 1 +
      (statementDigestBudget (2 ^ 20) 35 + 2 ^ 54 + 2 ^ 57 + 43)) * n + 108

/-- **Within the figures' bounds the budget is at most `figuresBudget`.** -/
theorem saltedTreeBudget_le (G : SaltedGuest) (X : NodeExtractor) {B C depth : ℕ}
    (hb : FiguresBounds X B C) (hd : depth < 2 ^ 64) (n : ℕ) {S size : ℕ} (hs : size ≤ S)
    (hS : S ≤ 2 ^ 50) : saltedTreeBudget G X B C depth n size ≤ figuresBudget n S := by
  obtain ⟨hB, hC, hXp, hXa, hXs⟩ := hb
  have hD := indexLevels_le (hs.trans hS)
  have hW : indexLimbs (indexLevels size) ≤ 1 := by unfold indexLimbs; omega
  have hlb := log2_bytecode_le G
  have hLd : limbCount depth ≤ 1 := by rw [limbs_le_iff (by norm_num)]; omega
  have hK : childKeySize G X C ≤ 11 * 2 ^ 20 + 5 * 34 + 15 + 2 ^ 20 := by
    unfold childKeySize; omega
  have hroot : rootDecodingPrice X B size ≤
      statementDigestBudget (S / 6) (S / 5 + 1) + 2 ^ 54 + 2 ^ 57 + 43 := by
    unfold rootDecodingPrice statementDigestBudget
    have := hXp _ size hD (hs.trans hS)
    have h6 : size / 6 ≤ S / 6 := Nat.div_le_div_right hs
    have h5 : size / 5 ≤ S / 5 := Nat.div_le_div_right hs
    gcongr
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
  unfold saltedTreeBudget figuresBudget
  gcongr

/-- **The salted tree extractor's budget at the figures.** -/
theorem saltedTreeBudgetFigures : SaltedTreeBudgetFigures := by
  intro G X B C depth hb hd
  refine ⟨fun size hs ↦ ?_, fun size hs ↦ ?_, fun size hs ↦ ?_⟩
  · refine (saltedTreeBudget_le G X hb hd 40 hs (by norm_num)).trans ?_
    unfold figuresBudget keyedIndexPrice preimageStepPrice statementDigestBudget visitPrice
      keccakBlockBudget
    norm_num
  · refine (saltedTreeBudget_le G X hb hd 273 hs (by norm_num)).trans ?_
    unfold figuresBudget keyedIndexPrice preimageStepPrice statementDigestBudget visitPrice
      keccakBlockBudget
    norm_num
  · refine (saltedTreeBudget_le G X hb hd 1300 hs le_rfl).trans ?_
    unfold figuresBudget keyedIndexPrice preimageStepPrice statementDigestBudget visitPrice
      keccakBlockBudget
    norm_num

/-- **The bound at `S ≤ 2^64` bits and `e ≤ 3·2^62` evaluations**: at most `2^-63`. -/
theorem bound_le_63 (S : ℕ) (e : ℝ≥0∞) (hS : S ≤ 2 ^ 64) (he : e ≤ 3 * 2 ^ 62) :
    2 * e * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) + 44 * e ^ 2 * 2⁻¹ ^ 256 + 8 * e ^ 2 * 2⁻¹ ^ 508 +
      4 * adviceBound S e ≤ 2⁻¹ ^ 63 := by
  have hS' : (S : ℝ≥0∞) ≤ 2 ^ 64 := by exact_mod_cast hS
  unfold adviceBound
  calc _ ≤ (2 * (3 * 2 ^ 62) * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) + 44 * (3 * 2 ^ 62) ^ 2 * 2⁻¹ ^ 256 +
        8 * (3 * 2 ^ 62) ^ 2 * (2⁻¹ ^ 256 * 2⁻¹ ^ 252) +
        4 * ((24 * (2 ^ 64 + 512) * (3 * 2 ^ 62) + 6) * 2⁻¹ ^ 256 +
          (24 * (2 ^ 64 + 512) + 16) * (3 * 2 ^ 62) ^ 2 * (2⁻¹ ^ 256 * 2⁻¹ ^ 256)) : ℝ≥0∞) := by
        rw [← pow_add, ← pow_add]
        gcongr
    _ ≤ 2⁻¹ ^ 63 := by
      rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
      simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_pow]
      norm_num

/-- **The bound at `S ≤ 2^64` bits and `e ≤ 3·2^65` evaluations**: at most `2^-60`. -/
theorem bound_le_60 (S : ℕ) (e : ℝ≥0∞) (hS : S ≤ 2 ^ 64) (he : e ≤ 3 * 2 ^ 65) :
    2 * e * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) + 44 * e ^ 2 * 2⁻¹ ^ 256 + 8 * e ^ 2 * 2⁻¹ ^ 508 +
      4 * adviceBound S e ≤ 2⁻¹ ^ 60 := by
  have hS' : (S : ℝ≥0∞) ≤ 2 ^ 64 := by exact_mod_cast hS
  unfold adviceBound
  calc _ ≤ (2 * (3 * 2 ^ 65) * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) + 44 * (3 * 2 ^ 65) ^ 2 * 2⁻¹ ^ 256 +
        8 * (3 * 2 ^ 65) ^ 2 * (2⁻¹ ^ 256 * 2⁻¹ ^ 252) +
        4 * ((24 * (2 ^ 64 + 512) * (3 * 2 ^ 65) + 6) * 2⁻¹ ^ 256 +
          (24 * (2 ^ 64 + 512) + 16) * (3 * 2 ^ 65) ^ 2 * (2⁻¹ ^ 256 * 2⁻¹ ^ 256)) : ℝ≥0∞) := by
        rw [← pow_add, ← pow_add]
        gcongr
    _ ≤ 2⁻¹ ^ 60 := by
      rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
      simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_pow]
      norm_num

/-- **The bound at `S ≤ 2^64` bits and `e ≤ 3·2^67` evaluations**: at most `2^-58`. -/
theorem bound_le_58 (S : ℕ) (e : ℝ≥0∞) (hS : S ≤ 2 ^ 64) (he : e ≤ 3 * 2 ^ 67) :
    2 * e * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) + 44 * e ^ 2 * 2⁻¹ ^ 256 + 8 * e ^ 2 * 2⁻¹ ^ 508 +
      4 * adviceBound S e ≤ 2⁻¹ ^ 58 := by
  have hS' : (S : ℝ≥0∞) ≤ 2 ^ 64 := by exact_mod_cast hS
  unfold adviceBound
  calc _ ≤ (2 * (3 * 2 ^ 67) * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) + 44 * (3 * 2 ^ 67) ^ 2 * 2⁻¹ ^ 256 +
        8 * (3 * 2 ^ 67) ^ 2 * (2⁻¹ ^ 256 * 2⁻¹ ^ 252) +
        4 * ((24 * (2 ^ 64 + 512) * (3 * 2 ^ 67) + 6) * 2⁻¹ ^ 256 +
          (24 * (2 ^ 64 + 512) + 16) * (3 * 2 ^ 67) ^ 2 * (2⁻¹ ^ 256 * 2⁻¹ ^ 256)) : ℝ≥0∞) := by
        rw [← pow_add, ← pow_add]
        gcongr
    _ ≤ 2⁻¹ ^ 58 := by
      rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
      simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_pow]
      norm_num

/-- **A figure from its budget and its bound**: an extractor's budget at the figure's outputs
with the adversary's budget, the checking's evaluations, the writer's and the entry's at most
`3·2^k`, and the bound at `3·2^k` at most `2^-boundLog`. -/
theorem saltedFiguresAt_of (nodes sizeLog boundLog k : ℕ)
    (hbud : ∀ (G : SaltedGuest) (X : NodeExtractor) (B C depth : ℕ), FiguresBounds X B C →
      depth < 2 ^ 64 → ∀ size, size ≤ 2 ^ sizeLog →
        saltedTreeBudget G X B C depth nodes size + 2 ^ 61 + writerBudget nodes + 16 ≤ 3 * 2 ^ k)
    (hbound : ∀ (S : ℕ) (e : ℝ≥0∞), S ≤ 2 ^ 64 → e ≤ 3 * 2 ^ k →
      2 * e * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) + 44 * e ^ 2 * 2⁻¹ ^ 256 + 8 * e ^ 2 * 2⁻¹ ^ 508 +
        4 * adviceBound S e ≤ 2⁻¹ ^ boundLog) :
    SaltedFiguresAt nodes sizeLog boundLog := by
  intro G hKS B C hdec X hX hb
  obtain ⟨ext, h⟩ := saltedAggregationSoundnessOfNodeExtractor G hKS B C hdec X hX
  refine ⟨ext, fun hyp A depth budget hd hbg hsize hS hcheck ↦ ?_⟩
  refine (h 1 hyp A depth nodes budget).trans (hbound _ _ hS ?_)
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

/-- **The figures.** -/
theorem saltedFigures : SaltedFigures := by
  have hT := saltedTreeBudgetFigures
  refine ⟨saltedFiguresAt_of 40 45 63 62 (fun G X B C depth hb hd size hs ↦ ?_)
      bound_le_63,
    saltedFiguresAt_of 273 48 60 65 (fun G X B C depth hb hd size hs ↦ ?_)
      bound_le_60,
    saltedFiguresAt_of 1300 50 58 67 (fun G X B C depth hb hd size hs ↦ ?_)
      bound_le_58⟩
  · have := (hT G X B C depth hb hd).1 size hs; unfold writerBudget; omega
  · have := (hT G X B C depth hb hd).2.1 size hs; unfold writerBudget; omega
  · have := (hT G X B C depth hb hd).2.2 size hs; unfold writerBudget; omega

end

end Recursion.ErasureTree
