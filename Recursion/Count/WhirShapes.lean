/-
  Recursion.Count.WhirShapes

  The pruning's price at every WHIR level of every admissible ladder, decided.
-/

module

public import Recursion.Count.WhirShapeDefs

/-!
# The WHIR levels at every admissible shape

At each of the `60` admissible shapes (`16 ≤ μ ≤ 30`, `1 ≤ R ≤ 4`), one `decide +kernel` each:
every level of the ladder is a `WhirLevelOk` level folding at most `6` variables
(**`whirShapeOkB_of_admissible`**). The checks evaluate only the certificates, the ladder, the
extractor's parameter search and the bounds' definitions, none of their proofs
(`Recursion/Count/WhirShapesFirewall.lean`).
-/

namespace Recursion.Steps

open LeanVM.Parameters

public section

theorem whirShapeOk_16_1 : whirShapeOkB 16 1 = true := by decide +kernel
theorem whirShapeOk_16_2 : whirShapeOkB 16 2 = true := by decide +kernel
theorem whirShapeOk_16_3 : whirShapeOkB 16 3 = true := by decide +kernel
theorem whirShapeOk_16_4 : whirShapeOkB 16 4 = true := by decide +kernel
theorem whirShapeOk_17_1 : whirShapeOkB 17 1 = true := by decide +kernel
theorem whirShapeOk_17_2 : whirShapeOkB 17 2 = true := by decide +kernel
theorem whirShapeOk_17_3 : whirShapeOkB 17 3 = true := by decide +kernel
theorem whirShapeOk_17_4 : whirShapeOkB 17 4 = true := by decide +kernel
theorem whirShapeOk_18_1 : whirShapeOkB 18 1 = true := by decide +kernel
theorem whirShapeOk_18_2 : whirShapeOkB 18 2 = true := by decide +kernel
theorem whirShapeOk_18_3 : whirShapeOkB 18 3 = true := by decide +kernel
theorem whirShapeOk_18_4 : whirShapeOkB 18 4 = true := by decide +kernel
theorem whirShapeOk_19_1 : whirShapeOkB 19 1 = true := by decide +kernel
theorem whirShapeOk_19_2 : whirShapeOkB 19 2 = true := by decide +kernel
theorem whirShapeOk_19_3 : whirShapeOkB 19 3 = true := by decide +kernel
theorem whirShapeOk_19_4 : whirShapeOkB 19 4 = true := by decide +kernel
theorem whirShapeOk_20_1 : whirShapeOkB 20 1 = true := by decide +kernel
theorem whirShapeOk_20_2 : whirShapeOkB 20 2 = true := by decide +kernel
theorem whirShapeOk_20_3 : whirShapeOkB 20 3 = true := by decide +kernel
theorem whirShapeOk_20_4 : whirShapeOkB 20 4 = true := by decide +kernel
theorem whirShapeOk_21_1 : whirShapeOkB 21 1 = true := by decide +kernel
theorem whirShapeOk_21_2 : whirShapeOkB 21 2 = true := by decide +kernel
theorem whirShapeOk_21_3 : whirShapeOkB 21 3 = true := by decide +kernel
theorem whirShapeOk_21_4 : whirShapeOkB 21 4 = true := by decide +kernel
theorem whirShapeOk_22_1 : whirShapeOkB 22 1 = true := by decide +kernel
theorem whirShapeOk_22_2 : whirShapeOkB 22 2 = true := by decide +kernel
theorem whirShapeOk_22_3 : whirShapeOkB 22 3 = true := by decide +kernel
theorem whirShapeOk_22_4 : whirShapeOkB 22 4 = true := by decide +kernel
theorem whirShapeOk_23_1 : whirShapeOkB 23 1 = true := by decide +kernel
theorem whirShapeOk_23_2 : whirShapeOkB 23 2 = true := by decide +kernel
theorem whirShapeOk_23_3 : whirShapeOkB 23 3 = true := by decide +kernel
theorem whirShapeOk_23_4 : whirShapeOkB 23 4 = true := by decide +kernel
theorem whirShapeOk_24_1 : whirShapeOkB 24 1 = true := by decide +kernel
theorem whirShapeOk_24_2 : whirShapeOkB 24 2 = true := by decide +kernel
theorem whirShapeOk_24_3 : whirShapeOkB 24 3 = true := by decide +kernel
theorem whirShapeOk_24_4 : whirShapeOkB 24 4 = true := by decide +kernel
theorem whirShapeOk_25_1 : whirShapeOkB 25 1 = true := by decide +kernel
theorem whirShapeOk_25_2 : whirShapeOkB 25 2 = true := by decide +kernel
theorem whirShapeOk_25_3 : whirShapeOkB 25 3 = true := by decide +kernel
theorem whirShapeOk_25_4 : whirShapeOkB 25 4 = true := by decide +kernel
theorem whirShapeOk_26_1 : whirShapeOkB 26 1 = true := by decide +kernel
theorem whirShapeOk_26_2 : whirShapeOkB 26 2 = true := by decide +kernel
theorem whirShapeOk_26_3 : whirShapeOkB 26 3 = true := by decide +kernel
theorem whirShapeOk_26_4 : whirShapeOkB 26 4 = true := by decide +kernel
theorem whirShapeOk_27_1 : whirShapeOkB 27 1 = true := by decide +kernel
theorem whirShapeOk_27_2 : whirShapeOkB 27 2 = true := by decide +kernel
theorem whirShapeOk_27_3 : whirShapeOkB 27 3 = true := by decide +kernel
theorem whirShapeOk_27_4 : whirShapeOkB 27 4 = true := by decide +kernel
theorem whirShapeOk_28_1 : whirShapeOkB 28 1 = true := by decide +kernel
theorem whirShapeOk_28_2 : whirShapeOkB 28 2 = true := by decide +kernel
theorem whirShapeOk_28_3 : whirShapeOkB 28 3 = true := by decide +kernel
theorem whirShapeOk_28_4 : whirShapeOkB 28 4 = true := by decide +kernel
theorem whirShapeOk_29_1 : whirShapeOkB 29 1 = true := by decide +kernel
theorem whirShapeOk_29_2 : whirShapeOkB 29 2 = true := by decide +kernel
theorem whirShapeOk_29_3 : whirShapeOkB 29 3 = true := by decide +kernel
theorem whirShapeOk_29_4 : whirShapeOkB 29 4 = true := by decide +kernel
theorem whirShapeOk_30_1 : whirShapeOkB 30 1 = true := by decide +kernel
theorem whirShapeOk_30_2 : whirShapeOkB 30 2 = true := by decide +kernel
theorem whirShapeOk_30_3 : whirShapeOkB 30 3 = true := by decide +kernel
theorem whirShapeOk_30_4 : whirShapeOkB 30 4 = true := by decide +kernel

/-- **Every level of every admissible ladder** is a `WhirLevelOk` level folding at most `6`
variables. -/
theorem whirShapeOkB_of_admissible {μ R : ℕ} (h : Whir.Admissible μ R) : whirShapeOkB μ R = true := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [Whir.minLogStack, Whir.maxLogStack] at h1 h2
  have hR : R = 1 ∨ R = 2 ∨ R = 3 ∨ R = 4 := by omega
  rcases (show μ = 16 ∨ μ = 17 ∨ μ = 18 ∨ μ = 19 ∨ μ = 20 ∨ μ = 21 ∨ μ = 22 ∨ μ = 23 ∨ μ = 24 ∨
      μ = 25 ∨ μ = 26 ∨ μ = 27 ∨ μ = 28 ∨ μ = 29 ∨ μ = 30 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hR with rfl | rfl | rfl | rfl
  · exact whirShapeOk_16_1
  · exact whirShapeOk_16_2
  · exact whirShapeOk_16_3
  · exact whirShapeOk_16_4
  · exact whirShapeOk_17_1
  · exact whirShapeOk_17_2
  · exact whirShapeOk_17_3
  · exact whirShapeOk_17_4
  · exact whirShapeOk_18_1
  · exact whirShapeOk_18_2
  · exact whirShapeOk_18_3
  · exact whirShapeOk_18_4
  · exact whirShapeOk_19_1
  · exact whirShapeOk_19_2
  · exact whirShapeOk_19_3
  · exact whirShapeOk_19_4
  · exact whirShapeOk_20_1
  · exact whirShapeOk_20_2
  · exact whirShapeOk_20_3
  · exact whirShapeOk_20_4
  · exact whirShapeOk_21_1
  · exact whirShapeOk_21_2
  · exact whirShapeOk_21_3
  · exact whirShapeOk_21_4
  · exact whirShapeOk_22_1
  · exact whirShapeOk_22_2
  · exact whirShapeOk_22_3
  · exact whirShapeOk_22_4
  · exact whirShapeOk_23_1
  · exact whirShapeOk_23_2
  · exact whirShapeOk_23_3
  · exact whirShapeOk_23_4
  · exact whirShapeOk_24_1
  · exact whirShapeOk_24_2
  · exact whirShapeOk_24_3
  · exact whirShapeOk_24_4
  · exact whirShapeOk_25_1
  · exact whirShapeOk_25_2
  · exact whirShapeOk_25_3
  · exact whirShapeOk_25_4
  · exact whirShapeOk_26_1
  · exact whirShapeOk_26_2
  · exact whirShapeOk_26_3
  · exact whirShapeOk_26_4
  · exact whirShapeOk_27_1
  · exact whirShapeOk_27_2
  · exact whirShapeOk_27_3
  · exact whirShapeOk_27_4
  · exact whirShapeOk_28_1
  · exact whirShapeOk_28_2
  · exact whirShapeOk_28_3
  · exact whirShapeOk_28_4
  · exact whirShapeOk_29_1
  · exact whirShapeOk_29_2
  · exact whirShapeOk_29_3
  · exact whirShapeOk_29_4
  · exact whirShapeOk_30_1
  · exact whirShapeOk_30_2
  · exact whirShapeOk_30_3
  · exact whirShapeOk_30_4

end

end Recursion.Steps
