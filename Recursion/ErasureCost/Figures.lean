/-
  Recursion.ErasureCost.Figures

  The prices of the erasure extractor's parts at leanVM's largest admissible shape.
-/

module

public import RecursionStatement.ErasureCost
public import Statement.LeanVmVerifier

/-!
# The figures at the largest shape

leanVM's largest admissible shape is a stack of `2^30` rows at the rate exponent `4`. Its ladder
(`ladderShape_30_4`) has six levels, of folds `6, 4, 4, 4, 4, 4` and rate exponents
`4, 7, 10, 13, 16, 19`, so the codes `(κ_i, R_i)` with `κ_i = 30 − Σ_{t ≤ i} fold_t` are
`(24, 4)`, `(20, 7)`, `(16, 10)`, `(12, 13)`, `(8, 16)`, `(4, 19)`, and level `i` has
`2^fold_i` lanes. The prices of the formulas of `RecursionStatement/ErasureCost.lean` at these
codes, evaluated by the kernel:

* the locator of a level (`locatorPrice_24_4`, …);
* the decoding of one limb (`decodeLimbPrice_24_4`, …);
* the marked inversions of the six committed words, of heights `κ_i + R_i` (`28` to `23`) and
  leaves of `64` words at level `0` and `48` later, through a preimage index of `D` levels
  (`markedInversions_28`, `_39`, `_41`).
-/

namespace Recursion.ErasureCost

open LeanVM.Parameters

public section

/-- **The ladder of the largest shape**: folds and rate exponents. -/
theorem ladderShape_30_4 :
    Whir.ladderShape 30 4 = [(6, 4), (4, 7), (4, 10), (4, 13), (4, 16), (4, 19)] := by decide

theorem locatorPrice_24_4 : locatorPrice 24 4 = 2960368280177 := by decide
theorem locatorPrice_20_7 : locatorPrice 20 7 = 588821153079 := by decide
theorem locatorPrice_16_10 : locatorPrice 16 10 = 246455013661 := by decide
theorem locatorPrice_12_13 : locatorPrice 12 13 = 117243388155 := by decide
theorem locatorPrice_8_16 : locatorPrice 8 16 = 56397711881 := by decide
theorem locatorPrice_4_19 : locatorPrice 4 19 = 27141615119 := by decide
theorem decodeLimbPrice_24_4 : decodeLimbPrice 24 4 = 776231458894 := by decide
theorem decodeLimbPrice_20_7 : decodeLimbPrice 20 7 = 336109507938 := by decide
theorem decodeLimbPrice_16_10 : decodeLimbPrice 16 10 = 160092066422 := by decide
theorem decodeLimbPrice_12_13 : decodeLimbPrice 12 13 = 77018808202 := by decide
theorem decodeLimbPrice_8_16 : decodeLimbPrice 8 16 = 37044586398 := by decide
theorem decodeLimbPrice_4_19 : decodeLimbPrice 4 19 = 17792256866 := by decide

/-- The six marked inversions through an index of `28` levels. -/
theorem markedInversions_28 :
    markedLeavesPrice (lookupPrice 28 1) 64 28 +
      markedLeavesPrice (lookupPrice 28 1) 48 27 +
      markedLeavesPrice (lookupPrice 28 1) 48 26 +
      markedLeavesPrice (lookupPrice 28 1) 48 25 +
      markedLeavesPrice (lookupPrice 28 1) 48 24 +
      markedLeavesPrice (lookupPrice 28 1) 48 23 =
      182171348238336 := by
  decide

/-- The six marked inversions through an index of `39` levels. -/
theorem markedInversions_39 :
    markedLeavesPrice (lookupPrice 39 1) 64 28 +
      markedLeavesPrice (lookupPrice 39 1) 48 27 +
      markedLeavesPrice (lookupPrice 39 1) 48 26 +
      markedLeavesPrice (lookupPrice 39 1) 48 25 +
      markedLeavesPrice (lookupPrice 39 1) 48 24 +
      markedLeavesPrice (lookupPrice 39 1) 48 23 =
      319586259959808 := by
  decide

/-- The six marked inversions through an index of `41` levels. -/
theorem markedInversions_41 :
    markedLeavesPrice (lookupPrice 41 1) 64 28 +
      markedLeavesPrice (lookupPrice 41 1) 48 27 +
      markedLeavesPrice (lookupPrice 41 1) 48 26 +
      markedLeavesPrice (lookupPrice 41 1) 48 25 +
      markedLeavesPrice (lookupPrice 41 1) 48 24 +
      markedLeavesPrice (lookupPrice 41 1) 48 23 =
      349270054010880 := by
  decide

end

end Recursion.ErasureCost
