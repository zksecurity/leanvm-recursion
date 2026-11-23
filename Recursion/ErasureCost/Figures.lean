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
* the decoding of one limb (`decodeLimbPrice_24_4`, …), and of a level's lanes with the
  backward pass's reader of `15` a value (`levelDecodePrice_24_4`, …);
* the marked inversions of the six committed words, of heights `κ_i + R_i` (`28` to `23`) and
  leaves of `64` words at level `0` and `48` later, through an index of at most `2^28`, `2^39` and
  `2^41` entries (`markedInversions_28`, `_39`, `_41`);
* the backward pass's levels (`levelPrice_24_4`, …), each with a message of `2^κ` coefficients and
  the last with the residual's `16`, the levels together (`backwardPrice_30_4`), and with the six
  inversions through an index of at most `2^39` entries (`backwardTopPrice_30_4`).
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

/-- A level's lanes, the reader at `15` a value. -/
theorem levelDecodePrice_24_4 : levelDecodePrice 24 4 6 15 = 152120288702412 := by decide
theorem levelDecodePrice_20_7 : levelDecodePrice 20 7 4 15 = 16724006915170 := by decide
theorem levelDecodePrice_16_10 : levelDecodePrice 16 10 4 15 = 7930994789384 := by decide
theorem levelDecodePrice_12_13 : levelDecodePrice 12 13 4 15 = 3814153719718 := by decide
theorem levelDecodePrice_8_16 : levelDecodePrice 8 16 4 15 = 1834538331252 := by decide
theorem levelDecodePrice_4_19 : levelDecodePrice 4 19 4 15 = 881169975354 := by decide

/-- The six marked inversions through an index of at most `2^28` entries. -/
theorem markedInversions_28 :
    markedLeavesPrice (lookupPrice 28 1) 64 28 +
      markedLeavesPrice (lookupPrice 28 1) 48 27 +
      markedLeavesPrice (lookupPrice 28 1) 48 26 +
      markedLeavesPrice (lookupPrice 28 1) 48 25 +
      markedLeavesPrice (lookupPrice 28 1) 48 24 +
      markedLeavesPrice (lookupPrice 28 1) 48 23 =
      35240584151040 := by
  decide

/-- The six marked inversions through an index of at most `2^39` entries. -/
theorem markedInversions_39 :
    markedLeavesPrice (lookupPrice 39 1) 64 28 +
      markedLeavesPrice (lookupPrice 39 1) 48 27 +
      markedLeavesPrice (lookupPrice 39 1) 48 26 +
      markedLeavesPrice (lookupPrice 39 1) 48 25 +
      markedLeavesPrice (lookupPrice 39 1) 48 24 +
      markedLeavesPrice (lookupPrice 39 1) 48 23 =
      37228734578688 := by
  decide

/-- The six marked inversions through an index of at most `2^41` entries. -/
theorem markedInversions_41 :
    markedLeavesPrice (lookupPrice 41 1) 64 28 +
      markedLeavesPrice (lookupPrice 41 1) 48 27 +
      markedLeavesPrice (lookupPrice 41 1) 48 26 +
      markedLeavesPrice (lookupPrice 41 1) 48 25 +
      markedLeavesPrice (lookupPrice 41 1) 48 24 +
      markedLeavesPrice (lookupPrice 41 1) 48 23 =
      37590216474624 := by
  decide


/-- The levels of the backward pass. -/
theorem levelPrice_24_4 : levelPrice 24 4 6 64 16777216 = 163912859821867 := by decide
theorem levelPrice_20_7 : levelPrice 20 7 4 48 1048576 = 21263867214513 := by decide
theorem levelPrice_16_10 : levelPrice 16 10 4 48 65536 = 10063182737735 := by decide
theorem levelPrice_12_13 : levelPrice 12 13 4 48 4096 = 4811391855573 := by decide
theorem levelPrice_8_16 : levelPrice 8 16 4 48 256 = 2298730433427 := by decide
theorem levelPrice_4_19 : levelPrice 4 19 4 48 16 = 1096052594441 := by decide

/-- **The backward pass at the largest shape**: the six levels of the ladder of `2^30` rows at
the rate exponent `4`, leaves of `64` and then `48` words, a residual of `16` coefficients. -/
theorem backwardPrice_30_4 :
    backwardPrice 30 0 (Whir.ladderShape 30 4) [64, 48, 48, 48, 48, 48] 16 = 203446836276746 := by
  decide

/-- **The backward pass from the roots at the largest shape**, through an index of at most `2^39` entries,
the roots of heights `28` to `23`. -/
theorem backwardTopPrice_30_4 :
    backwardTopPrice 30 (lookupPrice 39 1) (Whir.ladderShape 30 4)
      [(28, 64), (27, 48), (26, 48), (25, 48), (24, 48), (23, 48)] 16 = 240675570855668 := by
  decide

end

end Recursion.ErasureCost
