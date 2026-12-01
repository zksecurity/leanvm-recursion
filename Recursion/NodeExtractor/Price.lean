/-
  Recursion.NodeExtractor.Price

  The node extractor's price, linear in the size of a proof's openings.
-/

module

public import Recursion.NodeExtractor.NodeCost

/-!
# The node extractor's price

* `whirPrice_linear`, `nodePrice_linear`: the WHIR verification's price has `1589` steps a unit of
  the openings' size `L` (`1589 = 7 · 227`: seven query phases of at most `226` openings, each a
  leaf index compared at its limbs), and the node extractor's adds `1` step per unit for the
  per-proof index (`1590`);
* `frontPrice_mono`: the front's price grows with the bytecode's length.
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Semantics Recursion.Salted Recursion.ErasureCost

@[expose] public section

theorem whirPrice_linear (n Hc L : ℕ) : whirPrice n Hc L = whirPrice n Hc 0 + 1589 * L := by
  unfold whirPrice levelsPrice levelMidPrice levelFinPrice midStepPrice finStepPrice queryPrice
    openPhasePrice
  ring

theorem nodePrice_linear (BL D W ℓ L : ℕ) :
    nodePrice BL D W ℓ L = nodePrice BL D W ℓ 0 + 1590 * L := by
  unfold nodePrice replayPrice
  rw [whirPrice_linear _ _ L]
  ring

theorem frontPrice_mono {BL BL' r : ℕ} (h : BL ≤ BL') : frontPrice BL r ≤ frontPrice BL' r := by
  unfold frontPrice readSizesPrice afterSizesPrice afterCommitPrice busPrice
  gcongr

end

end Recursion.NodeExtractor
