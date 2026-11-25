/-
  Recursion.Split.SegTest

  The split-permutation bound for leanVM's doom at the two halves, for leanVM's guest.
-/

import Recursion.Split.Theorem
import Recursion.Seg.Sparse

/-!
# leanVM's doom at the two halves as a test

`Seg.leanVmSplitTest` is leanVM's doom at the two halves of the split experiment as a group test:
it reads at most `2^37` half queries per group, and its groups escape with probability at most
`2^-128` (`Seg.splitDoomSparse`). `guestHalvesSplitEscape` is `guestSplitGroupEscape` at it: in
the split experiment, an accepted proof of leanVM's guest whose listed history has a group leaving
leanVM's doom at the halves. This file is not a `module`: it imports `Recursion.Split.Theorem`.
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open scoped ENNReal

/-- **The split-permutation bound for leanVM's doom at the two halves**, for leanVM's guest. -/
theorem guestHalvesSplitEscape (A : SplitAdversary) (Q : ℕ)
    (hA : Common.QueryCostAtMost A halfCost Q) :
    Pr{let r ← splitExperiment A}[SplitEscape Guest.guestProgram r.2.1.1
        (Seg.leanVmSplitTest Guest.guestProgram r.2.1.1) r.1 r.2.2 r.2.1.2] ≤
      min 1 (eOrd (Q + 1012244) + (Q + 1012244 : ℕ) * aDisc (Q + 137439965716) +
        (Q + 1012244 : ℕ) * ((2 : ℝ≥0∞)⁻¹ ^ 128 + eCouple 12675 (Q + 137439991068)) / 2) :=
  guestSplitGroupEscape (Seg.leanVmSplitTest Guest.guestProgram) A Q hA

end Recursion.Split
