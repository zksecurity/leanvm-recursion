/-
  Recursion.TreeProgram.Program

  The tree extractor's program.
-/

module

public import Recursion.TreeProgram.Tree

/-!
# The tree extractor's program

`treeExtractorProgram`: function `0` is the entry `treeEntryBody j`, which destructures the input
`encodeTreeExtractorInput L d s π` (a constructor of five fields: the guest program, the list, the
depth, the root statement and proof) and calls function `j = treeExtractorTopC.costIdx` (the
compiled `treeExtractorTop`, `Tree.lean`) on them; the other functions are the bodies the compiled
top needs (`treeExtractorTopC.costDeps`, sorted by index, all past `0`): leanVM's compiled extractor
on evaluations below its top, leanVM's compiled guest decoder, the extractor's top at indices of
its own (`Extractor.lean`), Keccak-256 over bytes, the digests and the tree. Its size is evaluated
in `Size.lean`.
-/

namespace Recursion.TreeProgram

open LeanVM.Cost

public section

/-- **The tree extractor's entry**: the input's five fields passed to function `j`. -/
@[expose] def treeEntryBody (j : ℕ) : Term :=
  .case (.position 0) [.call j [.position 0, .position 1, .position 2, .position 3, .position 4]]

/-- The program's bodies: the entry at `0`, then the compiled tree extractor's. -/
@[expose] def treeProgramBodies : List (ℕ × Term) :=
  (0, treeEntryBody treeExtractorTopC.costIdx) :: treeExtractorTopC.costDeps

theorem treeProgramBodies_eq :
    treeProgramBodies = (0, treeEntryBody treeExtractorTopC.costIdx) :: treeExtractorTopC.costDeps := by
  unfold treeProgramBodies; rfl

/-- **The tree extractor's program.** -/
@[expose] def treeExtractorProgram : MachineProgram := MachineProgram.ofList treeProgramBodies

end

end Recursion.TreeProgram
