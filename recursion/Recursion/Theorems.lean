/-
  Recursion.Theorems

  The end file: the end theorems against their statements, and their axioms.
-/

module

public import Recursion.Core
public import Recursion.Check
public import Recursion.Tree

/-!
# The end theorems

`theorems` proves the end statements of `RecursionStatement`: the single-proof core at the
deployed Keccak (`SingleProofCore`), the escape checker's decision (`EscapeCheckDecides`), soundness
across recursion levels (`TreeSoundness`), the application statement (`ApplicationSoundness`) and
the bound with advantages (`TreeBound`).
Their axioms are Lean's three.
-/

namespace Recursion

@[expose] public section

/-- **The end theorems.** -/
theorem theorems : SingleProofCore ∧ EscapeCheckDecides ∧ TreeSoundness ∧ ApplicationSoundness ∧
    TreeBound :=
  ⟨singleProofCore_holds, escapeCheckDecides_holds, treeSoundness_holds,
    applicationSoundness_holds, treeBound_holds⟩

end
end Recursion

/-- info: 'Recursion.theorems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.theorems
