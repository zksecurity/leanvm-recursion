/-
  Recursion.Theorems

  The end file: the end theorems against their statements, and their axioms.
-/

module

public import Recursion.Core
public import Recursion.Check

/-!
# The end theorems

`theorems` proves the end statements of `RecursionStatement`: the single-proof core at the
deployed Keccak (`SingleProofCore`) and the escape checker's decision (`EscapeCheckDecides`).
Their axioms are Lean's three.
-/

namespace Recursion

@[expose] public section

/-- **The end theorems.** -/
theorem theorems : SingleProofCore ∧ EscapeCheckDecides :=
  ⟨singleProofCore_holds, escapeCheckDecides_holds⟩

end
end Recursion

/-- info: 'Recursion.theorems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.theorems
