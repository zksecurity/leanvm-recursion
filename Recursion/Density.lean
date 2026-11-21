/-
  Recursion.Density

  The bad challenges fixed by the root are rare: `BadChallengesDensity`, from the front phases'
  and the WHIR opening's bounds.
-/

module

public import RecursionStatement.BadChallenges
public import Recursion.Density.Front
public import Recursion.Density.WhirDensity

/-!
# The density of the bad challenges

Every reachable history is in the front phases (`FrontAt`), where the doom is a conjunction over
the stack's candidates, or inside the WHIR opening (`TailAt`) (`Recursion.Density.doom_split`).
In the front phases, the bad challenges of the readings with fewer listed columns are those that
revive a dead candidate of the history, and leanVM's specification at that family of candidates
bounds their share (`frontDensity`); in the opening, the fold rounds' exceptional set does not
depend on the listed columns, out-of-domain separation holds for the larger list, the tail reads
no word and the query groups open columns (`whirDensity`). Both bounds are leanVM's `2^-128`.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open scoped ENNReal

@[expose] public section

/-- **The bad challenges are rare**: at every reachable boundary, the share of the challenges that
are bad on it, discounted by the proof of work before the group, is at most `2^-128`. -/
theorem badChallenges_rare (prog : LeanIsaProgram) (input : PublicInput) :
    BadChallengesDensity (seededLeanVm prog input) := by
  intro h p hr hb hp
  by_cases hT : Density.TailAt prog input h
  · exact Density.whirDensity h p hr hb hp hT
  · exact Density.frontDensity prog input h p hr hb hp
      ((Density.doom_split prog input h hr).resolve_right hT) hT

end
end Recursion
