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

/-- **The bad challenges of a seeded verifier with a computed doom are rare**: at every reachable
boundary, the share of the challenges that are bad on it, discounted by the proof of work before
the group, is at most `2^-128`. -/
theorem badChallenges_rare_of {V : SeededVerifier}
    {dm : Doom.CandSource V.prog → Doom.DoomTail V.prog → List Ev → Bool}
    (F : Density.ComputedDoom V dm) : BadChallengesDensity V := by
  intro h p hr hb hp
  by_cases hT : Density.TailAtD V.prog V.program dm h
  · exact Density.whirDensity F h p hr hb hp hT
  · exact Density.frontDensity F h p hr hb hp ((F.split h hr).resolve_right hT) hT

/-- **leanVM's computed doom** is a computed doom of leanVM's verifier, with leanVM's
specification at a family of candidates (`frontSpec`). -/
theorem leanVmComputedDoom (prog : LeanIsaProgram) (input : PublicInput) :
    Density.ComputedDoom (seededLeanVm prog input) (Doom.leanVmWith deployedSegments prog input) where
  dm_iff h hr := leanVmDoomDecides prog input h hr
  doom_nil := Doom.leanVmCert_D_nil
  grind_le _ hr := LeanVM.Protocol.EndToEnd.Sound.grindBits_le_of_reachable _ _ hr
  front Cl hCl := ⟨Density.frontSpec prog input Cl hCl, Density.decides_frontSpecWith prog input Cl hCl⟩
  split h hr := Density.doom_split prog input h hr

/-- **The bad challenges are rare**: at every reachable boundary, the share of the challenges that
are bad on it, discounted by the proof of work before the group, is at most `2^-128`. -/
theorem badChallenges_rare (prog : LeanIsaProgram) (input : PublicInput) :
    BadChallengesDensity (seededLeanVm prog input) :=
  badChallenges_rare_of (leanVmComputedDoom prog input)

end
end Recursion
