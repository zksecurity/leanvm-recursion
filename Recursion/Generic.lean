/-
  Recursion.Generic

  The batching transcript with answers, at the deployed Keccak, is leanVM's.
-/

module

public import RecursionStatement.Generic
public import RecursionStatement.Games
public import Recursion.Total

/-!
# The batching transcript at the deployed Keccak

With every call answered, the batching transcript with answers (`obsAllWith`, `roundStepWith`,
`roundsWith`, `roundStateWith`) is leanVM's (`obsAll`, `rsStep`, `rsRun`, `rsSt`), and a bad round
with answers at Keccak-f[1600]'s is leanVM's `BadRound` (`badRoundWith_keccak`).
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Guest.Batch

@[expose] public section

theorem obsAllWith_keccak (sp : Sponge) (xs : List E) :
    obsAllWith keccakPermAnswers sp xs = some (obsAll sp xs) := by
  induction xs generalizing sp with
  | nil => rfl
  | cons x xs ih =>
    rw [obsAllWith, List.foldlM_cons, show keccakPermAnswers = fun s ↦ some (keccakF1600 s) from rfl,
      absorb_total]
    exact ih _

theorem squeeze_keccak (sp : Sponge) :
    Compile.squeeze (m := Option) keccakPermAnswers sp = some (sq sp) :=
  squeeze_total keccakF1600 sp

theorem roundStepWith_keccak (st : E × Sponge) (g : E × E) :
    roundStepWith keccakPermAnswers st g = some (rsStep st g) := by
  simp only [roundStepWith, obsAllWith_keccak, squeeze_keccak, bind, Option.bind_some, pure]
  rfl

theorem roundsWith_keccak :
    ∀ (rounds : List (E × E)) (claim : E) (sp : Sponge),
      roundsWith keccakPermAnswers rounds claim sp = some (rsRun rounds claim sp)
  | [], _, _ => rfl
  | round :: rest, claim, sp => by
    simp only [roundsWith, roundStepWith_keccak, roundsWith_keccak rest, bind, Option.bind_some,
      pure]
    rfl

theorem roundStateWith_keccak (rounds : List (E × E)) (claim : E) (sp : Sponge) :
    ∀ j, roundStateWith keccakPermAnswers rounds claim sp j = some (rsSt rounds claim sp j)
  | 0 => rfl
  | j + 1 => by
    rw [roundStateWith, roundStateWith_keccak rounds claim sp j, Option.bind_some,
      roundStepWith_keccak]
    rfl

theorem badRoundWith_keccak (n : ℕ) (f : List E → E) (rounds : List (E × E)) (claim : E)
    (sp : Sponge) (j : ℕ) :
    BadRoundWith keccakPermAnswers n f rounds claim sp j ↔ BadRound n f rounds claim sp j := by
  simp only [BadRoundWith, roundStateWith_keccak, roundsWith_keccak, Option.some.injEq,
    BadRound, roundGap, roundChallenges]
  constructor
  · rintro ⟨st, res, rfl, rfl, h⟩
    exact h
  · intro h
    exact ⟨_, _, rfl, rfl, h⟩

end
end Recursion
