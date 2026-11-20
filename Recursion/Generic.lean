/-
  Recursion.Generic

  The tree's events are the deployed-Keccak instances of the generic ones.
-/

module

public import RecursionStatement.Generic
public import RecursionStatement.Games
public import Recursion.Total

/-!
# The tree's events at the deployed Keccak

With every call answered, the batching transcript with answers (`lambdasWith`, `roundsWith`,
`roundStateWith`) is leanVM's (`lambdasB`, `rsRun`, `rsSt`), so `BatchBadWith` at Keccak-256's and
Keccak-f[1600]'s answers is leanVM's `BatchBad` (`batchBadWith_keccak`), and `HasCollisionWith` at
Keccak-256's answers is leanVM's `HasCollision` (`hasCollisionWith_keccak`). Hence the tree's
events are the instances: `batchBadAt_eq`, `digestCollisionAt_eq`; the other three are stated at
`keccakAnswers` and `keccakPermAnswers` already.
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

theorem lambdasWith_keccak (cs : List ChildClaims) :
    lambdasWith keccakAnswers keccakPermAnswers cs = some (lambdasB cs, spB cs) := by
  simp only [lambdasWith, batchSpongeWith, bind, pure]
  rw [show keccakAnswers batchingLabel = some (keccak256 batchingLabel) from rfl, Option.bind_some,
    show keccakPermAnswers (seedInput (keccak256 batchingLabel) (Vector.replicate 4 0)) =
      some batchSeed from rfl, Option.bind_some, obsAllWith_keccak, Option.bind_some,
    squeeze_keccak, Option.bind_some]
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

/-- **`BatchBadWith` at Keccak is leanVM's `BatchBad`.** -/
theorem batchBadWith_keccak (bytecode : List K) (cs : List ChildClaims) (h : BatchingHints) :
    BatchBadWith keccakAnswers keccakPermAnswers bytecode cs h ↔ BatchBad bytecode cs h := by
  simp only [BatchBadWith, lambdasWith_keccak, Option.some.injEq, Prod.mk.injEq,
    badRoundWith_keccak, BatchBad, claimB]
  constructor
  · rintro ⟨l, s, ⟨rfl, rfl⟩, h⟩
    exact h
  · intro h
    exact ⟨_, _, ⟨rfl, rfl⟩, h⟩

/-- **`HasCollisionWith` at Keccak-256 is leanVM's `HasCollision`.** -/
theorem hasCollisionWith_keccak (pairs : List (Bytes × Bytes)) :
    HasCollisionWith keccakAnswers pairs ↔ HasCollision pairs := by
  simp only [HasCollisionWith, HasCollision, keccakAnswers, Option.some.injEq]
  constructor
  · rintro ⟨p, hp, hne, d, h1, h2⟩
    exact ⟨p, hp, hne, h1.trans h2.symm⟩
  · rintro ⟨p, hp, hne, h⟩
    exact ⟨p, hp, hne, _, h, rfl⟩

/-- **The tree's batching event is the Keccak instance.** -/
theorem batchBadAt_eq (n : TreeNode) :
    BatchBadAt n = BatchBadAtWith keccakAnswers keccakPermAnswers n := by
  simp only [BatchBadAt, BatchBadAtWith, batchBadWith_keccak]

/-- **The tree's digest collision is the Keccak instance.** -/
theorem digestCollisionAt_eq (n : TreeNode) :
    DigestCollisionAt n = DigestCollisionAtWith keccakAnswers n := by
  simp only [DigestCollisionAt, DigestCollisionAtWith, hasCollisionWith_keccak]

end
end Recursion
