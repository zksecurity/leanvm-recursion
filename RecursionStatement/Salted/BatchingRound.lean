/-
  RecursionStatement.Salted.BatchingRound

  A bad round of the sumcheck in a node's batching.
-/

module

public import RecursionStatement.Salted.Tree
public import RecursionStatement.Aggregation
public import LeanVM.Guest.Batch.Cube

/-!
# A bad round of the batching's sumcheck

A node's batching absorbs its children's claims, squeezes a challenge whose powers combine the gaps
between the claims and the bytecode, then runs a sumcheck of `log₂ |bytecode|` rounds. `RoundBadAt`
says that a round's challenge is bad: the round's polynomial differs from the true one and agrees
with it at the challenge.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Guest.Batch

@[expose] public section

/-- **A round of a sumcheck is bad**: from `claim` after the challenges `pre`, the round's
polynomial of the values `g` less the cube sum of `f` along the round's coordinate is not zero, and
vanishes at the round's challenge `r`. -/
def RoundBadAt (n : ℕ) (f : List E → E) (claim : E) (pre : List E) (g : E × E) (r : E) : Prop :=
  (∃ x, sumcheckRoundPolynomial claim g x - cubeSum n f (pre ++ [x]) ≠ 0) ∧
    sumcheckRoundPolynomial claim g r - cubeSum n f (pre ++ [r]) = 0

end
end Recursion.Salted
