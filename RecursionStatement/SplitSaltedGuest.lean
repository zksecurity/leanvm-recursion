/-
  RecursionStatement.SplitSaltedGuest

  The split-permutation bound on the proof game's events for the salted guest.
-/

module

public import RecursionStatement.SplitSalted
public import LeanVM.SaltedGuest.EndDecoder

/-!
# The split-permutation bound on the proof game's events for the salted guest

`GuestSaltedSplitProofBound`: `SaltedSplitProofBound` at the salted guest (`saltedGuest`), with
the guest's numbers substituted (`12674` verifier queries, `493448` blocks of the salt's string, so
`n = Q + 1973792`).
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom Recursion.SecondDigest
open scoped ENNReal

@[expose] public section

/-- **The split-permutation bound on the proof game's events for the salted guest.** -/
def GuestSaltedSplitProofBound : Prop :=
  ∀ (B : SaltedSplitAdversary) (Q : ℕ),
    (∀ salt seed, QueryCostThenAtMost (B salt seed) halfCost outputCost Q) →
    Pr{let r ← saltedSplitExperiment LeanVM.SaltedGuest.End.saltedGuest B}[
        SaltedProofEscape LeanVM.SaltedGuest.End.saltedGuest r.1 r.2.1 r.2.2.1] ≤
      min 1 (eOrd (Q + 1973792) + (Q + 1973792 : ℕ) * aDisc (Q + 137440927264) +
        (Q + 1973792 : ℕ) * ((2 : ℝ≥0∞)⁻¹ ^ 128 + eCouple 12675 (Q + 137440952616)) / 2)

end
end Recursion.Split
