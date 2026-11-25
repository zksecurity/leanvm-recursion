/-
  RecursionStatement.SplitSaltedGuest

  The split-permutation bound on group escapes for the salted guest.
-/

module

public import RecursionStatement.SplitSalted
public import LeanVM.SaltedGuest.EndDecoder

/-!
# The split-permutation bound for the salted guest

`GuestSaltedSplitGroupEscape`: `SaltedSplitGroupEscape` at the salted guest (`saltedGuest`), for
any test family of the guest's verifier with a second public digest reading at most `w = 2^37`
half queries per group with sparsity `δ = 2^-128`, with the guest's numbers substituted (`12674`
verifier queries, `493448` blocks of the salt's string).
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom Recursion.SecondDigest
open scoped ENNReal

@[expose] public section

/-- **The split-permutation bound for the salted guest**, for any test family of the guest with
`w = 2^37` and `δ = 2^-128`. -/
def GuestSaltedSplitGroupEscape : Prop :=
  ∀ (Gt : (input : PublicInput₂) →
      GroupTest (programOf₂ LeanVM.SaltedGuest.End.saltedGuest.program input) (2 ^ 37)
        ((2 : ℝ≥0∞)⁻¹ ^ 128)) (B : SaltedSplitAdversary) (Q : ℕ),
    (∀ salt seed, Common.QueryCostAtMost (B salt seed) halfCost Q) →
    Pr{let r ← saltedSplitExperiment LeanVM.SaltedGuest.End.saltedGuest B}[
        SaltedSplitEscape LeanVM.SaltedGuest.End.saltedGuest Gt r.1 r.2.2.1.1 r.2.1 r.2.2.2
          r.2.2.1.2] ≤
      min 1 ((Q + 12674 : ℕ) * (2 : ℝ≥0∞)⁻¹ ^ 128 + eOrd (Q + 1999140) +
        (Q + 12674 : ℕ) * eCouple 12675 (Q + 137440977964))

end
end Recursion.Split
