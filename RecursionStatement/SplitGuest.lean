/-
  RecursionStatement.SplitGuest

  The split-permutation bound on group escapes for leanVM's guest.
-/

module

public import RecursionStatement.Split
public import Statement.LeanVmGuest

/-!
# The split-permutation bound for leanVM's guest

`GuestSplitGroupEscape`: `SplitGroupEscape` at leanVM's guest program, for any test family of the
guest reading at most `w = 2^37` half queries per group with sparsity `δ = 2^-128`, with the guest's
numbers substituted (`12674` verifier queries, `493448` blocks of the IV).
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/-- **The split-permutation bound for leanVM's guest**, for any test family of the guest with
`w = 2^37` and `δ = 2^-128`. -/
def GuestSplitGroupEscape : Prop :=
  ∀ (G : (input : PublicInput) → GroupTest (programOf Guest.guestProgram input) (2 ^ 37)
      ((2 : ℝ≥0∞)⁻¹ ^ 128)) (A : SplitAdversary) (Q : ℕ),
    Common.QueryCostAtMost A halfCost Q →
    Pr{let r ← splitExperiment A}[
        SplitEscape Guest.guestProgram r.2.1.1 (G r.2.1.1) r.1 r.2.2 r.2.1.2] ≤
      min 1 (eOrd (Q + 1012244) + (Q + 1012244 : ℕ) * aDisc (Q + 137439965716) +
        (Q + 1012244 : ℕ) * ((2 : ℝ≥0∞)⁻¹ ^ 128 + eCouple 12675 (Q + 137439991068)) / 2)

end
end Recursion.Split
