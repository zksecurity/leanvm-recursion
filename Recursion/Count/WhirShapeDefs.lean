/-
  Recursion.Count.WhirShapeDefs

  What the pruning's price needs at a WHIR level, as definitions.
-/

module

public import RecursionStatement.Count.WhirPrice
public import LeanVM.Protocol.Whir.Params.Deployed

/-!
# The WHIR levels' shapes, as definitions

`WhirLevelOk c`: what the pruning's price (`whirPrunePrice`) needs at the level of certificate
`c`, and its value within the uniform bounds: the certificate checks (`Params.Cert.OK`, so that
`c.listHi` bounds the code's Johnson list), the lanes are word-sized (`DecoderLaneSizes`), the
lanes' interpolation is within the model's price at `whirPrices` (`LaneInterpOKPM`), the threshold
is positive, the code has at most `2^28` columns, the list bound is between `1` and
`whirListMax`, and the price on `192` lanes is at most `whirPruneMax`. `whirShapeOkB μ R`: every
level of the ladder `(μ, R)` is such a level and folds at most `6` variables.
`Recursion/Count/WhirShapes.lean` decides it at each of the `60` admissible shapes. Definitions
only, so that the checks import no proof (`Recursion/Count/WhirShapesFirewall.lean`).
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Cost.Bounds.Decoder
open LeanVM.Cost.Bounds.PMLane Recursion.Doom

@[expose] public section

/-- **What the pruning's price needs at a level**, and its value within the uniform bounds. -/
def WhirLevelOk (c : Params.Cert) : Prop :=
  c.OK ∧ DecoderLaneSizes c.κ c.R (certThr c) ∧ LaneInterpOKPM whirPrices c.κ c.R (certThr c) ∧
    1 ≤ certThr c ∧ c.κ + c.R ≤ 28 ∧ 1 ≤ c.listHi ∧ c.listHi ≤ whirListMax ∧
    whirPrunePrice c 192 ≤ whirPruneMax

instance (c : Params.Cert) : Decidable (WhirLevelOk c) := by
  unfold WhirLevelOk; infer_instance

/-- Every level from index `i` on is a `WhirLevelOk` level folding at most `6` variables. -/
def whirLevelsOkB (cert : ℕ → Params.Cert) : ℕ → List Whir.Level → Bool
  | _, [] => true
  | i, l :: ls => decide (WhirLevelOk (cert i) ∧ l.fold ≤ 6) && whirLevelsOkB cert (i + 1) ls

/-- **The ladder `(μ, R)`'s levels**, each a `WhirLevelOk` level folding at most `6` variables. -/
def whirShapeOkB (μ R : ℕ) : Bool :=
  match Whir.ladder μ R with
  | some levels => whirLevelsOkB (Params.certOf μ R) 0 levels
  | none => true

end
end Recursion.Steps
