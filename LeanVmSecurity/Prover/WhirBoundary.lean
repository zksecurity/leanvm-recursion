/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.Whir
public import CompStark.Pcs.HonestRound

/-! Honest residual lookahead and separate boundary introductions for the production projection. -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace LeanVmSecurity.Prover.Pcs
open LeanVmSecurity.Field
open CompStark.Pcs

/-- The honest residual lookahead sent before the successor commitment. -/
def residualLookahead {lanes vars : Nat}
    (weight table : Whir.Table E ((lanes + 1) + vars)) : Whir.Quadratic E :=
  honestRound weight table

/-- The OOD introduction sent after its sample and answer, before query grinding. -/
def oodIntroduction {lanes vars : Nat} (point : Fin ((lanes + 1) + vars) → E)
    (table : Whir.Table E ((lanes + 1) + vars)) : Whir.Quadratic E :=
  honestRound (Whir.eqWeight point) table

/-- Batch only the sampled encoding queries for the next level's first transmitted message. -/
def queryIntroduction {lanes vars : Nat} (claims : List (Whir.Claim E ((lanes + 1) + vars)))
    (lambda : E) (table : Whir.Table E ((lanes + 1) + vars)) : Whir.Quadratic E :=
  honestRound (Whir.batch claims lambda).weight table

/-- The three actual messages project to the honest round of the accumulated weight. -/
theorem boundaryIntroduction_eq {lanes vars : Nat}
    (residual ood query table : Whir.Table E ((lanes + 1) + vars)) (lambda : E) :
    Compiled.combineQuadratic (honestRound residual table) (honestRound ood table)
      (honestRound query table) lambda =
      honestRound (fun u => residual u + lambda * ood u + lambda ^ 2 * query u) table := by
  have h₁ := honestRound_linear 1 lambda residual ood table
  have h₂ := honestRound_linear 1 (lambda ^ 2) (fun u => residual u + lambda * ood u) query table
  simp only [one_mul] at h₁ h₂
  rw [h₂, h₁]
  rfl

/-- The terminal two-message boundary projects to its honest accumulated round. -/
theorem lastIntroduction_eq {lanes vars : Nat}
    (residual query table : Whir.Table E ((lanes + 1) + vars)) (lambda : E) :
    Compiled.combineLastQuadratic (honestRound residual table) (honestRound query table) lambda =
      honestRound (fun u => residual u + lambda * query u) table := by
  simpa only [one_mul, Compiled.combineLastQuadratic] using
    (honestRound_linear 1 lambda residual query table).symm

end LeanVmSecurity.Prover.Pcs
