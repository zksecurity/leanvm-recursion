/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compose.Protocol
meta import Mathlib.Tactic.DSimpPercent

/-! Executable algebra agrees with the polynomial and certificate-based verifier definitions. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

@[expose] public section
namespace LeanVmSecurity.Wire
open LeanVmSecurity.Field LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security

/-- Horner evaluation of the natural coefficient data used by the RMFE certificate. -/
def horner (point : E) : List ℕ → E
  | [] => 0
  | coefficient :: rest => (coefficient : E) + point * horner point rest

set_option smartUnfolding true in
/-- Horner evaluation equals evaluation of the coefficient certificate's binary polynomial. -/
theorem horner_eq (point : E) (coefficients : List ℕ) :
    horner point coefficients =
      ((CompPoly.RabinCert.toPoly 2 coefficients).map
        (ZMod.castHom (dvd_refl 2) E)).eval point := by
  induction coefficients with
  | nil => simp only [horner, CompPoly.RabinCert.toPoly, Polynomial.map_zero, Polynomial.eval_zero]
  | cons coefficient rest ih =>
      simp only [horner, CompPoly.RabinCert.toPoly, Polynomial.map_add, Polynomial.map_natCast,
        Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_natCast,
        Polynomial.eval_mul, Polynomial.eval_X, map_natCast, ih]

/-- The sixteen RMFE columns evaluated directly from their 24 coefficient bits. -/
def muAt (point : E) (index : Fin 16) : E :=
  horner point (Keccak.Embedding.basisCoeffs index)

/-- The executable RMFE evaluation agrees with the typed GKR verifier's polynomial view. -/
theorem muAt_eq (point : E) (index : Fin 16) : muAt point index = Keccak.Gkr.muAt point index :=
  horner_eq point (Keccak.Embedding.basisCoeffs index)

/-- Equality also holds before applying an RMFE coordinate index. -/
theorem muAt_fun_eq (point : E) : muAt point = Keccak.Gkr.muAt point :=
  funext (muAt_eq point)

/-- Evaluate the bus endpoint with direct evaluation of its public expression data. -/
def busOutput (prog : Semantics.Program) (layout : Layout)
    (path : (Bus.protocol prog layout).tree.ExecutionPath) : Option Bus.Output :=
  dsimp% only [Bus.outputClaim, Bus.output, Bus.publicPart, Bus.paddingCorrection, Bus.form]
    (Bus.outputClaim prog layout path)

/-- The direct bus endpoint is the same parsed claim used by the typed verifier. -/
@[csimp] theorem busOutput_code : Bus.outputClaim = busOutput := by
  funext prog layout path
  rfl

/-- Table parsing retains rejection of a failed bus endpoint. -/
def tableOutput {prog : Semantics.Program} {layout : Layout} (bus : Option Bus.Output)
    (path : (TableSumcheck.protocol layout).tree.ExecutionPath) : Compose.TableOutput :=
  match bus with
  | none => none
  | some bus => TableSumcheck.outputClaim prog layout bus path

/-- The computational table parser is the output projection of the certificate adapter. -/
theorem tableOutput_eq {prog : Semantics.Program} {layout : Layout} {M p : ℕ}
    (stack : Compose.StackLayout prog layout M p) (input : Semantics.PublicInput)
    (bus : Option Bus.Output) (path : (TableSumcheck.protocol layout).tree.ExecutionPath) :
    tableOutput (prog := prog) bus path = (Compose.tableReduction stack input bus).output path := by
  cases bus <;> rfl

/-- Parse the public outer endpoint without constructing probability-valued certificates. -/
def outerOutput (prog : Semantics.Program) (layout : Layout) (p : ℕ)
    (path : (Compose.outerProtocol prog layout p).tree.ExecutionPath) : Compose.OuterOutput p :=
  let busProtocol := Bus.protocol prog layout
  let tableProtocol := TableSumcheck.protocol layout
  let busTable := Compose.appendProtocol busProtocol tableProtocol
  let publicStage := Compose.appendProtocol busTable Compose.publicInputProtocol
  let gkrStage := Compose.appendProtocol publicStage (Compose.gkrProtocol p)
  let ringParts := Compose.splitPath gkrStage (RingSwitch.draws 6) path
  let gkrParts := Compose.splitPath publicStage (Compose.gkrProtocol p) ringParts.1
  let publicParts := Compose.splitPath busTable Compose.publicInputProtocol gkrParts.1
  let tableParts := Compose.splitPath busProtocol tableProtocol publicParts.1
  let bus := Bus.outputClaim prog layout tableParts.1
  let table := tableOutput (prog := prog) bus tableParts.2
  ((((bus, table), publicParts.2.1), Compose.gkrTranscript p table gkrParts.2),
    RingSwitch.coefficients 6 ringParts.2)

/-- The executable outer endpoint is exactly the certificate's output projection. -/
theorem outerOutput_eq {prog : Semantics.Program} {layout : Layout} {M p : ℕ}
    (stack : Compose.StackLayout prog layout M p) (input : Semantics.PublicInput)
    (path : (Compose.outerProtocol prog layout p).tree.ExecutionPath) :
    outerOutput prog layout p path = (Compose.outerReduction stack input).output path := by
  simp only [outerOutput, Compose.outerReduction, Compose.Reduction.then,
    Compose.busReduction, Compose.publicReduction, Compose.gkrReduction, Compose.ringReduction,
    Compose.componentReduction, Compose.reduction]
  simp only [← tableOutput_eq stack input]

/-- Physical output columns have a finite arithmetic membership test. -/
def virtualDecidable (claim : ColumnClaim) : Decidable (Compose.virtualOutput claim) := by
  unfold Compose.virtualOutput
  split <;> infer_instance

/-- Filter the logical claim pool with the computational column membership test. -/
def physicalClaimsExec {prog : Semantics.Program} {layout : Layout} {M p : ℕ}
    (stack : Compose.StackLayout prog layout M p) (claims : List ColumnClaim) :
    List (Whir.Claim E M) :=
  (claims.filter fun claim =>
    letI := virtualDecidable claim
    decide (¬ Compose.virtualOutput claim)).map stack.columnClaim

/-- The decidable filter retains exactly the typed verifier's physical claims. -/
@[csimp] theorem physicalClaims_code : @Compose.physicalClaims = @physicalClaimsExec := by
  funext prog layout M p stack claims
  unfold Compose.physicalClaims physicalClaimsExec
  congr 1
  apply List.filter_congr
  intro claim _
  exact decide_eq_decide.mpr Iff.rfl

/-- The opening claim pool, exposing only its computational endpoint projections. -/
def outerClaims {prog : Semantics.Program} {layout : Layout} {M p : ℕ}
    (out : Compose.OuterOutput p) (stack : Compose.StackLayout prog layout M p)
    (input : Semantics.PublicInput) : List (Whir.Claim E M) :=
  dsimp% only [Compose.OuterOutput.claims, Compose.openingClaims,
    Compose.wordClaim, Compose.sliceStatement, Keccak.Gkr.nextClaim, RingSwitch.outputClaim]
    (out.claims stack input)

/-- Computational claim construction preserves the exact typed claim pool. -/
@[csimp] theorem outerClaims_code : @Compose.OuterOutput.claims = @outerClaims := by
  funext prog layout M p out stack input
  rfl

end LeanVmSecurity.Wire
