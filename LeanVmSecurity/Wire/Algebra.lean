/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compose.Protocol
public import LeanVmSecurity.Keccak.Gkr.Executable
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


/-- Fold a GKR cube table in low-bit-first order. -/
def gkrMleFast {R : Type*} [CommRing R] {n : ℕ} (a : Fin (2 ^ n) → R) (r : Fin n → R) : R :=
  CompPoly.CMlPolynomialEval.evalMle (Vector.ofFn a) (Vector.ofFn r)

/-- Compiled GKR evaluation uses the exactly equal array folding evaluator. -/
@[csimp] theorem gkrMle_code : @Keccak.Gkr.mle = @gkrMleFast := by
  funext R inst n a r
  rw [Keccak.Gkr.mle, gkrMleFast, Algebra.evalMle_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  rw [Algebra.lagrangeBasis_getElem_nat]
  simp only [Keccak.Gkr.eqWeight, Fin.getElem_fin, Vector.getElem_ofFn]
  exact mul_comm (∏ b : Fin n, if i.val.testBit b.val then r b else 1 - r b) (a i)

/-- Evaluate the bus endpoint with direct evaluation of its public expression data. -/
def busOutput (prog : Semantics.Program) (layout : Layout)
    (path : (Bus.protocol prog layout).tree.ExecutionPath) : Option Bus.Output :=
  dsimp% only [Bus.outputClaim, Bus.output, Bus.publicPart, Bus.form]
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

/-- Keep the packed-word claim boundary intact so its tensor is shared across coordinate reads. -/
def outerClaimsShared {prog : Semantics.Program} {layout : Layout} {M p : ℕ}
    (out : Compose.OuterOutput p) (stack : Compose.StackLayout prog layout M p)
    (input : Semantics.PublicInput) : List (Whir.Claim E M) :=
  dsimp% only [Compose.OuterOutput.claims, Compose.openingClaims,
    Compose.sliceStatement, Keccak.Gkr.nextClaim, RingSwitch.outputClaim]
    (out.claims stack input)

/-- Sharing the packed-word tensor preserves every retained claim and its order. -/
@[csimp] theorem outerClaims_shared : @outerClaims = @outerClaimsShared := by
  funext prog layout M p out stack input
  rfl

end LeanVmSecurity.Wire
