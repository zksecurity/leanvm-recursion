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

namespace KeccakRuntime
open LeanVmSecurity.Keccak.Gkr

/-- Constant-time lane rotation lookup. -/
def rhoFast (i : Fin 25) : Nat :=
  (#[0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14] : Array Nat)[i.val]'i.isLt
/-- The array lookup agrees with the FIPS lane table. -/
@[csimp] theorem rho_code : rho = rhoFast := by
  have checked : ∀ i : Fin 25, rho i = rhoFast i := by decide
  exact funext checked
/-- Theta, rho and pi with array rotation lookup. -/
def linearFast {R : Type*} [CommRing R] (a : Fin 1600 → R) (j : Fin 1600) : R :=
  let l := inversePi (j.val / 64)
  let z := (j.val % 64 + 64 - rhoFast l) % 64
  a ⟨64*l.val+z, by omega⟩ +
    (∑ y : Fin 5, a ⟨64*((l.val%5+4)%5+5*y.val)+z, by omega⟩) +
    (∑ y : Fin 5, a ⟨64*((l.val%5+1)%5+5*y.val)+(z+63)%64, by omega⟩)
/-- Array lookup preserves the linear Keccak map. -/
@[csimp] theorem linear_code : @linear = @linearFast := by
  funext R inst a j
  simp only [linear, linearFast, rho_code]
/-- The integer coefficient of one input bit in one linear output. -/
def linearCoefficient (i j : Fin 1600) : Int :=
  linearFast (fun k => if k = i then 1 else 0) j
/-- Integer linear coefficients specialize to every coefficient ring. -/
theorem linearCoefficient_cast {R : Type*} [CommRing R] (i j : Fin 1600) :
    (linearCoefficient i j : R) = linear (fun k => if k = i then 1 else 0) j := by
  unfold linearCoefficient
  rw [← linear_code]
  change (Int.castRingHom R) (linear (fun k => if k = i then 1 else 0) j) = _
  simp only [linear, map_add, map_sum, apply_ite, map_one, map_zero]
/-- The shared sparse support of every transpose row. -/
def transposeSupport : Vector (List (Fin 1600)) 1600 :=
  Vector.ofFn fun i => (List.finRange 1600).filter fun j => decide (linearCoefficient i j ≠ 0)
/-- Omitting zero integer coefficients preserves the weighted sum. -/
theorem support_sum {R : Type*} [CommRing R] (w : Fin 1600 → R) (i : Fin 1600)
    (xs : List (Fin 1600)) :
    (((xs.filter fun j => decide (linearCoefficient i j ≠ 0)).map
      fun j => w j * (linearCoefficient i j : R)).sum) =
    ((xs.map fun j => w j * (linearCoefficient i j : R)).sum) := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
      by_cases zero : linearCoefficient i j = 0
      · simp only [List.filter_cons, zero, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, Int.cast_zero,
          mul_zero, zero_add, ih]
      · simp only [List.filter_cons, zero, ne_eq, not_false_eq_true, decide_true,
          ↓reduceIte, List.map_cons, List.sum_cons, ih]
/-- Apply the sparse transpose to one shared image of its weights. -/
@[macro_inline] def linearTransposeFast {R : Type*} [CommRing R] (w : Fin 1600 → R) : Fin 1600 → R :=
  let image := Vector.ofFn w
  fun i => ((transposeSupport[i]).map fun j => image[j] * (linearCoefficient i j : R)).sum
/-- The sparse evaluator is exactly the dense transpose. -/
@[csimp] theorem linearTranspose_code : @linearTranspose = @linearTransposeFast := by
  funext R inst w i
  simp only [linearTransposeFast, transposeSupport, Fin.getElem_fin, Vector.getElem_ofFn]
  rw [support_sum]
  simp only [linearCoefficient_cast]
  simpa only [linearTranspose, List.ofFn_eq_map] using
    (Fin.sum_ofFn (fun j => w j * linear (fun k => if k = i then 1 else 0) j)).symm
end KeccakRuntime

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

end LeanVmSecurity.Wire
