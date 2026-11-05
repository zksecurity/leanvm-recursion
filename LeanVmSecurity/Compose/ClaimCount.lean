/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compose.Protocol

/-! The exact physical claim count of parsed outer endpoints. -/

set_option Elab.async false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

@[expose] public section
namespace LeanVmSecurity.Compose

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol

noncomputable section

/-- Five bus boundaries, all physical table columns, three public limbs, one GKR word, and the switched claim. -/
def openingClaimBound : ℕ :=
  (((List.finRange 6).map fun table => opcodeWidth (tableOpcode table)).sum - 25) + 10

/-- The final table message exports every physical column and omits exactly the 25 virtual outputs. -/
theorem physical_finalClaims_length {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (point : List E) (values : TableSumcheck.Values) :
    (physicalClaims stack (TableSumcheck.finalClaims layout point values)).length =
      ((List.finRange 6).map fun table => opcodeWidth (tableOpcode table)).sum - 25 := by
  simp only [physicalClaims, List.length_map, ← List.countP_eq_length_filter,
    TableSumcheck.finalClaims, List.countP_flatMap, List.countP_map, Function.comp_def, virtualOutput]
  simp only [decide_not, Bool.decide_and]
  decide

/-- A parsed table output is rejected or contains the complete fixed-width final column message. -/
def TableOutput.Canonical (layout : Layout) (out : TableOutput) : Prop :=
  out = none ∨ ∃ bus point values active,
    out = some ⟨bus, TableSumcheck.finalClaims layout point values, active⟩

/-- The total round parser returns only rejection or the full final column message. -/
theorem roundsOutput_canonical (prog : Program) (layout : Layout) (bus : Bus.Output) (xi : E)
    (count : ℕ) (draws : List E) (current : E) (active : Bool)
    (path : (TableSumcheck.roundsProtocol count).tree.ExecutionPath) :
    TableOutput.Canonical layout (TableSumcheck.roundsOutput prog layout bus xi count draws current active path) := by
  induction count generalizing draws current active with
  | zero => exact Or.inr ⟨bus, draws.reverse, path.1, _, rfl⟩
  | succ count ih =>
      rcases path with ⟨message, choice, path⟩
      cases choice with
      | none => exact Or.inl rfl
      | some r => exact ih _ _ _ path

/-- Both bus branches preserve the fixed shape of every parsed table endpoint. -/
theorem table_output_canonical {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (bus : Option Bus.Output)
    (path : (TableSumcheck.protocol layout).tree.ExecutionPath) :
    TableOutput.Canonical layout ((tableReduction stack input bus).output path) := by
  cases bus with
  | none => exact Or.inl rfl
  | some bus => exact roundsOutput_canonical prog layout bus path.1 _ [] _ _ path.2

/-- Sequential composition retains the actual canonical table endpoint in its nested output. -/
theorem outer_table_canonical {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput)
    (path : (outerProtocol prog layout p).tree.ExecutionPath) :
    TableOutput.Canonical layout ((outerReduction stack input).output path).1.1.1.2 := by
  unfold outerReduction
  exact table_output_canonical stack input _ _

/-- Physical filtering distributes over the ordered concatenation of logical claim pools. -/
theorem physicalClaims_append_length {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (left right : List ColumnClaim) :
    (physicalClaims stack (left ++ right)).length =
      (physicalClaims stack left).length + (physicalClaims stack right).length := by
  simp only [physicalClaims, List.filter_append, List.length_map, List.length_append]

/-- Every bus boundary is a physical opening and exactly five are exported. -/
theorem physical_busClaims_length {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (bus : Bus.Output) :
    (physicalClaims stack (bus.claims prog layout)).length = 5 := by
  simp only [physicalClaims, Bus.Output.claims, List.filter_map, Function.comp_def, virtualOutput,
    not_false_eq_true, decide_true, List.filter_true, List.length_map]
  rfl

/-- The verifier-derived public-input pool consists of three physical memory limbs. -/
theorem physical_publicClaims_length {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (r : E) :
    (physicalClaims stack (publicInputClaims layout input r)).length = 3 := by
  simp only [physicalClaims, publicInputClaims, List.filter_map, Function.comp_def, virtualOutput,
    not_false_eq_true, decide_true, List.filter_true, List.length_map, List.length_finRange]

/-- A canonical table endpoint has the exact physical claim count, or the shorter rejected pool. -/
theorem openingClaims_length_of_canonical {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (out : TableOutput)
    (r : E) (transcript : Keccak.Gkr.Transcript E p) (coefficients : Vector E 6)
    (canonical : TableOutput.Canonical layout out) :
    (openingClaims stack input out r transcript coefficients).length ≤ openingClaimBound := by
  obtain rfl | ⟨bus, point, values, active, rfl⟩ := canonical
  · change 2 ≤ openingClaimBound
    decide
  · simp only [openingClaims, List.length_cons, List.length_append, List.length_nil,
      columnPool, physicalClaims_append_length, physical_finalClaims_length,
      physical_busClaims_length, physical_publicClaims_length, openingClaimBound]
    omega

/-- Every actual outer claim pool is bounded by the fixed layout-independent logical column count. -/
theorem outer_openingClaims_length_le {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput)
    (path : (outerProtocol prog layout p).tree.ExecutionPath) :
    (((outerReduction stack input).output path).claims stack input).length ≤ openingClaimBound :=
  openingClaims_length_of_canonical stack input _ _ _ _ (outer_table_canonical stack input path)

end
end LeanVmSecurity.Compose
