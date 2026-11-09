/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.ComponentRefinement
public import LeanVmSecurity.Compiled.GkrRefinement
public import LeanVmSecurity.Compiled.Structural

/-! Prefix-indexed executable refinements for all composed outer stages. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

@[expose] public section
namespace LeanVmSecurity.Compiled
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Semantics
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs

/-- The public boundary draw checks the simultaneous affine limb equations. -/
def physicalPublicSchemas : BadSchemas publicInputPresentation.coin := ⟨rootFamilySchema 1, PUnit.unit⟩

/-- Bus and shared-table schemas retain the public bus outcome in their runtime inputs. -/
def busTableSchemas {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : Compose.StackLayout prog layout M p) :
    BadSchemas ((busPresentation prog layout).append (tablePresentation layout)).coin :=
  Presentation.appendSchemas (tablePresentation layout) (sharedTableSchemas stack)
    (busPresentation prog layout) (busPresentation_structural prog layout) (busSchemas prog layout)

/-- The public-input root family follows the bus and shared-table draws. -/
def publicOuterSchemas {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : Compose.StackLayout prog layout M p) :
    BadSchemas (((busPresentation prog layout).append (tablePresentation layout)).append publicInputPresentation).coin :=
  Presentation.appendSchemas publicInputPresentation physicalPublicSchemas _
    (Presentation.Structural.append _ _ (busPresentation_structural prog layout)
      (tablePresentation_structural layout)) (busTableSchemas stack)

/-- Keccak scalar discrepancy schemas follow the recycled table and public-input prefix. -/
def keccakOuterSchemas {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : Compose.StackLayout prog layout M p) :
    BadSchemas ((((busPresentation prog layout).append (tablePresentation layout)).append publicInputPresentation).append
      (gkrPresentation (Compose.gkrSteps p))).coin :=
  Presentation.appendSchemas (gkrPresentation (Compose.gkrSteps p)) (gkrSchemas p (Compose.gkrSteps p)) _
    (Presentation.Structural.append _ _
      (Presentation.Structural.append _ _ (busPresentation_structural prog layout)
        (tablePresentation_structural layout)) trivial) (publicOuterSchemas stack)

/-- The outer classifier marks every draw algebraic and retains each component's original degree cap. -/
def outerSchemas {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : Compose.StackLayout prog layout M p) : BadSchemas (outerPresentation prog layout p).coin :=
  Presentation.appendSchemas (ringPresentation 6) (physicalRingSchemas 6 0) _
    (Presentation.Structural.append _ _
      (Presentation.Structural.append _ _
        (Presentation.Structural.append _ _ (busPresentation_structural prog layout)
          (tablePresentation_structural layout)) trivial) (gkrPresentation_structural _)) (keccakOuterSchemas stack)

/-- Every physical outer challenge is annotated by its prefix-fixed candidate discrepancy. -/
def outerAnnotation {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : Compose.StackLayout prog layout M p) (input : PublicInput) (fixed : Whir.Table K M) :
    BadAnnotation (outerPresentation prog layout p).coin (outerSchemas stack)
      ((outerPresentation prog layout p).extractor ((Compose.outerMaps stack input).extractor fixed)) := by
  apply thenAnnotation _ _ _ _ _ _ _ _ fixed
  · apply thenAnnotation _ _ _ _ _ _ _ _ fixed
    · apply thenAnnotation _ _ _ _ _ _ _ _ fixed
      · exact thenAnnotation _ _ (busPresentation_structural prog layout) _ _
          (Compose.busMaps stack input) (Compose.tableMaps stack input) _ fixed
          (physicalBusAnnotation stack input fixed) (fun bus => physicalTableAnnotation stack input bus fixed)
      · exact fun endpoint => physicalPublicAnnotation stack input endpoint.2 fixed
    · exact fun endpoint => physicalGkrAnnotation stack input endpoint.1.2 endpoint.2 fixed
  · exact fun endpoint => physicalRingAnnotation stack input endpoint.1.1.2 endpoint.1.2 endpoint.2 fixed

end LeanVmSecurity.Compiled
