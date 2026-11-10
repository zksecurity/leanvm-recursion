/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.RefinementAppend

/-! Structural normalization facts for the concrete outer components. -/

@[expose] public section
namespace LeanVmSecurity.Compiled
open LeanVmSecurity.Field LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs

/-- Structural normalization is closed under the authored constant-shape append. -/
theorem Presentation.Structural.append {first second : Protocol} (presentation : Presentation first)
    (suffix : Presentation second) (head : presentation.Structural) (tail : suffix.Structural) :
    (presentation.append suffix).Structural := by
  induction presentation with
  | refine wire projection ih => exact head.elim
  | done => exact tail
  | sender encode next ih => exact fun move => ih move (head move)
  | reveal encode next ih => exact ih head
  | merkle layout next ih => exact ih head
  | announce encode valid next ih => exact fun move => ih move (head move)
  | grind bits next ih => exact ih head
  | challenge move shape draw next ih => exact ih head

/-- Cofactor rounds retain every authored node. -/
theorem grandRounds_structural (degree : ℕ) {tail : Protocol} (suffix : Presentation tail)
    (valid : suffix.Structural) (count : ℕ) : (grandRounds degree suffix count).Structural := by
  induction count with
  | zero => exact valid
  | succ count ih => exact ih

/-- Interpolation draws retain every authored node. -/
theorem interpolation_structural {tail : Protocol} (suffix : Presentation tail)
    (valid : suffix.Structural) (count : ℕ) : (interpolation suffix count).Structural := by
  induction count with
  | zero => exact valid
  | succ count ih => exact ih

/-- Product-tree layers use structural normalization for all coefficient messages and draws. -/
theorem grandProduct_structural {tail : Protocol} (suffix : Presentation tail)
    (valid : suffix.Structural) (layers : List ℕ) (used : ℕ) :
    (grandProduct suffix layers used).Structural := by
  induction layers generalizing used with
  | nil => exact valid
  | cons lanes rest ih =>
    apply grandRounds_structural
    exact fun _ => interpolation_structural _ (ih (used + lanes)) lanes

/-- The bus protocol normalizes without causal projection. -/
theorem busPresentation_structural (prog : Semantics.Program) (layout : Layout) :
    (busPresentation prog layout).Structural :=
  fun _ => grandProduct_structural _ (fun _ => trivial) _ _

/-- Descending cubic table rounds normalize without causal projection. -/
theorem tableRounds_structural (count : ℕ) : (tableRounds count).Structural := by
  induction count with
  | zero => exact fun _ => trivial
  | succ count ih => exact ih

/-- The table protocol normalizes without causal projection. -/
theorem tablePresentation_structural (layout : Layout) : (tablePresentation layout).Structural :=
  tableRounds_structural layout.maxHeight

/-- The Keccak wire protocol normalizes without causal projection. -/
theorem gkrPresentation_structural (steps : List Keccak.Gkr.WireStep) :
    (gkrPresentation steps).Structural := by
  induction steps with
  | nil => trivial
  | cons step rest ih =>
    cases step with
    | message =>
      rw [gkrPresentation_message]
      change ∀ _, _
      exact fun _ => ih
    | challenge =>
      rw [gkrPresentation_challenge]
      change (gkrPresentation rest).Structural
      exact ih

/-- Ring-switching scalar draws normalize without causal projection. -/
theorem ringPresentation_structural (count : ℕ) : (ringPresentation count).Structural := by
  induction count with
  | zero => trivial
  | succ count ih => exact ih

/-- Every outer stage retains the authored protocol nodes under concrete normalization. -/
theorem outerPresentation_structural (prog : Semantics.Program) (layout : Layout) (packs : ℕ) :
    (outerPresentation prog layout packs).Structural :=
  Presentation.Structural.append _ _
    (Presentation.Structural.append _ _
      (Presentation.Structural.append _ _
        (Presentation.Structural.append _ _ (busPresentation_structural prog layout)
          (tablePresentation_structural layout)) trivial)
      (gkrPresentation_structural _)) (ringPresentation_structural 6)

end LeanVmSecurity.Compiled
