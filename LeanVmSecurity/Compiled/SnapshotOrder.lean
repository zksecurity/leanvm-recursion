/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.PrefixSnapshot

/-! Production layouts preserve the message orders of frozen authenticated prefixes. -/

set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding true
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

@[expose] public section
namespace LeanVmSecurity.Compiled
open LeanVmSecurity.Field LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs
attribute [local instance 3000] RingSwitch.sampleableE RingSwitch.sampleableK

/-- An equality-ordered head and an ordered suffix preserve decoding order under append. -/
theorem Presentation.append_decodingOrdered {first second : Protocol}
    (head : Presentation first) (tail : Presentation second) (valid : head.Structural)
    (orders : MessageOrders tail.coin)
    (left : head.DecodingOrdered (MessageOrders.equality head.coin)) (right : tail.DecodingOrdered orders) :
    (head.append tail).DecodingOrdered (Presentation.appendOrders tail orders head valid) := by
  induction head with
  | refine wire projection ih => exact valid.elim
  | done => exact right
  | sender encode next ih => exact fun move => ih move (valid move) (left move)
  | reveal encode next ih => exact fun move => ih valid (left move)
  | merkle layout next ih => exact ⟨left.1, ih valid left.2⟩
  | announce encode checked next ih => exact fun move => ih move (valid move) (left move)
  | grind bits next ih => exact fun move => ih valid (left move)
  | challenge move shape draw next ih => exact ih valid left

/-- Appending equality message orders gives equality at every retained commitment. -/
theorem Presentation.appendOrders_equality {first second : Protocol}
    (head : Presentation first) (tail : Presentation second) (valid : head.Structural) :
    Presentation.appendOrders tail (MessageOrders.equality tail.coin) head valid =
      MessageOrders.equality (head.append tail).coin := by
  induction head with
  | refine wire projection ih => exact valid.elim
  | done => rfl
  | sender encode next ih => exact funext fun move => ih move (valid move)
  | reveal encode next ih => exact funext fun _ => ih valid
  | merkle layout next ih => exact Prod.ext rfl (ih valid)
  | announce encode checked next ih => exact funext fun move => ih move (valid move)
  | grind bits next ih => exact funext fun _ => ih valid
  | challenge move shape draw next ih => exact ih valid

/-- Equality decoding order is closed under structural append. -/
theorem Presentation.equalityDecoding_append {first second : Protocol}
    (head : Presentation first) (tail : Presentation second) (valid : head.Structural)
    (left : head.DecodingOrdered (MessageOrders.equality head.coin))
    (right : tail.DecodingOrdered (MessageOrders.equality tail.coin)) :
    (head.append tail).DecodingOrdered (MessageOrders.equality (head.append tail).coin) := by
  rw [← head.appendOrders_equality tail valid]
  exact head.append_decodingOrdered tail valid _ left right

/-- Public cofactor coefficients impose no commitment decoding condition. -/
theorem grandRounds_decodingOrdered (degree : ℕ) {tail : Protocol} (suffix : Presentation tail)
    (valid : suffix.DecodingOrdered (MessageOrders.equality suffix.coin)) (count : ℕ) :
    (grandRounds degree suffix count).DecodingOrdered (MessageOrders.equality (grandRounds degree suffix count).coin) := by
  induction count with
  | zero => exact valid
  | succ count ih => exact fun _ => ih

/-- Public interpolation challenges preserve equality decoding order. -/
theorem interpolation_decodingOrdered {tail : Protocol} (suffix : Presentation tail)
    (valid : suffix.DecodingOrdered (MessageOrders.equality suffix.coin)) (count : ℕ) :
    (interpolation suffix count).DecodingOrdered (MessageOrders.equality (interpolation suffix count).coin) := by
  induction count with
  | zero => exact valid
  | succ count ih => exact ih

/-- Public product-tree rounds preserve equality decoding order. -/
theorem grandProduct_decodingOrdered {tail : Protocol} (suffix : Presentation tail)
    (valid : suffix.DecodingOrdered (MessageOrders.equality suffix.coin)) (layers : List ℕ) (used : ℕ) :
    (grandProduct suffix layers used).DecodingOrdered (MessageOrders.equality (grandProduct suffix layers used).coin) := by
  induction layers generalizing used with
  | nil => exact valid
  | cons lanes rest ih =>
      apply grandRounds_decodingOrdered
      exact fun _ => interpolation_decodingOrdered _ (ih (used + lanes)) lanes

/-- Bus coefficients and terminal values are public messages. -/
theorem busPresentation_decodingOrdered (prog : Semantics.Program) (layout : Layout) :
    (busPresentation prog layout).DecodingOrdered (MessageOrders.equality (busPresentation prog layout).coin) :=
  fun _ => grandProduct_decodingOrdered _ (fun _ => trivial) _ _

/-- Cubic table coefficients and terminal values are public messages. -/
theorem tableRounds_decodingOrdered (count : ℕ) :
    (tableRounds count).DecodingOrdered (MessageOrders.equality (tableRounds count).coin) := by
  induction count with
  | zero => exact fun _ => trivial
  | succ count ih => exact fun _ => ih

/-- Keccak's scalar messages and challenges need no commitment decoding. -/
theorem gkrPresentation_decodingOrdered (steps : List Keccak.Gkr.WireStep) :
    (gkrPresentation steps).DecodingOrdered (MessageOrders.equality (gkrPresentation steps).coin) := by
  induction steps with
  | nil => trivial
  | cons step rest ih =>
      cases step with
      | message => rw [gkrPresentation_message]; exact fun _ => ih
      | challenge => rw [gkrPresentation_challenge]; exact ih

/-- Ring-switching draws preserve equality decoding order. -/
theorem ringPresentation_decodingOrdered (count : ℕ) :
    (ringPresentation count).DecodingOrdered (MessageOrders.equality (ringPresentation count).coin) := by
  induction count with
  | zero => trivial
  | succ count ih => exact ih

/-- All outer coefficients are public; equality is their exact decoding order. -/
theorem outerPresentation_decodingOrdered (prog : Semantics.Program) (layout : Layout) (packs : ℕ) :
    (outerPresentation prog layout packs).DecodingOrdered
      (MessageOrders.equality (outerPresentation prog layout packs).coin) := by
  apply Presentation.equalityDecoding_append _ _
    (Presentation.Structural.append _ _
      (Presentation.Structural.append _ _
        (Presentation.Structural.append _ _ (busPresentation_structural _ _) (tablePresentation_structural _)) trivial)
      (gkrPresentation_structural _)) _ (ringPresentation_decodingOrdered 6)
  apply Presentation.equalityDecoding_append _ _
    (Presentation.Structural.append _ _
      (Presentation.Structural.append _ _ (busPresentation_structural _ _) (tablePresentation_structural _)) trivial)
    _ (gkrPresentation_decodingOrdered _)
  apply Presentation.equalityDecoding_append _ _
    (Presentation.Structural.append _ _ (busPresentation_structural _ _) (tablePresentation_structural _)) _ (by trivial)
  exact Presentation.equalityDecoding_append _ _ (busPresentation_structural _ _)
    (busPresentation_decodingOrdered _ _) (tableRounds_decodingOrdered _)

/-- Public scalar folds retain the suffix's commitment decoding law. -/
theorem whirRounds_decodingOrdered {tail : Protocol} (suffix : Presentation tail)
    (orders : MessageOrders suffix.coin) (ordered : suffix.DecodingOrdered orders) (count : ℕ) :
    (whirRounds suffix count).DecodingOrdered (roundOrders suffix orders count) := by
  induction count with
  | zero => exact ordered
  | succ count ih => exact fun _ => ih

/-- Every production WHIR commitment decodes raw mask extension to column extension. -/
theorem whirPresentation_decodingOrdered {n : ℕ} (schedule : Whir.Schedule K n) :
    (whirPresentation schedule).DecodingOrdered (whirOrders schedule) := by
  induction schedule with
  | last lanes tail encoding queries =>
      apply whirRounds_decodingOrdered
      exact fun _ _ _ => whirRounds_decodingOrdered .done PUnit.unit trivial tail
  | more lanes encoding queries rest ih =>
      change (whirRounds _ lanes).DecodingOrdered _
      rw [whirOrders]
      apply whirRounds_decodingOrdered
      intro residual
      refine ⟨?_, fun _ _ _ => ih⟩
      intro small large ordered
      have decoded := extensionLayout_mask_mono rest small large ordered
      cases rest <;> exact decoded

/-- The base-field layout has the schedule-indexed column order. -/
theorem baseLayout_decodingOrdered {n : ℕ} (schedule : Whir.Schedule K n) (liveRows : ℕ)
    (small large : ℕ → Option (List K)) (ordered : LeafMaskLE small large) :
    WhirOrder.oracleOrder schedule ((baseLayout schedule liveRows).decode small)
      ((baseLayout schedule liveRows).decode large) := by
  have decoded := baseLayout_mask_mono schedule liveRows small large ordered
  cases schedule <;> exact decoded

/-- Initial and later production commitments preserve the composed message order. -/
theorem composed_decodingOrdered {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) :
    (presentation params).DecodingOrdered (composedOrders params) := by
  intro setup
  constructor
  · intro small large ordered
    exact baseLayout_decodingOrdered params.schedule params.semanticRowWords small large ordered
  · exact Presentation.append_decodingOrdered _ _ (outerPresentation_structural _ _ _) _
      (outerPresentation_decodingOrdered _ _ _) (whirPresentation_decodingOrdered _)

end LeanVmSecurity.Compiled
