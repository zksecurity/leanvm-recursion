/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Instance.Parameters

/-! Announced production layouts and their checked, statement-indexed parameters. -/

@[expose] public section
namespace LeanVmSecurity.Compiled
open LeanVmSecurity.Field LeanVmSecurity.Protocol

/-- The eight setup integers absorbed before the initial commitment. -/
structure Announcement where
  /-- Memory log-size and the six executed row counts. -/
  layout : Layout
  /-- Initial PCS inverse-rate exponent. -/
  rate : ℕ

/-- All public caps required to construct the production stack and query ladder. -/
def Announcement.Valid (prog : Semantics.Program) (announcement : Announcement) : Prop :=
  announcement.layout.Valid ∧ (1 ≤ announcement.rate ∧ announcement.rate ≤ 4) ∧
    (15 ≤ Instance.stackVars prog announcement.layout ∧
      Instance.stackVars prog announcement.layout ≤ 28)

/-- The production caps are finite integer comparisons. -/
instance (prog : Semantics.Program) (announcement : Announcement) : Decidable (announcement.Valid prog) := by
  unfold Announcement.Valid Layout.Valid
  letI : Decidable (∀ t : Fin 6, announcement.layout.executed t ≤ 2 ^ Semantics.maxLogRows) :=
    Fintype.decidableForallFintype
  infer_instance

/-- Announcements have structural equality, including all six executed counts. -/
instance : DecidableEq Announcement := fun a b => by
  cases a with | mk a ar =>
    cases b with | mk b br =>
      cases a with | mk ac am =>
        cases b with | mk bc bm =>
          exact decidable_of_iff (ac = bc ∧ am = bm ∧ ar = br) (by constructor <;> intro h <;> cases h <;> simp_all)

/-- The field encoding used by the setup announcement move. -/
def Announcement.scalars (announcement : Announcement) : Fin 8 → E := fun i =>
  E.ofLimbs (K.ofBits
    (if i.val = 0 then announcement.layout.memoryLog
     else if h : i.val < 7 then announcement.layout.executed ⟨i.val - 1, by omega⟩
     else announcement.rate)) 0 0

/-- An announcement and the VM's public input form the compiled statement. -/
structure Statement where
  /-- The setup absorbed before the commitment. -/
  announcement : Announcement
  /-- The four public VM limbs used to seed the transcript. -/
  publicInput : Semantics.PublicInput

/-- Dimensions are existential because distinct statements can have distinct physical stacks. -/
abbrev Parameters (prog : Semantics.Program) (input : Semantics.PublicInput) :=
  Σ vars packs : ℕ, Compose.Parameters prog input vars packs

/-- Typed proofs carry the cap certificate obtained from their setup bytes. -/
abbrev CheckedAnnouncement (prog : Semantics.Program) := {a : Announcement // a.Valid prog}

/-- The checked production parameters retain the announced dimensions and rate. -/
def CheckedAnnouncement.params {prog : Semantics.Program} (announcement : CheckedAnnouncement prog)
    (choices : Instance.JohnsonChoices) (input : Semantics.PublicInput) :=
  Instance.parameters announcement.val.layout prog input announcement.property.1
    announcement.val.rate announcement.property.2.1 announcement.property.2.2 choices


/-- Construct exactly the announced production parameters, rejecting every failed public cap. -/
def paramsOf (prog : Semantics.Program) (choices : Instance.JohnsonChoices)
    (input : Semantics.PublicInput) (announcement : Announcement) : Option (Parameters prog input) :=
  if valid : announcement.Valid prog then
    some ⟨Instance.stackVars prog announcement.layout, Instance.packs announcement.layout,
      CheckedAnnouncement.params ⟨announcement, valid⟩ choices input⟩
  else none

/-- Parameter construction succeeds exactly on the production cap predicate. -/
theorem paramsOf_isSome (prog : Semantics.Program) (choices : Instance.JohnsonChoices)
    (input : Semantics.PublicInput) (announcement : Announcement) :
    (paramsOf prog choices input announcement).isSome = true ↔ announcement.Valid prog := by
  unfold paramsOf
  split <;> simp_all only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true]


end LeanVmSecurity.Compiled
