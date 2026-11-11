/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.StatementEncoding

/-! Successful reader actions retain their original result equations without extra checks or reads. -/

set_option autoImplicit false
set_option smartUnfolding false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader
open LeanVmSecurity.Field

/-- Retain a successful pure decoding equation as erased proof data. -/
def withResultProof {α : Type} (action : Except String α) :
    Except String {value : α // action = .ok value} :=
  match _found : action with
  | .error message => .error message
  | .ok value => .ok ⟨value, rfl⟩

/-- Erasing the retained equation recovers the identical original computation. -/
theorem withResultProof_val {α : Type} (action : Except String α) :
    Subtype.val <$> withResultProof action = action := by
  cases action <;> rfl

/-- Retain an advice action's exact successful result and channel states as erased proof data. -/
def Decode.withResultProof {α : Type} (action : Decode α) :
    Decode {value : α // ∃ before after, action before = .ok (value, after)} := fun before =>
  match found : action before with
  | .error message => .error message
  | .ok (value, after) => .ok (⟨value, ⟨before, after, found⟩⟩, after)

/-- Proof retention leaves every advice value and final channel state unchanged. -/
theorem Decode.withResultProof_val {α : Type} (action : Decode α) :
    Subtype.val <$> action.withResultProof = action := by
  funext before
  change (action.withResultProof before).map (fun pair => (pair.1.val, pair.2)) = action before
  unfold Decode.withResultProof
  split <;> rename_i found <;> exact found.symm

/-- A successful demanded span read returns exactly its requested number of cells. -/
theorem Span.cells_size (span : Span) (start count : Nat) (cells : Array E)
    (checked : span.cells start count = .ok cells) : cells.size = count := by
  let source := (Array.range count).toVector
  let action := source.mapM (fun i => span.cell (start + i))
  have projected : Vector.toArray <$> action = span.cells start count := by
    exact Vector.toArray_mapM
  cases found : action with
  | error message =>
    rw [found] at projected
    rw [← projected] at checked
    cases checked
  | ok values =>
    rw [found] at projected
    have same : values.toArray = cells := Except.ok.inj (projected.trans checked)
    rw [← same, Vector.size_toArray]
    exact Array.size_range

/-- Reading a complete advice destination preserves its requested width. -/
theorem pop_size (name : String) (width : Nat) (before after : Channels) (cells : Array E)
    (checked : pop name width before = .ok (cells, after)) : cells.size = width := by
  change (popRegion name width before >>= fun pair =>
    (pair.1.cells 0 width).map (fun values => (values, pair.2))) = .ok (cells, after) at checked
  cases region : popRegion name width before with
  | error message =>
    simp only [region, bind, Except.bind] at checked
    cases checked
  | ok pair =>
    simp only [region, bind, Except.bind] at checked
    cases read : pair.1.cells 0 width with
    | error message =>
      rw [read] at checked
      cases checked
    | ok values =>
      rw [read] at checked
      have pairSame : (values, pair.2) = (cells, after) := Except.ok.inj checked
      have same : values = cells := congrArg Prod.fst pairSame
      rw [← same]
      exact Span.cells_size pair.1 0 width values read

end LeanVmSecurity.Recursion.GuestReader
