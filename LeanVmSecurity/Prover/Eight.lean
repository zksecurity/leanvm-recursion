/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic.Linarith

/-! Ordered traversal of fixed eight-lane blocks with a bounded final block. -/
@[expose] public section
namespace LeanVmSecurity.Prover

/-- Finite-index traversal agrees with ascending natural indices. -/
theorem foldFinRange {α : Type} (count : Nat) (step : α → Nat → α) (a : α) :
    Fin.foldl count (fun a i => step a i.val) a = (List.range count).foldl step a := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [Fin.foldl_succ_last,List.range_succ,List.foldl_append]
    simp only [Fin.val_castSucc,Fin.val_last,List.foldl_cons,List.foldl_nil,ih]

/-- Finite-index traversal agrees with the complete ordered finite-index list. -/
theorem foldFinList {α : Type} (count : Nat) (step : α → Fin count → α) (a : α) :
    Fin.foldl count step a = (List.finRange count).foldl step a := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [Fin.foldl_succ_last,List.finRange_succ_last,List.foldl_append,List.foldl_map,ih]
    rfl

/-- Flattening fixed-size blocks retains the complete increasing fold order. -/
theorem foldBlocks {α : Type} (blocks span : Nat) (f : α → Fin (blocks*span) → α) (a : α) :
    Fin.foldl blocks (fun a b => Fin.foldl span (fun a j =>
      f a ⟨b.val*span+j.val,by have := b.isLt; have := j.isLt; nlinarith⟩) a) a =
      Fin.foldl (blocks*span) f a := by
  induction blocks with
  | zero => simp only [Nat.zero_mul,Fin.foldl_zero]
  | succ blocks ih =>
    rw [Fin.foldl_succ_last]
    have old := ih (fun a j => f a ⟨j.val,by have := j.isLt; rw [Nat.succ_mul]; omega⟩)
    simp only [Fin.val_castSucc] at old ⊢
    rw [old]
    conv_rhs => rw [Fin.foldl_congr (Nat.succ_mul blocks span) f,Fin.foldl_add]
    rfl

/-- A fold of identity updates leaves every state unchanged. -/
theorem foldIdentity {α : Type} (count : Nat) (a : α) : Fin.foldl count (fun state _ => state) a = a := by
  induction count with
  | zero => rfl
  | succ count ih => rw [Fin.foldl_succ_last,ih]

/-- Padding the index space with identity updates preserves the ordered traversal. -/
theorem foldPadded {α : Type} (count extra : Nat) (step : α → Fin count → α) (a : α) :
    Fin.foldl (count+extra) (fun state i =>
      if h : i.val < count then step state ⟨i.val,h⟩ else state) a = Fin.foldl count step a := by
  rw [Fin.foldl_add]
  have outside (i : Fin extra) : ¬ count+i.val < count := by omega
  simp only [Fin.val_castLE,Fin.val_natAdd,Fin.isLt,↓reduceDIte,outside,foldIdentity]

/-- Traverse eight consecutive lanes per block, skipping only absent final lanes. -/
@[specialize] def foldEight {α : Type} (count : Nat) (step : α → Fin count → α) (a : α) : α :=
  Fin.foldl ((count+7)/8) (fun state block =>
    Fin.foldl 8 (fun state lane =>
      if h : block.val*8+lane.val < count then step state ⟨block.val*8+lane.val,h⟩ else state) state) a

/-- Eight-lane blocking retains every ordered state update. -/
theorem foldEight_eq {α : Type} (count : Nat) (step : α → Fin count → α) (a : α) :
    foldEight count step a = Fin.foldl count step a := by
  unfold foldEight
  rw [foldBlocks ((count+7)/8) 8 (fun state i => if h : i.val < count then step state ⟨i.val,h⟩ else state)]
  have padded : ((count+7)/8)*8 = count+(((count+7)/8)*8-count) := by omega
  rw [Fin.foldl_congr padded]
  exact foldPadded count _ step a

/-- Apply all eight lane closures in order with fixed finite indices. -/
@[inline] def foldLanes {α : Type} (step : α → Fin 8 → α) (a : α) : α :=
  let a := step a 0
  let a := step a 1
  let a := step a 2
  let a := step a 3
  let a := step a 4
  let a := step a 5
  let a := step a 6
  step a 7

/-- Fixed lane calls preserve the complete finite traversal. -/
theorem foldLanes_eq {α : Type} (step : α → Fin 8 → α) (a : α) :
    foldLanes step a = Fin.foldl 8 step a := by
  rfl

/-- Load one fixed eight-lane block before applying its ordered lane updates. -/
@[specialize] def foldEightLoaded {α β : Type} (count : Nat) (load : Nat → β)
    (step : β → Fin 8 → α → α) (a : α) : α :=
  Fin.foldl ((count+7)/8) (fun state block =>
    let packed := load block.val
    foldLanes (fun state lane =>
      if block.val*8+lane.val < count then step packed lane state else state) state) a

/-- A packed block's lane refinement certifies the complete blocked traversal. -/
theorem foldEightLoaded_eq {α β : Type} (count : Nat) (load : Nat → β)
    (step : β → Fin 8 → α → α) (reference : α → Fin count → α)
    (same : ∀ block lane (bound : block*8+lane.val < count) state,
      step (load block) lane state = reference state ⟨block*8+lane.val,bound⟩) (a : α) :
    foldEightLoaded count load step a = Fin.foldl count reference a := by
  rw [← foldEight_eq count reference a]
  unfold foldEightLoaded foldEight
  simp only [foldLanes_eq]
  apply congrArg (fun update => Fin.foldl ((count+7)/8) update a)
  funext state block
  apply congrArg (fun update => Fin.foldl 8 update state)
  funext state lane
  split
  · exact same block.val lane _ state
  · rfl

end LeanVmSecurity.Prover
