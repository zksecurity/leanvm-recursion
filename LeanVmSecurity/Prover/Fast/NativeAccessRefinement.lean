/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.NativeRefinement

/-! Refinement of ordered packed-memory reads and access-count accumulation. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast.Native
open LeanVmSecurity.Field BF64

/-- Mapping a state interpretation through a finite exception-producing fold preserves failures. -/
theorem foldlM_map {α β ι : Type} (view : α → β)
    (f : α → ι → Except Error α) (g : β → ι → Except Error β)
    (step : ∀ state i, (f state i).map view = g (view state) i)
    (items : List ι) (state : α) :
    (items.foldlM f state).map view = items.foldlM g (view state) := by
  induction items generalizing state with
  | nil => rfl
  | cons i items ih =>
    simp only [List.foldlM_cons]
    have hs := step state i
    cases he : f state i with
    | error error =>
      simp only [he, Except.map] at hs
      rw [← hs]
      rfl
    | ok next =>
      simp only [he, Except.map] at hs
      rw [← hs]
      exact ih next

/-- Ordered list reads preserve every initialized word and the first failing access. -/
theorem readList_eq (memory : WordMemory n) (cells : List Nat) :
    (cells.mapM memory.read).map (List.map WordExt3.toField) =
      cells.mapM memory.view.read := by
  induction cells with
  | nil => rfl
  | cons i cells ih =>
    simp only [List.mapM_cons]
    have hs := WordMemory.read_eq memory i
    cases he : memory.read i with
    | error error =>
      simp only [he, Except.map] at hs
      rw [← hs]
      rfl
    | ok value =>
      simp only [he, Except.map] at hs
      rw [← hs]
      cases ht : cells.mapM memory.read <;>
        simp only [ht, Except.map] at ih <;> rw [← ih] <;> rfl

/-- Packed array reads implement the reference loop, including its exact error precedence. -/
theorem readAll_eq (memory : WordMemory n) (cells : Array Nat) :
    (readAll memory cells).map (Array.map WordExt3.toField) =
      Prover.readAll memory.view cells := by
  simp only [readAll, Prover.readAll, Array.mapM_eq_mapM_toList]
  have hs := readList_eq memory cells.toList
  cases he : cells.toList.mapM memory.read <;>
    simpa only [he, Except.map, Functor.map, Except.map, List.map_toArray] using
      congrArg (Except.map List.toArray) hs

/-- Sequential count accumulation commutes with the packed-memory interpretation. -/
theorem bumpForIn_eq (book : WordBook n)
    (correct : ∀ i : Fin n, (Packed.read book.powers i).toField = gpow i.val)
    (cells : List Nat) (memory : WordMemory n) (counts : Array Word) :
    (forIn cells (memory, counts) fun i state => do
      let (count, next) ← bump book state.1 i
      pure (ForInStep.yield (next, state.2.push count))).map
        (fun state : WordMemory n × Array Word => (state.1.view, state.2.map Word.toField)) =
    (forIn cells (memory.view, counts.map Word.toField) fun i state => do
      let (count, next) ← state.1.bump i
      pure (ForInStep.yield (next, state.2.push count))) := by
  induction cells generalizing memory counts with
  | nil => rfl
  | cons i cells ih =>
    simp only [List.forIn_cons]
    have hs := bump_eq book correct memory i
    cases he : bump book memory i with
    | error error =>
      simp only [he, Except.map] at hs
      rw [← hs]
      rfl
    | ok pair =>
      obtain ⟨count, next⟩ := pair
      simp only [he, Except.map] at hs
      rw [← hs]
      simpa only [he, bind, Except.bind, pure, Except.pure, Array.map_push] using
        ih next (counts.push count)

/-- The unspecialized packed access loop preserves every alias and every failure. -/
theorem bumpLoop_eq (book : WordBook n)
    (correct : ∀ i : Fin n, (Packed.read book.powers i).toField = gpow i.val)
    (memory : WordMemory n) (cells : Array Nat) :
    (do
      let mut memory := memory
      let mut counts := #[]
      for i in cells do
        let (count, next) ← bump book memory i
        memory := next
        counts := counts.push count
      pure (counts, memory) : Except Error (Array Word × WordMemory n)).map
        (fun pair : Array Word × WordMemory n => (pair.1.map Word.toField, pair.2.view)) =
      Prover.bumpAll memory.view cells := by
  unfold Prover.bumpAll
  dsimp only
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  have hs := bumpForIn_eq book correct cells.toList memory #[]
  simp only [Array.map_empty] at hs
  cases he : forIn cells.toList (memory, (#[] : Array Word)) (fun i state => do
      let (count, next) ← bump book state.1 i
      pure (ForInStep.yield (next, state.2.push count))) <;>
    simp only [he, Except.map] at hs <;> rw [← hs] <;> rfl

/-- The one- and three-access specializations implement the complete reference count loop. -/
theorem bumpAll_eq (book : WordBook n)
    (correct : ∀ i : Fin n, (Packed.read book.powers i).toField = gpow i.val)
    (memory : WordMemory n) (cells : Array Nat) :
    (bumpAll book memory cells).map
      (fun pair => (pair.1.map Word.toField, pair.2.view)) =
      Prover.bumpAll memory.view cells := by
  rw [bumpAll]
  split
  · next h =>
    have hl : cells.toList.length = 3 := by simpa only [Array.length_toList] using h
    obtain ⟨a, b, c, he⟩ := List.length_eq_three.mp hl
    have ha : cells = #[a, b, c] := Array.toList_inj.mp he
    subst cells
    have hs := bumpLoop_eq book correct memory #[a, b, c]
    simpa only [← Array.forIn_toList, List.forIn_cons,
      List.forIn_nil, bind_assoc, pure_bind, List.push_toArray, List.append_nil,
      List.nil_append, List.cons_append, List.getElem!_toArray,
      List.getElem!_cons_zero, List.getElem!_cons_succ] using hs
  · split
    · next h =>
      obtain ⟨a, he⟩ := Array.size_eq_one_iff.mp h
      subst cells
      have hs := bumpLoop_eq book correct memory #[a]
      simpa only [← Array.forIn_toList, List.forIn_cons,
        List.forIn_nil, bind_assoc, pure_bind, List.push_toArray, List.nil_append,
        List.getElem!_toArray, List.getElem!_cons_zero] using hs
    · exact bumpLoop_eq book correct memory cells

end LeanVmSecurity.Prover.Fast.Native
