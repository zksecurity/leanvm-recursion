/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.MemoryEffect

/-! Checked memory accesses interpreted in arbitrary total assignments of the completed memory. -/

@[expose] public section
namespace LeanVmSecurity.Prover
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Successful exception-valued list traversal retains the exact input/output relation in order. -/
theorem list_mapM_ok {α β : Type} (f : α → Except Error β) (items : List α) (values : List β)
    (success : items.mapM f = .ok values) :
    List.Forall₂ (fun item value => f item = .ok value) items values := by
  induction items generalizing values with
  | nil =>
    change Except.ok [] = Except.ok values at success
    cases success
    exact .nil
  | cons item items ih =>
    rw [List.mapM_cons] at success
    obtain ⟨value, found, rest⟩ := (except_bind_ok _ _ _).mp success
    obtain ⟨tail, following, rest⟩ := (except_bind_ok _ _ _).mp rest
    change Except.ok (value :: tail) = Except.ok values at rest
    cases rest
    exact .cons found (ih tail following)

/-- Successful exception-valued array traversal retains the exact indexed relation. -/
theorem array_mapM_ok {α β : Type} (f : α → Except Error β) (items : Array α) (values : Array β)
    (success : items.mapM f = .ok values) :
    List.Forall₂ (fun item value => f item = .ok value) items.toList values.toList := by
  rw [Array.mapM_eq_mapM_toList] at success
  generalize found : items.toList.mapM f = outcome at success
  cases outcome with
  | error error => cases success
  | ok result =>
    change Except.ok result.toArray = Except.ok values at success
    cases success
    simpa only [List.toList_toArray] using list_mapM_ok f items.toList result found

/-- A checked resolution always identifies the requested power of the generator. -/
theorem Memory.resolve_sound (memory : Memory) (address : K) (i : Nat)
    (success : memory.resolve address = .ok i) : address = gpow i ∧ i < memory.cells.size := by
  unfold resolve at success
  cases found : memory.addresses.lookup address with
  | none => simp only [found] at success; cases success
  | some index =>
    simp only [found] at success
    split at success
    · next inside =>
      change Except.ok index.val = Except.ok i at success
      cases success
      exact ⟨memory.addresses.lookup_sound address index found, inside⟩
    · cases success

/-- Every successful address-array lookup resolves exactly the supplied addresses in order. -/
theorem resolveAll_sound (memory : Memory) (addresses : Array K) (cells : Array Nat)
    (success : resolveAll memory addresses = .ok cells) :
    cells.map gpow = addresses ∧ ∀ i ∈ cells, i < memory.cells.size := by
  have spec : ∀ {addresses : List K} {cells : List Nat},
      List.Forall₂ (fun address i => memory.resolve address = .ok i) addresses cells →
        cells.map gpow = addresses ∧ ∀ i ∈ cells, i < memory.cells.size := by
    intro addresses cells relation
    induction relation with
    | nil => exact ⟨rfl, by simp only [List.not_mem_nil, false_implies, implies_true]⟩
    | @cons address i addresses cells found rest ih =>
      refine ⟨congrArg₂ List.cons (memory.resolve_sound address i found).1.symm ih.1, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact (memory.resolve_sound address j found).2
      · exact ih.2 j hj
  obtain ⟨mapped, bounded⟩ := spec (array_mapM_ok memory.resolve addresses cells success)
  exact ⟨Array.toList_inj.mp (by simpa only [Array.toList_map] using mapped),
    fun i hi => bounded i (Array.mem_toList_iff.mpr hi)⟩

/-- Successful initialized reads are exactly the total assignment at their addressed cell. -/
theorem Memory.read_realizes (memory : Memory) (read : K → E)
    (model : memory.Models (fun i => read (gpow i))) (address : K) (i : Nat) (value : E)
    (resolved : memory.resolve address = .ok i) (found : memory.read i = .ok value) :
    read address = value := by
  rw [(memory.resolve_sound address i resolved).1]
  exact memory.read_models i value found _ model

/-- A completed write fixes its destination in every extending total assignment. -/
theorem Memory.write_realizes (memory result : Memory) (read : K → E)
    (model : result.Models (fun i => read (gpow i))) (address : K) (i : Nat) (value : E)
    (resolved : memory.resolve address = .ok i) (written : memory.write i value = .ok result) :
    read address = value := by
  rw [(memory.resolve_sound address i resolved).1]
  exact (memory.write_models result i value written _ model).2

/-- A successful base-word admission proves both membership in the base field and its exact low limb. -/
theorem requireK_sound (value : E) (word : K) (success : requireK value = .ok word) :
    IsInK value ∧ word = value.limb 0 := by
  unfold requireK at success
  split at success
  · next inside => cases success; exact ⟨inside, rfl⟩
  · cases success

/-- A successful read-array traversal returns exactly the extending assignment at every cell. -/
theorem readAll_models (memory : Memory) (cells : Array Nat) (values : Array E)
    (success : readAll memory cells = .ok values) (assignment : Nat → E)
    (model : memory.Models assignment) : values = cells.map assignment := by
  have spec : ∀ {indices : List Nat} {words : List E},
      List.Forall₂ (fun i value => memory.read i = .ok value) indices words →
        words = indices.map assignment := by
    intro indices words relation
    induction relation with
    | nil => rfl
    | @cons i value indices words found rest ih =>
      exact congrArg₂ List.cons (memory.read_models i value found assignment model).symm ih
  have equal := spec (array_mapM_ok memory.read cells values success)
  exact Array.toList_inj.mp (by simpa only [Array.toList_map] using equal)

/-- Successful indexed reads recover the extending total reader in address order. -/
theorem readAll_resolved (memory : Memory) (addresses : Array K) (cells : Array Nat) (values : Array E)
    (resolved : resolveAll memory addresses = .ok cells) (found : readAll memory cells = .ok values)
    (read : K → E) (model : memory.Models (fun i => read (gpow i))) :
    values = addresses.map read := by
  rw [readAll_models memory cells values found _ model]
  have indices := (resolveAll_sound memory addresses cells resolved).1
  simpa only [Array.map_map, Function.comp_def] using congrArg (Array.map read) indices

end LeanVmSecurity.Prover
