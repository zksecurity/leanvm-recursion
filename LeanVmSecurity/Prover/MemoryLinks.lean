/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.MemoryModel

/-! Closure of the deferred-equality graph under paired edge insertion. -/

@[expose] public section
namespace LeanVmSecurity.Prover
open LeanVmSecurity.Field

/-- Paired edge insertion preserves the invariant when both endpoints are unwritten. -/
theorem Memory.pair_linked (memory result : Memory) (a b : Nat)
    (ca cb : Cell) (ha : memory.cells[a]? = some ca) (hb : memory.cells[b]? = some cb)
    (va : ca.value = none) (vb : cb.value = none) (linked : memory.Linked [])
    (entries : ∀ i : Nat, result.cells[i]? = (memory.cells[i]?).map fun (cell : Cell) =>
      {cell with links := (if i = b then [a] else []) ++ (if i = a then [b] else []) ++ cell.links}) :
    result.Linked [] := by
  intro i cell found
  rw [entries] at found
  obtain ⟨old, oldFound, equal⟩ := Option.map_eq_some_iff.mp found
  subst cell
  obtain ⟨written, edges⟩ := linked i old oldFound
  have unchanged (j : Nat) (other : Cell) (found : memory.cells[j]? = some other) :
      result.cells[j]? = some {other with links :=
        (if j = b then [a] else []) ++ (if j = a then [b] else []) ++ other.links} := by
    rw [entries, found, Option.map_some]
  have oldNone (same : i = a ∨ i = b) : old.value = none := by
    rcases same with rfl | rfl
    · exact (congrArg Cell.value (Option.some.inj (oldFound.symm.trans ha))).trans va
    · exact (congrArg Cell.value (Option.some.inj (oldFound.symm.trans hb))).trans vb
  refine ⟨?_, ?_⟩
  · intro someValue
    have na : i ≠ a := fun h => by rw [oldNone (Or.inl h)] at someValue; cases someValue
    have nb : i ≠ b := fun h => by rw [oldNone (Or.inr h)] at someValue; cases someValue
    simp only [na, nb, ↓reduceIte, List.nil_append, written someValue]
  · intro j hj
    simp only [List.mem_append] at hj
    rcases hj with (newB | newA) | previous
    · by_cases same : i = b
      · simp only [same, ↓reduceIte, List.mem_singleton] at newB
        subst j
        refine ⟨_, unchanged a ca ha, Or.inl ⟨va, ?_⟩⟩
        subst i
        simp only [↓reduceIte, List.mem_append, List.mem_singleton, or_true, true_or]
      · simp only [same, ↓reduceIte] at newB
        cases newB
    · by_cases same : i = a
      · simp only [same, ↓reduceIte, List.mem_singleton] at newA
        subst j
        refine ⟨_, unchanged b cb hb, Or.inl ⟨vb, ?_⟩⟩
        subst i
        simp only [↓reduceIte, List.mem_append, List.mem_singleton, true_or]
      · simp only [same, ↓reduceIte] at newA
        cases newA
    · obtain ⟨other, ho, hn | hp⟩ := edges j previous
      · exact ⟨_, unchanged j other ho, Or.inl ⟨hn.1,
          List.mem_append_right _ hn.2⟩⟩
      · cases hp

/-- Adding both directed edges computes the same cellwise graph update even for a self-edge. -/
theorem Memory.pair_entries (memory : Memory) (a b : Nat) (ca cb : Cell)
    (ha : memory.cells[a]? = some ca) (hb : memory.cells[b]? = some cb) :
    let first := memory.cells.set! a {ca with links := b :: ca.links}
    ∀ i : Nat, (first.set! b {first[b]! with links := a :: first[b]!.links})[i]? =
      (memory.cells[i]?).map fun (cell : Cell) =>
        {cell with links := (if i = b then [a] else []) ++ (if i = a then [b] else []) ++ cell.links} := by
  intro first i
  have ai := (Array.getElem?_eq_some_iff.mp ha).1
  have bi := (Array.getElem?_eq_some_iff.mp hb).1
  have firstB : first[b]? = some first[b]! :=
    Array.getElem?_eq_some_getElem! first b (by simpa only [first, Array.size_set!] using bi)
  by_cases ib : i = b
  · subst i
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt (by simpa only [first, Array.size_set!] using bi)]
    rw [hb, Option.map_some]
    by_cases ba : b = a
    · subst b
      have same : ca = cb := Option.some.inj (ha.symm.trans hb)
      subst cb
      have get : first[a]! = {ca with links := a :: ca.links} := by
        have h := firstB
        simp only [first, Array.set!_eq_setIfInBounds,
          Array.getElem?_setIfInBounds_self_of_lt ai, Option.some.injEq] at h
        exact h.symm
      simp only [get, ↓reduceIte, List.cons_append, List.nil_append]
    · have get : first[b]! = cb := by
        have h := firstB
        simp only [first, Array.set!_eq_setIfInBounds,
          Array.getElem?_setIfInBounds_ne (Ne.symm ba), hb, Option.some.injEq] at h
        exact h.symm
      simp only [get, ba, ↓reduceIte, List.singleton_append]
  · rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne (Ne.symm ib)]
    by_cases ia : i = a
    · subst i
      simp only [first, Array.set!_eq_setIfInBounds,
        Array.getElem?_setIfInBounds_self_of_lt ai, ha, Option.map_some, ib,
        ↓reduceIte, List.singleton_append, List.nil_append]
    · simp only [first, Array.set!_eq_setIfInBounds,
        Array.getElem?_setIfInBounds_ne (Ne.symm ia), ia, ib, ↓reduceIte, List.nil_append]
      cases memory.cells[i]? <;> rfl

/-- Successful deferred equality creation preserves the symmetric unwritten-edge invariant. -/
theorem Memory.equate_linked (memory result : Memory) (a b : Nat)
    (success : memory.equate a b = .ok result) (linked : memory.Linked []) : result.Linked [] := by
  unfold equate at success
  cases ha : memory.cells[a]? with
  | none => simp only [ha] at success; cases success
  | some ca =>
    simp only [ha] at success
    cases hb : memory.cells[b]? with
    | none => simp only [hb] at success; cases success
    | some cb =>
      simp only [hb] at success
      cases va : ca.value with
      | some value =>
        simp only [va] at success
        exact memory.write_linked result b value success linked
      | none =>
        cases vb : cb.value with
        | some value =>
          simp only [va, vb] at success
          exact memory.write_linked result a value success linked
        | none =>
          simp only [va, vb] at success
          change Except.ok _ = Except.ok result at success
          cases success
          apply memory.pair_linked _ a b ca cb ha hb va vb linked
          simpa only [va] using memory.pair_entries a b ca cb ha hb

end LeanVmSecurity.Prover
