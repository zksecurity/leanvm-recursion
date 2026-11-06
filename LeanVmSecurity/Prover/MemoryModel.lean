/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Memory

/-! Assignment preservation for write-once memory and deferred equality propagation. -/

@[expose] public section
namespace LeanVmSecurity.Prover
open LeanVmSecurity.Field

/-- A total assignment extends every written cell and satisfies every pending equality. -/
def Memory.Models (memory : Memory) (assignment : Nat → E) : Prop :=
  (∀ i cell, memory.cells[i]? = some cell → ∀ value, cell.value = some value → assignment i = value) ∧
  (∀ i cell, memory.cells[i]? = some cell → ∀ j ∈ cell.links, assignment i = assignment j)

/-- A model of successful propagation models the input memory and the entire write queue. -/
theorem Memory.spread_models (fuel : Nat) (todo : List Nat) (value : E) (memory result : Memory)
    (h : memory.spread fuel todo value = .ok result) (assignment : Nat → E)
    (hm : result.Models assignment) :
    memory.Models assignment ∧ ∀ i ∈ todo, assignment i = value := by
  induction fuel generalizing todo memory with
  | zero =>
    cases todo with
    | nil => cases h; exact ⟨hm, by simp only [List.not_mem_nil, false_implies, implies_true]⟩
    | cons i todo => cases h
  | succ fuel ih =>
    cases todo with
    | nil => cases h; exact ⟨hm, by simp only [List.not_mem_nil, false_implies, implies_true]⟩
    | cons i todo =>
      have original := h
      unfold spread at h
      cases hc : memory.cells[i]? with
      | none => simp only [hc] at h; cases h
      | some cell =>
        simp only [hc] at h
        have hi : i < memory.cells.size := (Array.getElem?_eq_some_iff.mp hc).1
        have previous : ∀ v, cell.value = some v → v = value := by
          intro v hv
          by_contra hn
          simp [hv, hn] at h
          change Except.error Error.conflict = Except.ok result at h
          cases h
        have next : (memory.spread (fuel + 1) (i :: todo) value) =
            ({memory with cells := memory.cells.set! i {cell with value := some value, links := []}}).spread
              fuel (cell.links ++ todo) value := by
          simp only [spread, hc]
          cases hv : cell.value with
          | none => rfl
          | some v => simp [previous v hv]
        rw [next] at original
        obtain ⟨hn, ht⟩ := ih (cell.links ++ todo)
          {memory with cells := memory.cells.set! i {cell with value := some value, links := []}} original
        have fi : assignment i = value := hn.1 i {cell with value := some value, links := []}
          (by simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt hi]) _ rfl
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro j c hj v hv
          by_cases he : i = j
          · subst j
            have hec : cell = c := Option.some.inj (hc.symm.trans hj)
            subst c
            exact fi.trans (previous v hv).symm
          · exact hn.1 j c (by simpa only [Array.set!_eq_setIfInBounds,
                Array.getElem?_setIfInBounds_ne he] using hj) v hv
        · intro j c hj k hk
          by_cases he : i = j
          · subst j
            have hec : cell = c := Option.some.inj (hc.symm.trans hj)
            subst c
            exact fi.trans (ht k (List.mem_append_left _ hk)).symm
          · exact hn.2 j c (by simpa only [Array.set!_eq_setIfInBounds,
                Array.getElem?_setIfInBounds_ne he] using hj) k hk
        · intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · exact fi
          · exact ht j (List.mem_append_right _ hj)

/-- A successful write preserves all prior constraints and fixes its destination. -/
theorem Memory.write_models (memory result : Memory) (i : Nat) (value : E)
    (h : memory.write i value = .ok result) (assignment : Nat → E)
    (hm : result.Models assignment) : memory.Models assignment ∧ assignment i = value := by
  obtain ⟨before, written⟩ := memory.spread_models _ [i] value result h assignment hm
  exact ⟨before, written i (List.mem_singleton_self _)⟩

/-- A successful initialized read is fixed by every model of the memory. -/
theorem Memory.read_models (memory : Memory) (i : Nat) (value : E)
    (h : memory.read i = .ok value) (assignment : Nat → E) (hm : memory.Models assignment) :
    assignment i = value := by
  unfold read at h
  cases hc : memory.cells[i]? with
  | none => simp only [hc] at h; cases h
  | some cell =>
    simp only [hc] at h
    cases hv : cell.value with
    | none => simp only [hv] at h; cases h
    | some v =>
      simp only [hv] at h
      change Except.ok v = Except.ok value at h
      cases h
      exact hm.1 i cell hc value hv

/-- Adding a deferred equality is exactly conjunction with the corresponding assignment equation. -/
theorem Memory.link_models (memory : Memory) (a b : Nat) (cell : Cell)
    (hc : memory.cells[a]? = some cell) (assignment : Nat → E) :
    ({memory with cells := memory.cells.set! a {cell with links := b :: cell.links}}).Models assignment ↔
      memory.Models assignment ∧ assignment a = assignment b := by
  have ha : a < memory.cells.size := (Array.getElem?_eq_some_iff.mp hc).1
  constructor
  · intro hn
    have edge := hn.2 a {cell with links := b :: cell.links}
      (by simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt ha]) b
      List.mem_cons_self
    refine ⟨⟨?_, ?_⟩, edge⟩
    · intro i c hi v hv
      by_cases hai : a = i
      · subst i
        have hcc : cell = c := Option.some.inj (hc.symm.trans hi)
        subst c
        exact hn.1 a {cell with links := b :: cell.links}
          (by simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt ha]) v hv
      · exact hn.1 i c (by simpa only [Array.set!_eq_setIfInBounds,
            Array.getElem?_setIfInBounds_ne hai] using hi) v hv
    · intro i c hi j hj
      by_cases hai : a = i
      · subst i
        have hcc : cell = c := Option.some.inj (hc.symm.trans hi)
        subst c
        exact hn.2 a {cell with links := b :: cell.links}
          (by simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt ha]) j
          (List.mem_cons_of_mem _ hj)
      · exact hn.2 i c (by simpa only [Array.set!_eq_setIfInBounds,
            Array.getElem?_setIfInBounds_ne hai] using hi) j hj
  · rintro ⟨hm, hab⟩
    constructor
    · intro i c hi v hv
      by_cases hai : a = i
      · subst i
        simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt ha,
          Option.some.injEq] at hi
        subst c
        exact hm.1 a cell hc v hv
      · apply hm.1 i c _ v hv
        simpa only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne hai] using hi
    · intro i c hi j hj
      by_cases hai : a = i
      · subst i
        simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt ha,
          Option.some.injEq] at hi
        subst c
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hab
        · exact hm.2 a cell hc j hj
      · apply hm.2 i c _ j hj
        simpa only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne hai] using hi

/-- Equating two cells preserves all old constraints and enforces their equality, including aliases. -/
theorem Memory.equate_models (memory result : Memory) (a b : Nat)
    (h : memory.equate a b = .ok result) (assignment : Nat → E) (hm : result.Models assignment) :
    memory.Models assignment ∧ assignment a = assignment b := by
  unfold equate at h
  cases ha : memory.cells[a]? with
  | none => simp only [ha] at h; cases h
  | some ca =>
    simp only [ha] at h
    cases hb : memory.cells[b]? with
    | none => simp only [hb] at h; cases h
    | some cb =>
      simp only [hb] at h
      cases hva : ca.value with
      | some value =>
        simp only [hva] at h
        obtain ⟨before, written⟩ := memory.write_models result b value h assignment hm
        exact ⟨before, (before.1 a ca ha value hva).trans written.symm⟩
      | none =>
        cases hvb : cb.value with
        | some value =>
          simp only [hva, hvb] at h
          obtain ⟨before, written⟩ := memory.write_models result a value h assignment hm
          exact ⟨before, written.trans (before.1 b cb hb value hvb).symm⟩
        | none =>
          simp only [hva, hvb] at h
          change Except.ok _ = Except.ok result at h
          cases h
          let first := {memory with cells := memory.cells.set! a {ca with links := b :: ca.links}}
          have hb' : b < first.cells.size := by
            simpa only [first, Array.size_set!] using (Array.getElem?_eq_some_iff.mp hb).1
          have hc' : first.cells[b]? = some first.cells[b]! := Array.getElem?_eq_some_getElem! _ _ hb'
          obtain ⟨before, _⟩ := (first.link_models b a _ hc' assignment).mp
            (by simpa only [Models, first, hva] using hm)
          exact (memory.link_models a b ca ha assignment).mp before

/-- Pending edges join unwritten cells symmetrically, except at nodes awaiting propagation. -/
def Memory.Linked (memory : Memory) (pending : List Nat) : Prop :=
  ∀ i cell, memory.cells[i]? = some cell →
    (cell.value.isSome = true → cell.links = []) ∧
    ∀ j ∈ cell.links, ∃ other, memory.cells[j]? = some other ∧
      (other.value = none ∧ i ∈ other.links ∨ i ∈ pending)

/-- A memory with no pending propagation is modeled by its zero-filled written words. -/
theorem Memory.models_words (memory : Memory) (hl : memory.Linked []) :
    memory.Models (fun i => (memory.cells[i]?.getD {}).value.getD 0) := by
  constructor
  · intro i cell hi value hv
    simp only [hi, Option.getD_some, hv]
  · intro i cell hi j hj
    obtain ⟨empty, edges⟩ := hl i cell hi
    have hv : cell.value = none := by
      cases h : cell.value with
      | none => rfl
      | some value =>
        have he := empty (by simp only [h, Option.isSome_some])
        rw [he] at hj
        cases hj
    obtain ⟨other, ho, hn | hp⟩ := edges j hj
    · simp only [hi, ho, Option.getD_some, hv, hn.1]
    · cases hp

/-- Updating one queued node preserves the pending-edge invariant for the enlarged queue. -/
theorem Memory.setValue_linked (memory : Memory) (i : Nat) (todo : List Nat) (value : E)
    (cell : Cell) (hc : memory.cells[i]? = some cell) (hl : memory.Linked (i :: todo)) :
    ({memory with cells := memory.cells.set! i {cell with value := some value, links := []}}).Linked
      (cell.links ++ todo) := by
  have hi : i < memory.cells.size := (Array.getElem?_eq_some_iff.mp hc).1
  intro j c hj
  by_cases hij : i = j
  · subst j
    simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt hi,
      Option.some.injEq] at hj
    subst c
    exact ⟨fun _ => rfl, by simp only [List.not_mem_nil, false_implies, implies_true]⟩
  · have hj' : memory.cells[j]? = some c := by
      simpa only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne hij] using hj
    obtain ⟨written, edges⟩ := hl j c hj'
    refine ⟨written, ?_⟩
    intro k hk
    obtain ⟨other, ho, hn | hp⟩ := edges k hk
    · by_cases hik : i = k
      · subst k
        have hco : cell = other := Option.some.inj (hc.symm.trans ho)
        subst other
        exact ⟨{cell with value := some value, links := []}, by
          simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt hi],
          Or.inr (List.mem_append_left _ hn.2)⟩
      · exact ⟨other, by simpa only [Array.set!_eq_setIfInBounds,
          Array.getElem?_setIfInBounds_ne hik] using ho, Or.inl hn⟩
    · have hp' : j ∈ todo := (List.mem_cons.mp hp).resolve_left (Ne.symm hij)
      by_cases hik : i = k
      · subst k
        exact ⟨{cell with value := some value, links := []}, by
          simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt hi],
          Or.inr (List.mem_append_right _ hp')⟩
      · exact ⟨other, by simpa only [Array.set!_eq_setIfInBounds,
          Array.getElem?_setIfInBounds_ne hik] using ho, Or.inr (List.mem_append_right _ hp')⟩

/-- Successful propagation consumes the complete queue and restores the pending-edge invariant. -/
theorem Memory.spread_linked (fuel : Nat) (todo : List Nat) (value : E) (memory result : Memory)
    (h : memory.spread fuel todo value = .ok result) (hl : memory.Linked todo) : result.Linked [] := by
  induction fuel generalizing todo memory with
  | zero =>
    cases todo with
    | nil => cases h; exact hl
    | cons i todo => cases h
  | succ fuel ih =>
    cases todo with
    | nil => cases h; exact hl
    | cons i todo =>
      have original := h
      unfold spread at h
      cases hc : memory.cells[i]? with
      | none => simp only [hc] at h; cases h
      | some cell =>
        simp only [hc] at h
        have previous : ∀ v, cell.value = some v → v = value := by
          intro v hv
          by_contra hn
          simp [hv, hn] at h
          change Except.error Error.conflict = Except.ok result at h
          cases h
        have next : memory.spread (fuel + 1) (i :: todo) value =
            ({memory with cells := memory.cells.set! i {cell with value := some value, links := []}}).spread
              fuel (cell.links ++ todo) value := by
          simp only [spread, hc]
          cases hv : cell.value with
          | none => rfl
          | some v => simp [previous v hv]
        rw [next] at original
        exact ih _ _ original (memory.setValue_linked i todo value cell hc hl)

/-- Adding queue entries weakens the pending-edge invariant. -/
theorem Memory.Linked.mono {memory : Memory} {before after : List Nat}
    (hl : memory.Linked before) (hsub : before ⊆ after) : memory.Linked after := by
  intro i cell hi
  obtain ⟨written, edges⟩ := hl i cell hi
  refine ⟨written, ?_⟩
  intro j hj
  obtain ⟨other, ho, hn | hp⟩ := edges j hj
  · exact ⟨other, ho, Or.inl hn⟩
  · exact ⟨other, ho, Or.inr (hsub hp)⟩

/-- A completed write restores the invariant independently of propagation order and aliases. -/
theorem Memory.write_linked (memory result : Memory) (i : Nat) (value : E)
    (h : memory.write i value = .ok result) (hl : memory.Linked []) : result.Linked [] :=
  memory.spread_linked _ [i] value result h (hl.mono (List.nil_subset _))

/-- Fresh memory has no deferred edges or initialized cells. -/
theorem Memory.empty_linked (logSize : Nat) : (Memory.empty logSize).Linked [] := by
  intro i cell hc
  have hcell := (Array.getElem?_eq_some_iff.mp hc).2
  simp only [empty, Array.getElem_replicate] at hcell
  subst cell
  exact ⟨by simp only [Option.isSome_none, Bool.false_eq_true, false_implies],
    by simp only [List.not_mem_nil, false_implies, implies_true]⟩

/-- Count updates preserve the assignment relation without changing any value or deferred edge. -/
theorem Memory.bump_models (memory result : Memory) (i : Nat) (count : K)
    (h : memory.bump i = .ok (count, result)) (assignment : Nat → E) :
    result.Models assignment ↔ memory.Models assignment := by
  unfold bump at h
  cases hc : memory.cells[i]? with
  | none => simp only [hc] at h; cases h
  | some cell =>
    simp only [hc] at h
    change Except.ok _ = Except.ok (count, result) at h
    cases h
    have hi : i < memory.cells.size := (Array.getElem?_eq_some_iff.mp hc).1
    constructor
    · intro hm
      constructor
      · intro j c hj v hv
        by_cases hij : i = j
        · subst j
          have he : cell = c := Option.some.inj (hc.symm.trans hj)
          subst c
          exact hm.1 i {cell with count := cell.count + 1}
            (by simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt hi]) v hv
        · exact hm.1 j c (by simpa only [Array.set!_eq_setIfInBounds,
              Array.getElem?_setIfInBounds_ne hij] using hj) v hv
      · intro j c hj k hk
        by_cases hij : i = j
        · subst j
          have he : cell = c := Option.some.inj (hc.symm.trans hj)
          subst c
          exact hm.2 i {cell with count := cell.count + 1}
            (by simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt hi]) k hk
        · exact hm.2 j c (by simpa only [Array.set!_eq_setIfInBounds,
              Array.getElem?_setIfInBounds_ne hij] using hj) k hk
    · intro hm
      constructor
      · intro j c hj v hv
        by_cases hij : i = j
        · subst j
          simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt hi,
            Option.some.injEq] at hj
          subst c
          exact hm.1 i cell hc v hv
        · apply hm.1 j c _ v hv
          simpa only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne hij] using hj
      · intro j c hj k hk
        by_cases hij : i = j
        · subst j
          simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt hi,
            Option.some.injEq] at hj
          subst c
          exact hm.2 i cell hc k hk
        · apply hm.2 j c _ k hk
          simpa only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne hij] using hj

end LeanVmSecurity.Prover
