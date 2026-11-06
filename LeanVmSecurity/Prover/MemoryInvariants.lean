/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.MemoryModel
public import LeanVmSecurity.Prover.CounterHistory
public import LeanVmSecurity.Prover.Execute

/-! Structural and natural-count invariants of witness-producing memory operations. -/

@[expose] public section
namespace LeanVmSecurity.Prover
open LeanVmSecurity.Field

/-- Natural memory access counts in allocated-cell order. -/
def Memory.naturalCounts (memory : Memory) : Array Nat := memory.cells.map Cell.count

/-- Replacing a cell without changing its count preserves the complete count array. -/
theorem Memory.set_counts (memory : Memory) (i : Nat) (old replacement : Cell)
    (found : memory.cells[i]? = some old) (count : replacement.count = old.count) :
    ({memory with cells := memory.cells.set! i replacement}).naturalCounts = memory.naturalCounts := by
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have entry :=  (Array.getElem?_eq_some_iff.mp found).2
  apply Array.ext
  · simp only [naturalCounts, Array.size_map, Array.size_set!]
  · intro j hj hj'
    have original : j < memory.cells.size := by simpa only [naturalCounts, Array.size_map] using hj'
    simp only [naturalCounts, Array.getElem_map, Array.set!_eq_setIfInBounds]
    rw [Array.getElem_setIfInBounds original]
    split_ifs with equal
    · subst j
      rw [count, entry]
    · rfl

/-- Propagation retains the address book and every natural counter, independently of queue aliases. -/
theorem Memory.spread_preserves (fuel : Nat) (todo : List Nat) (value : E) (memory result : Memory)
    (success : memory.spread fuel todo value = .ok result) :
    result.addresses = memory.addresses ∧ result.naturalCounts = memory.naturalCounts := by
  induction fuel generalizing todo memory with
  | zero =>
    cases todo with
    | nil => cases success; exact ⟨rfl, rfl⟩
    | cons => cases success
  | succ fuel ih =>
    cases todo with
    | nil => cases success; exact ⟨rfl, rfl⟩
    | cons i todo =>
      unfold spread at success
      cases found : memory.cells[i]? with
      | none => simp only [found] at success; cases success
      | some cell =>
        simp only [found] at success
        have continued : ∃ next, next = {memory with cells := memory.cells.set! i ({cell with value := some value, links := []} : Cell)} ∧
            next.spread fuel (cell.links ++ todo) value = .ok result := by
          cases known : cell.value with
          | none => exact ⟨_, rfl, by simpa only [known] using success⟩
          | some previous =>
            by_cases equal : previous = value
            · exact ⟨_, rfl, by simpa only [known, equal, ne_eq, not_true_eq_false, ↓reduceIte] using success⟩
            · simp only [known, equal, ne_eq, not_false_eq_true, ↓reduceIte] at success
              cases success
        obtain ⟨next, rfl, following⟩ := continued
        obtain ⟨addresses, counts⟩ := ih _ _ following
        exact ⟨addresses, counts.trans (memory.set_counts i cell _ found rfl)⟩

/-- Checked writes retain the address space and all natural access counts. -/
theorem Memory.write_preserves (memory result : Memory) (i : Nat) (value : E)
    (success : memory.write i value = .ok result) :
    result.addresses = memory.addresses ∧ result.naturalCounts = memory.naturalCounts :=
  memory.spread_preserves _ [i] value result success

/-- Successful count-preserving updates retain the number of allocated memory cells. -/
theorem Memory.size_of_counts (memory result : Memory) (equal : result.naturalCounts = memory.naturalCounts) :
    result.cells.size = memory.cells.size := by
  have sizes := congrArg Array.size equal
  simpa only [naturalCounts, Array.size_map] using sizes

/-- A completed write preserves the memory dimension as well as the address index. -/
theorem Memory.write_size (memory result : Memory) (i : Nat) (value : E)
    (success : memory.write i value = .ok result) : result.cells.size = memory.cells.size :=
  memory.size_of_counts result (memory.write_preserves result i value success).2

/-- Deferred equality creation retains every memory counter and the address index. -/
theorem Memory.equate_preserves (memory result : Memory) (a b : Nat)
    (success : memory.equate a b = .ok result) :
    result.addresses = memory.addresses ∧ result.naturalCounts = memory.naturalCounts := by
  unfold equate at success
  cases ha : memory.cells[a]? with
  | none => simp only [ha] at success; cases success
  | some ca =>
    simp only [ha] at success
    cases hb : memory.cells[b]? with
    | none => simp only [hb] at success; cases success
    | some cb =>
      simp only [hb] at success
      cases hva : ca.value with
      | some value =>
        simp only [hva] at success
        exact memory.write_preserves result b value success
      | none =>
        cases hvb : cb.value with
        | some value =>
          simp only [hva, hvb] at success
          exact memory.write_preserves result a value success
        | none =>
          simp only [hva, hvb] at success
          change Except.ok _ = Except.ok result at success
          cases success
          let first := {memory with cells := memory.cells.set! a {ca with links := b :: ca.links}}
          have size : b < first.cells.size := by
            simpa only [first, Array.size_set!] using (Array.getElem?_eq_some_iff.mp hb).1
          have found : first.cells[b]? = some first.cells[b]! := Array.getElem?_eq_some_getElem! _ _ size
          refine ⟨rfl, ?_⟩
          simpa only [naturalCounts, first, hva] using
            (first.set_counts b _ {first.cells[b]! with links := a :: first.cells[b]!.links} found rfl).trans
              (memory.set_counts a ca {ca with links := b :: ca.links} ha rfl)

/-- Incrementing one access changes exactly its selected natural counter. -/
theorem Memory.bump_naturalCounts (memory result : Memory) (i : Nat) (count : K)
    (success : memory.bump i = .ok (count, result)) :
    ∃ cell, memory.cells[i]? = some cell ∧ count = gpow cell.count ∧
      result.addresses = memory.addresses ∧ result.cells.size = memory.cells.size ∧
      result.naturalCounts = memory.naturalCounts.set! i (cell.count + 1) := by
  unfold bump at success
  cases found : memory.cells[i]? with
  | none => simp only [found] at success; cases success
  | some cell =>
    simp only [found] at success
    change Except.ok _ = Except.ok (count, result) at success
    cases success
    refine ⟨cell, rfl, rfl, rfl, by rw [Array.size_set!], ?_⟩
    apply Array.ext
    · simp only [naturalCounts, Array.size_map, Array.size_set!]
    · intro j hj hj'
      have inside : j < memory.cells.size := by
        simpa only [naturalCounts, Array.size_set!, Array.size_map] using hj'
      simp only [naturalCounts, Array.getElem_map, Array.set!_eq_setIfInBounds]
      rw [Array.getElem_setIfInBounds inside, Array.getElem_setIfInBounds (by simpa only [Array.size_map] using inside)]
      split <;> simp only [Array.getElem_map]

/-- An allocated memory's natural counts as a finite coordinate function. -/
def Memory.counter (memory : Memory) (i : Fin n) : Nat := (memory.cells[i.val]?.getD {}).count

/-- One successful memory access is exactly one natural-counter history transition. -/
theorem Memory.bump_history (memory result : Memory) (size : memory.cells.size = n)
    (i : Nat) (count : K) (success : memory.bump i = .ok (count, result)) :
    ∃ index : Fin n, index.val = i ∧ count = gpow (memory.counter index) ∧
      CounterHistory memory.counter [(index, memory.counter index)] result.counter ∧
      result.cells.size = n := by
  obtain ⟨cell, found, value, _, preserved, counters⟩ := memory.bump_naturalCounts result i count success
  let index : Fin n := ⟨i, by rw [← size]; exact (Array.getElem?_eq_some_iff.mp found).1⟩
  refine ⟨index, rfl, ?_, ?_, preserved.trans size⟩
  · simpa only [counter, index, found, Option.getD_some] using value
  · have updated : result.counter = Function.update memory.counter index (memory.counter index + 1) := by
      funext j
      have current : j.val < memory.cells.size := by rw [size]; exact j.isLt
      have next : j.val < result.cells.size := by rw [preserved]; exact current
      have equal := congrArg (fun a : Array Nat => a[j.val]?.getD 0) counters
      simp only [naturalCounts, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
        Array.getElem?_map, Array.size_map, Array.getElem?_eq_getElem current,
        Array.getElem?_eq_getElem next, Option.map_some, Option.getD_some] at equal
      simp only [counter, Array.getElem?_eq_getElem current, Array.getElem?_eq_getElem next,
        Option.getD_some, Function.update_apply, Fin.ext_iff]
      by_cases same : j.val = i
      · have ji : j = index := Fin.ext same
        subst j
        simp only [index, found, Option.getD_some] at equal ⊢
        have cellCount : memory.cells[i].count = cell.count := congrArg Cell.count (Array.getElem?_eq_some_iff.mp found).2
        rw [cellCount]
        simpa only [(Array.getElem?_eq_some_iff.mp found).1, ↓reduceIte, Option.getD_some] using equal
      · simp only [index, same, ↓reduceIte]
        simpa only [Array.getElem?_eq_getElem current, Option.map_some, Option.getD_some,
          show i ≠ j.val by omega, ↓reduceIte] using equal
    rw [updated]
    exact CounterHistory.cons _ index (CounterHistory.nil _)

/-- A count update preserves every written value and pending equality edge. -/
theorem Memory.bump_linked (memory result : Memory) (i : Nat) (count : K)
    (success : memory.bump i = .ok (count, result)) (linked : memory.Linked []) :
    result.Linked [] := by
  unfold bump at success
  cases found : memory.cells[i]? with
  | none => simp only [found] at success; cases success
  | some cell =>
    simp only [found] at success
    change Except.ok _ = Except.ok (count, result) at success
    cases success
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    intro j c hj
    have original : ∃ old, memory.cells[j]? = some old ∧ old.value = c.value ∧ old.links = c.links := by
      by_cases equal : i = j
      · subst j
        simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt inside,
          Option.some.injEq] at hj
        subst c
        exact ⟨cell, found, rfl, rfl⟩
      · exact ⟨c, by simpa only [Array.set!_eq_setIfInBounds,
          Array.getElem?_setIfInBounds_ne equal] using hj, rfl, rfl⟩
    obtain ⟨old, ho, hv, he⟩ := original
    obtain ⟨written, edges⟩ := linked j old ho
    refine ⟨fun h => he ▸ written (hv ▸ h), ?_⟩
    intro k hk
    obtain ⟨other, hother, hn | hp⟩ := edges k (he.symm ▸ hk)
    · by_cases equal : i = k
      · subst k
        have same : cell = other := Option.some.inj (found.symm.trans hother)
        subst other
        exact ⟨{cell with count := cell.count + 1}, by
          simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt inside],
          Or.inl hn⟩
      · exact ⟨other, by simpa only [Array.set!_eq_setIfInBounds,
          Array.getElem?_setIfInBounds_ne equal] using hother, Or.inl hn⟩
    · cases hp

/-- An ordered access fold records all natural counters without identifying repeated indices. -/
theorem bumpForIn_history (cells : List Nat) (memory result : Memory) (size : memory.cells.size = n)
    (initialCounts counts : Array K)
    (success : (forIn cells (memory, initialCounts) fun i state => do
      let (count, next) ← state.1.bump i
      pure (ForInStep.yield (next, state.2.push count))) = .ok (result, counts)) :
    ∃ events : List (Fin n × Nat), CounterHistory memory.counter events result.counter ∧
      events.map (fun event => event.1.val) = cells ∧
      counts.toList = initialCounts.toList ++ events.map (fun event => gpow event.2) ∧
      result.cells.size = n ∧ result.addresses = memory.addresses ∧
      (∀ assignment, result.Models assignment ↔ memory.Models assignment) ∧
      (memory.Linked [] → result.Linked []) := by
  induction cells generalizing memory initialCounts with
  | nil =>
    change Except.ok (memory, initialCounts) = Except.ok (result, counts) at success
    cases success
    exact ⟨[], CounterHistory.nil _, rfl, by rw [List.map_nil, List.append_nil], size,
      rfl, fun _ => Iff.rfl, id⟩
  | cons i cells ih =>
    simp only [List.forIn_cons] at success
    cases step : memory.bump i with
    | error error => simp only [step, bind, Except.bind] at success; cases success
    | ok pair =>
      obtain ⟨count, next⟩ := pair
      simp only [step, bind, Except.bind, pure, Except.pure] at success
      obtain ⟨index, indexValue, countValue, first, nextSize⟩ := memory.bump_history next size i count step
      obtain ⟨events, history, indices, values, resultSize, addresses, models, linked⟩ :=
        ih next nextSize (initialCounts.push count) success
      obtain ⟨_, _, _, address, _, _⟩ := memory.bump_naturalCounts next i count step
      refine ⟨(index, memory.counter index) :: events, ?_, ?_, ?_, resultSize,
        addresses.trans address, ?_, ?_⟩
      · simpa only [List.singleton_append] using first.append history
      · simp only [List.map_cons, indexValue, indices]
      · simpa only [Array.toList_push, List.map_cons, List.append_assoc, List.singleton_append,
          countValue] using values
      · intro assignment
        exact (models assignment).trans (memory.bump_models next i count step assignment)
      · intro before
        exact linked (memory.bump_linked next i count step before)

/-- Successful ordered accesses produce the exact chronological memory-counter history. -/
theorem bumpAll_history (memory result : Memory) (size : memory.cells.size = n)
    (cells : Array Nat) (counts : Array K) (success : bumpAll memory cells = .ok (counts, result)) :
    ∃ events : List (Fin n × Nat), CounterHistory memory.counter events result.counter ∧
      events.map (fun event => event.1.val) = cells.toList ∧
      counts.toList = events.map (fun event => gpow event.2) ∧
      result.cells.size = n ∧ result.addresses = memory.addresses ∧
      (∀ assignment, result.Models assignment ↔ memory.Models assignment) ∧
      (memory.Linked [] → result.Linked []) := by
  unfold bumpAll at success
  dsimp only at success
  rw [← Array.forIn_toList] at success
  change ((forIn cells.toList (memory, (#[] : Array K)) fun i state => do
      let (count, next) ← state.1.bump i
      pure (ForInStep.yield (next, state.2.push count))) >>= fun pair =>
        pure (pair.2, pair.1)) = .ok (counts, result) at success
  have unpack : ∃ next values, (forIn cells.toList (memory, (#[] : Array K)) fun i state => do
      let (count, next) ← state.1.bump i
      pure (ForInStep.yield (next, state.2.push count))) = .ok (next, values) ∧
        values = counts ∧ next = result := by
    generalize he : (forIn cells.toList (memory, (#[] : Array K)) fun i state => do
      let (count, next) ← state.1.bump i
      pure (ForInStep.yield (next, state.2.push count))) = outcome at success ⊢
    cases outcome with
    | error error => cases success
    | ok pair =>
      obtain ⟨next, values⟩ := pair
      change Except.ok (values, next) = Except.ok (counts, result) at success
      cases success
      exact ⟨result, counts, rfl, rfl, rfl⟩
  obtain ⟨next, values, loop, hv, hn⟩ := unpack
  subst next
  subst values
  simpa only [Array.toList_empty, List.nil_append] using
    bumpForIn_history cells.toList memory result size #[] counts loop

end LeanVmSecurity.Prover
