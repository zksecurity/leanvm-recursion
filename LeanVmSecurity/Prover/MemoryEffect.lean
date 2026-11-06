/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.MemoryInvariants
public import LeanVmSecurity.Prover.MemoryLinks

/-! Compositional preservation of memory assignments, graph structure and natural counters. -/

@[expose] public section
namespace LeanVmSecurity.Prover
open LeanVmSecurity.Field

/-- A write-producing operation retains the address space and counters and strengthens assignments. -/
structure Memory.Effect (before after : Memory) : Prop where
  /-- The checked address index is unchanged. -/
  addresses : after.addresses = before.addresses
  /-- Every natural read multiplicity is unchanged. -/
  counts : after.naturalCounts = before.naturalCounts
  /-- No initialized value or pending equality is forgotten. -/
  models : ∀ assignment, after.Models assignment → before.Models assignment
  /-- The symmetric pending-equality graph is retained. -/
  linked : before.Linked [] → after.Linked []

/-- Leaving memory unchanged satisfies the write effect. -/
theorem Memory.Effect.refl (memory : Memory) : memory.Effect memory :=
  ⟨rfl, rfl, fun _ => id, id⟩

/-- Write effects compose in execution order. -/
theorem Memory.Effect.trans {first middle last : Memory}
    (left : first.Effect middle) (right : middle.Effect last) : first.Effect last :=
  ⟨right.addresses.trans left.addresses, right.counts.trans left.counts,
    fun assignment model => left.models assignment (right.models assignment model),
    fun linked => right.linked (left.linked linked)⟩

/-- A write effect retains the number of allocated cells. -/
theorem Memory.Effect.size {before after : Memory} (effect : before.Effect after) :
    after.cells.size = before.cells.size := before.size_of_counts after effect.counts

/-- Equal count arrays give equal coordinate functions at every finite dimension. -/
theorem Memory.counter_eq_of_counts (before after : Memory)
    (counts : after.naturalCounts = before.naturalCounts) :
    (after.counter : Fin n → Nat) = before.counter := by
  funext i
  have equal := congrArg (fun a : Array Nat => a[i.val]?.getD 0) counts
  simp only [naturalCounts, Array.getElem?_map] at equal
  cases ha : after.cells[i.val]? <;> cases hb : before.cells[i.val]?
  all_goals simp only [counter, ha, hb, Option.getD_none, Option.getD_some]
  all_goals simpa only [ha, hb, Option.map_some, Option.map_none, Option.getD_none,
      Option.getD_some] using equal

/-- The natural counter function is unaffected by write effects. -/
theorem Memory.Effect.counter {before after : Memory} (effect : before.Effect after) :
    (after.counter : Fin n → Nat) = before.counter := before.counter_eq_of_counts after effect.counts

/-- A successful checked write has the compositional write effect. -/
theorem Memory.write_effect (memory result : Memory) (i : Nat) (value : E)
    (success : memory.write i value = .ok result) : memory.Effect result :=
  ⟨(memory.write_preserves result i value success).1,
    (memory.write_preserves result i value success).2,
    fun assignment model => (memory.write_models result i value success assignment model).1,
    memory.write_linked result i value success⟩

/-- A successful deferred equality has the compositional write effect. -/
theorem Memory.equate_effect (memory result : Memory) (a b : Nat)
    (success : memory.equate a b = .ok result) : memory.Effect result :=
  ⟨(memory.equate_preserves result a b success).1,
    (memory.equate_preserves result a b success).2,
    fun assignment model => (memory.equate_models result a b success assignment model).1,
    memory.equate_linked result a b success⟩

/-- A successful exception bind exposes a successful input and continuation. -/
theorem except_bind_ok {α β : Type} (action : Except Error α) (next : α → Except Error β) (result : β) :
    (action >>= next) = .ok result ↔ ∃ value, action = .ok value ∧ next value = .ok result := by
  cases action with
  | error error =>
    constructor
    · intro h; cases h
    · rintro ⟨_, h, _⟩; cases h
  | ok value =>
    exact ⟨fun h => ⟨value, rfl, h⟩, fun ⟨_, h, rest⟩ => by cases h; exact rest⟩

/-- Allocation advice retains registers and prior memory constraints without emitting a read. -/
theorem allocateAt_effect (frame pointer size : Nat) (machine result : Machine)
    (success : allocateAt frame pointer size machine = .ok result) :
    machine.memory.Effect result.memory ∧ result.regs = machine.regs ∧
      result.bytecodeCounts = machine.bytecodeCounts ∧ result.steps = machine.steps := by
  unfold allocateAt at success
  cases found : machine.memory.cells[frame + pointer]? with
  | none => simp only [found] at success; cases success
  | some cell =>
    simp only [found] at success
    split at success
    · split at success
      · cases success
      · obtain ⟨memory, written, rest⟩ := (except_bind_ok _ _ _).mp success
        change Except.ok _ = Except.ok result at rest
        cases rest
        exact ⟨machine.memory.write_effect memory _ _ written, rfl, rfl, rfl⟩
    · change Except.ok machine = Except.ok result at success
      cases success
      exact ⟨Memory.Effect.refl _, rfl, rfl, rfl⟩

/-- Resolving and applying one hint preserves all execution records and prior constraints. -/
theorem applyHintAt_effect (frame : Nat) (hint : Hint) (machine result : Machine)
    (success : applyHintAt frame hint machine = .ok result) :
    machine.memory.Effect result.memory ∧ result.regs = machine.regs ∧
      result.bytecodeCounts = machine.bytecodeCounts ∧ result.steps = machine.steps := by
  obtain ⟨allocation, _, rest⟩ := (except_bind_ok _ _ _).mp success
  cases allocation with
  | none =>
    change Except.ok machine = Except.ok result at rest
    cases rest
    exact ⟨Memory.Effect.refl _, rfl, rfl, rfl⟩
  | some pair => exact allocateAt_effect frame pair.1 pair.2 machine result rest

/-- A finite hint schedule preserves all execution records and prior constraints. -/
theorem hintsForIn_effect (frame : Nat) (hints : List Hint) (machine result : Machine)
    (success : (forIn hints machine fun hint state => do
      pure (ForInStep.yield (← applyHintAt frame hint state))) = .ok result) :
    machine.memory.Effect result.memory ∧ result.regs = machine.regs ∧
      result.bytecodeCounts = machine.bytecodeCounts ∧ result.steps = machine.steps := by
  induction hints generalizing machine with
  | nil =>
    change Except.ok machine = Except.ok result at success
    cases success
    exact ⟨Memory.Effect.refl _, rfl, rfl, rfl⟩
  | cons hint hints ih =>
    simp only [List.forIn_cons, bind_assoc, pure_bind] at success
    obtain ⟨next, step, rest⟩ := (except_bind_ok (applyHintAt frame hint machine) _ _).mp success
    obtain ⟨first, regs, counts, steps⟩ := applyHintAt_effect frame hint machine next step
    obtain ⟨last, regs', counts', steps'⟩ := ih next rest
    exact ⟨first.trans last, regs'.trans regs, counts'.trans counts, steps'.trans steps⟩

/-- The compiled hint schedule strengthens memory assignments without changing the trace or registers. -/
theorem applyHints_effect (hints : List Hint) (machine result : Machine)
    (success : applyHints hints machine = .ok result) :
    machine.memory.Effect result.memory ∧ result.regs = machine.regs ∧
      result.bytecodeCounts = machine.bytecodeCounts ∧ result.steps = machine.steps := by
  unfold applyHints at success
  cases found : machine.memory.addresses.lookup machine.regs.fp with
  | none => simp only [found] at success; cases success
  | some frame =>
    simp only [found] at success
    simp only [bind_pure] at success
    exact hintsForIn_effect frame.val hints machine result success

end LeanVmSecurity.Prover
