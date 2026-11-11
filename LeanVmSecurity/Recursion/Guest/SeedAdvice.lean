/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.MetaAdvice

/-! The unavoidable pinned prefix supplies the exact seed advice consumed by the reader. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option smartUnfolding false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.SeedAdvice
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation LeanVmSecurity.Recursion.Translation.Dsl

/-- Every position through the metadata block is reached with its exact PC and frame one. -/
theorem prefix_at (input : PublicInput) (trace : Trace Pinned.program)
    (valid : ValidExecution Pinned.program input trace) (index : Nat) (bound : index ≤ 16588) :
    run Pinned.program trace.image index Regs.initial = some ⟨gpow index, 1⟩ := by
  by_cases early : index ≤ 16555
  · exact MetaAdvice.initializer_at input trace valid index early
  obtain ⟨remaining, _, reached, continuation⟩ := MetaPrefix.main_reached input trace valid
  let count := index - 16555
  have countBound : count ≤ 33 := by dsimp [count]; omega
  have length : (MetaPrefix.code.take count).length = count := by
    rw [List.length_take, MetaPrefix.code_length, Nat.min_eq_left countBound]
  have fetched : ∀ i instruction, (MetaPrefix.code.take count)[i]? = some instruction →
      Pinned.program.fetch (gpow (16555 + i)) = some instruction ∧ instruction.opcode ≠ .jump := by
    intro i instruction found
    have inside : i < count := by
      have less := (List.getElem?_eq_some_iff.mp found).1
      rwa [length] at less
    rw [List.getElem?_take_of_lt inside] at found
    exact MetaPrefix.code_fetched i instruction found
  obtain ⟨_, _, prefixRun, _⟩ := linearPrefix_split Pinned.program trace.image
    (MetaPrefix.code.take count) 16555 remaining 1
    (by rw [length]; change 16555 + count < 2 ^ 19 - 1; omega) fetched continuation
  rw [length] at prefixRun
  have indexEq : index = 16555 + count := by dsimp [count]; omega
  rw [indexEq, run_add, reached]
  simp only [Bind.bind, Option.bind_some]
  exact prefixRun

/-- Every valid run reaches the seed instruction strictly before termination. -/
theorem seed_before_end (input : PublicInput) (trace : Trace Pinned.program)
    (valid : ValidExecution Pinned.program input trace) : 16588 < trace.steps := by
  obtain ⟨remaining, steps, _, continuation⟩ := MetaPrefix.main_reached input trace valid
  obtain ⟨rest, width, _, finish⟩ := linearPrefix_split Pinned.program trace.image
    MetaPrefix.code 16555 remaining 1 (by rw [MetaPrefix.code_length]; decide)
    MetaPrefix.code_fetched continuation
  rw [MetaPrefix.code_length] at width finish
  have positive : 0 < rest := by
    by_contra nonpositive
    have zero : rest = 0 := by omega
    rw [zero] at finish
    exact beforeSentinel Pinned.program 16588 1 (by decide) (Option.some.inj finish)
  omega

/-- Replay retains each pre-state through the seed site at its actual list index. -/
private theorem replay_prefix_at (input : PublicInput) (trace : Trace Pinned.program)
    (valid : ValidExecution Pinned.program input trace) (fuel : Nat) (states : List (Regs K))
    (replayed : replay Pinned.program trace.image fuel Regs.initial = .ok states)
    (index : Nat) (inside : index < states.length) (bound : index ≤ 16588) :
    states[index] = ⟨gpow index, 1⟩ := by
  have small : trace.κ < 64 := lt_of_le_of_lt valid.1.2.1 (by decide)
  exact Option.some.inj ((replay_chronology small Pinned.program trace.image fuel Regs.initial
    states replayed index inside).symm.trans (prefix_at input trace valid index bound))

/-- Actual event recovery places the exact two-cell seed span first in the seed channel. -/
theorem seed_queue (input : PublicInput) (trace : Trace Pinned.program)
    (valid : ValidExecution Pinned.program input trace) (fuel : Nat) (states : List (Regs K))
    (replayed : replay Pinned.program trace.image fuel Regs.initial = .ok states)
    (width : states.length = trace.steps) (recovered : Array Event)
    (eventsChecked : eventsAt (Memory.mk (imageBytes trace.image) trace.κ) sites
      Pinned.program.logSize states = .ok recovered) :
    ∃ tail, ((channels recovered)["fs_seed"]?).getD [] =
      (siteEvent (Memory.mk (imageBytes trace.image) trace.κ) 1 ⟨"fs_seed", false, 43, 0, 2⟩).destination :: tail := by
  have inside : 16588 < states.length := width.symm ▸ seed_before_end input trace valid
  have current := replay_prefix_at input trace valid fuel states replayed 16588 inside (by omega)
  have small : Pinned.program.logSize < 64 := by decide
  let pc : Fin (2 ^ Pinned.program.logSize) := ⟨16588, by decide⟩
  have address : (addressTable Pinned.program.logSize)[addressKey states[16588].pc]? = some pc := by
    rw [current]
    exact addressTable_gpow small pc
  apply channels_at _ sites Pinned.program.logSize states recovered "fs_seed" 16588 inside pc address eventsChecked
    ?_ _ [] ?_
  · intro state member earlier found
    obtain ⟨i, bound, same⟩ := List.mem_iff_getElem.mp member
    have first : i < 16588 := lt_of_lt_of_le bound (List.length_take_le ..)
    have stateBound : i < states.length := by
      rw [List.length_take] at bound
      exact lt_of_lt_of_le bound (Nat.min_le_right _ _)
    have stateEq : state = ⟨gpow i, 1⟩ := by
      rw [List.getElem_take] at same
      exact same.symm.trans (replay_prefix_at input trace valid fuel states replayed i stateBound (by omega))
    have earlierEq : earlier.val = i := by
      rw [stateEq] at found
      have indexed := addressTable_gpow small (⟨i, by change i < 2 ^ 19; omega⟩ : Fin (2 ^ Pinned.program.logSize))
      exact (congrArg Fin.val (Option.some.inj (found.symm.trans indexed)))
    rw [instructionEvents_seed, earlierEq, ite_eq_right (by omega)]
  · rw [current, instructionEvents_seed]
    simp only [pc, ↓reduceIte]

/-- Valid execution memory contains both seed destinations in the fixed main frame. -/
theorem seed_cells (input : PublicInput) (trace : Trace Pinned.program)
    (valid : ValidExecution Pinned.program input trace) :
    ∃ seed, (siteEvent (Memory.mk (imageBytes trace.image) trace.κ) 1
      ⟨"fs_seed", false, 43, 0, 2⟩).destination.cells 0 2 = .ok seed ∧
      seed.size = 2 ∧ ∀ i : Fin 2,
        trace.image.read (gpow (43 + i.val)) = some seed[i.val]! := by
  have small : trace.κ < 64 := lt_of_le_of_lt valid.1.2.1 (by decide)
  have capacity : 65536 ≤ 2 ^ trace.κ :=
    Nat.pow_le_pow_right (n := 2) (by decide) valid.1.1
  let values (i : Fin 2) := trace.image ⟨43 + i.val, by have := i.isLt; omega⟩
  refine ⟨Array.ofFn values, ?_, Array.size_ofFn .., ?_⟩
  · apply MetaAdvice.cells_ofFn
    intro i
    simp only [Nat.zero_add]
    apply siteEvent_stack_cell trace.image small 1 _ rfl i.val i.isLt
    simpa only [one_mul, Nat.add_zero] using
      MemImage.read_gpow small trace.image ⟨43 + i.val, by have := i.isLt; omega⟩
  · intro i
    rw [getElem!_pos (Array.ofFn values) i.val (by simpa only [Array.size_ofFn] using i.isLt),
      Array.getElem_ofFn]
    exact
      MemImage.read_gpow small trace.image ⟨43 + i.val, by have := i.isLt; omega⟩

/-- The actual seed advice read succeeds at the head of the recovered seed channel. -/
theorem seed_pop_of_replay (input : PublicInput) (trace : Trace Pinned.program)
    (valid : ValidExecution Pinned.program input trace) (fuel : Nat) (states : List (Regs K))
    (replayed : replay Pinned.program trace.image fuel Regs.initial = .ok states)
    (width : states.length = trace.steps) (recovered : Array Event)
    (eventsChecked : eventsAt (Memory.mk (imageBytes trace.image) trace.κ) sites
      Pinned.program.logSize states = .ok recovered) :
    ∃ (seed : Array E) (after : Channels),
      pop "fs_seed" 2 (channels recovered) = .ok (seed, after) ∧
      seed.size = 2 ∧ ∀ i : Fin 2,
        trace.image.read (gpow (43 + i.val)) = some seed[i.val]! := by
  obtain ⟨tail, queue⟩ := seed_queue input trace valid fuel states replayed width recovered eventsChecked
  obtain ⟨seed, cells, size, reads⟩ := seed_cells input trace valid
  exact ⟨seed, (channels recovered).insert "fs_seed" tail,
    pop_of_queue _ _ _ _ _ _ queue rfl cells, size, reads⟩

/-- Valid pinned execution supplies both initial advice reads, exact seed cells and all metadata bounds. -/
theorem seed_meta_of_valid (input : PublicInput) (trace : Trace Pinned.program)
    (valid : ValidExecution Pinned.program input trace) (fuel : Nat) (enough : trace.steps ≤ fuel) :
    ∃ (recovered : Array Event) (seed : Array E) (afterSeed : Channels)
        (counts : Fin 8 → Nat) (afterMeta : Channels),
      events Pinned.program trace.κ fuel input (imageBytes trace.image) =
        .ok (Memory.mk (imageBytes trace.image) trace.κ, recovered) ∧
      pop "fs_seed" 2 (channels recovered) = .ok (seed, afterSeed) ∧
      seed.size = 2 ∧
      (∀ i : Fin 2, trace.image.read (gpow (43 + i.val)) = some seed[i.val]!) ∧
      pop "meta" 8 afterSeed = .ok (Array.ofFn (fun i => ofK (gpow (counts i))), afterMeta) ∧
      (∀ i, counts i < MetaPrefix.countBound i ∧
        (Memory.mk (imageBytes trace.image) trace.κ).count (ofK (gpow (counts i)))
          (MetaPrefix.countBound i) = .ok (counts i)) ∧
      counts 0 + counts 1 + counts 3 + counts 4 < 65536 := by
  obtain ⟨states, replayed, width⟩ := replay_of_valid Pinned.program input trace valid fuel enough
  obtain ⟨recovered, eventsChecked⟩ := eventsAt_of_replay Pinned.program trace.image fuel Regs.initial states replayed
    (Memory.mk (imageBytes trace.image) trace.κ) sites
  obtain ⟨seed, afterSeed, seedRead, size, reads⟩ :=
    seed_pop_of_replay input trace valid fuel states replayed width recovered eventsChecked
  obtain ⟨counts, afterMeta, metaRead, bounded, total⟩ :=
    MetaAdvice.meta_pop_after_seed input trace valid fuel states replayed width recovered eventsChecked
      seed afterSeed seedRead
  refine ⟨recovered, seed, afterSeed, counts, afterMeta, ?_, seedRead, size, reads,
    metaRead, bounded, total⟩
  obtain ⟨first, second⟩ := memory_public_cells Pinned.program input trace valid
  simp only [events, imageBytes_size, first, second, beq_self_eq_true, Bool.and_self,
    ↓reduceIte, memory_image_imageBytes, replayed, eventsChecked, Bind.bind, Except.bind,
    pure, Except.pure, Except.mapError]

end LeanVmSecurity.Recursion.GuestReader.SeedAdvice
