/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.MetaPrefix
public import LeanVmSecurity.Recursion.Guest.ReplayMemory
public import LeanVmSecurity.Recursion.Guest.SiteFacts

/-! The pinned execution supplies the actual meta advice consumed by the reader. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.MetaAdvice
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation LeanVmSecurity.Recursion.Translation.Dsl

/-- Pointwise successful span reads materialize exactly the corresponding finite array. -/
private theorem cells_ofFn (span : Span) (start count : Nat) (values : Fin count → E)
    (accessed : ∀ i, span.cell (start + i.val) = .ok (values i)) :
    span.cells start count = .ok (Array.ofFn values) := by
  have range : Array.range count = (Array.ofFn (fun i : Fin count => i)).map Fin.val := by
    ext i bound <;> simp
  unfold Span.cells
  rw [range, Array.mapM_map]
  change (Array.ofFn (fun i : Fin count => i)).mapM (fun i => span.cell (start + i.val)) = _
  have reads : (fun i : Fin count => span.cell (start + i.val)) = (fun i => Except.ok (values i)) :=
    funext accessed
  rw [reads]
  calc
    _ = Except.ok ((Array.ofFn (fun i : Fin count => i)).map values) := by
      simpa only [pure, Except.pure] using
        (Array.mapM_pure (m := Except String) (xs := Array.ofFn (fun i : Fin count => i)) (f := values))
    _ = _ := by congr 1; ext i bound <;> simp

/-- Every initializer position has its exact chronological PC and unchanged frame one. -/
theorem initializer_at (input : PublicInput) (trace : Trace Pinned.program)
    (valid : ValidExecution Pinned.program input trace) (index : Nat) (bound : index ≤ 16555) :
    run Pinned.program trace.image index Regs.initial = some ⟨gpow index, 1⟩ := by
  have length : (MetaPrefix.initializer.take index).length = index := by
    simp only [List.length_take, MetaPrefix.initializer_length, Nat.min_eq_left bound]
  have fetched : ∀ i instruction, (MetaPrefix.initializer.take index)[i]? = some instruction →
      Pinned.program.fetch (gpow (0 + i)) = some instruction ∧ instruction.opcode ≠ .jump := by
    intro i instruction found
    have inside : i < index := by
      have less := (List.getElem?_eq_some_iff.mp found).1
      rwa [length] at less
    rw [List.getElem?_take_of_lt inside] at found
    simpa only [Nat.zero_add] using MetaPrefix.initializer_fetched i instruction found
  obtain ⟨remaining, _, reached, _⟩ := linearPrefix_split Pinned.program trace.image
    (MetaPrefix.initializer.take index) 0 trace.steps 1
    (by rw [length]; change 0 + index < 2 ^ 19 - 1; omega) fetched valid.2
  simpa only [length, Nat.zero_add, Regs.initial, gpow, pow_zero] using reached

/-- The meta instruction occurs strictly before termination in every valid pinned execution. -/
theorem meta_before_end (input : PublicInput) (trace : Trace Pinned.program)
    (valid : ValidExecution Pinned.program input trace) : 16555 < trace.steps := by
  obtain ⟨remaining, width, _, continuation⟩ := MetaPrefix.main_reached input trace valid
  have notFinal := beforeSentinel Pinned.program 16555 1 (by decide)
  have positive : 0 < remaining := by
    by_contra nonpositive
    have zero : remaining = 0 := by omega
    rw [zero] at continuation
    exact notFinal (Option.some.inj continuation)
  omega

/-- The replay preserves each initializer pre-state at the identical list index. -/
private theorem replay_initializer_at (input : PublicInput) (trace : Trace Pinned.program)
    (valid : ValidExecution Pinned.program input trace) (fuel : Nat) (states : List (Regs K))
    (replayed : replay Pinned.program trace.image fuel Regs.initial = .ok states)
    (index : Nat) (inside : index < states.length) (bound : index ≤ 16555) :
    states[index] = ⟨gpow index, 1⟩ := by
  have small : trace.κ < 64 := lt_of_le_of_lt valid.1.2.1 (by decide)
  exact Option.some.inj ((replay_chronology small Pinned.program trace.image fuel Regs.initial
    states replayed index inside).symm.trans (initializer_at input trace valid index bound))

/-- Actual event recovery places the exact eight-cell main span first in the meta channel. -/
theorem meta_queue (input : PublicInput) (trace : Trace Pinned.program)
    (valid : ValidExecution Pinned.program input trace) (fuel : Nat) (states : List (Regs K))
    (replayed : replay Pinned.program trace.image fuel Regs.initial = .ok states)
    (width : states.length = trace.steps) (recovered : Array Event)
    (eventsChecked : eventsAt (Memory.mk (imageBytes trace.image) trace.κ) sites
      Pinned.program.logSize states = .ok recovered) :
    ∃ tail, ((channels recovered)["meta"]?).getD [] =
      (siteEvent (Memory.mk (imageBytes trace.image) trace.κ) 1 ⟨"meta", false, 2, 0, 8⟩).destination :: tail := by
  have inside : 16555 < states.length := width.symm ▸ meta_before_end input trace valid
  have current := replay_initializer_at input trace valid fuel states replayed 16555 inside (by omega)
  have small : Pinned.program.logSize < 64 := by decide
  let pc : Fin (2 ^ Pinned.program.logSize) := ⟨16555, by decide⟩
  have address : (addressTable Pinned.program.logSize)[addressKey states[16555].pc]? = some pc := by
    rw [current]
    exact addressTable_gpow small pc
  apply channels_at _ sites Pinned.program.logSize states recovered "meta" 16555 inside pc address eventsChecked
    ?_ _ [] ?_
  · intro state member earlier found
    obtain ⟨i, bound, same⟩ := List.mem_iff_getElem.mp member
    have first : i < 16555 := lt_of_lt_of_le bound (List.length_take_le ..)
    have stateBound : i < states.length := by
      rw [List.length_take] at bound
      exact lt_of_lt_of_le bound (Nat.min_le_right _ _)
    have stateEq : state = ⟨gpow i, 1⟩ := by
      rw [List.getElem_take] at same
      exact same.symm.trans (replay_initializer_at input trace valid fuel states replayed i stateBound (by omega))
    have earlierEq : earlier.val = i := by
      rw [stateEq] at found
      have indexed := addressTable_gpow small (⟨i, by change i < 2 ^ 19; omega⟩ : Fin (2 ^ Pinned.program.logSize))
      exact (congrArg Fin.val (Option.some.inj (found.symm.trans indexed)))
    rw [instructionEvents_meta, earlierEq, ite_eq_right (by omega)]
  · rw [current, instructionEvents_meta]
    rfl

/-- Successful replay supplies the actual eight meta cells, their count guards and their combined bound. -/
theorem meta_pop_of_replay (input : PublicInput) (trace : Trace Pinned.program)
    (valid : ValidExecution Pinned.program input trace) (fuel : Nat) (states : List (Regs K))
    (replayed : replay Pinned.program trace.image fuel Regs.initial = .ok states)
    (width : states.length = trace.steps) (recovered : Array Event)
    (eventsChecked : eventsAt (Memory.mk (imageBytes trace.image) trace.κ) sites
      Pinned.program.logSize states = .ok recovered)
    (state : Channels) (sameQueue : state["meta"]? = (channels recovered)["meta"]?) :
    ∃ (counts : Fin 8 → Nat) (after : Channels),
      pop "meta" 8 state = .ok (Array.ofFn (fun i => ofK (gpow (counts i))), after) ∧
      (∀ i, counts i < MetaPrefix.countBound i ∧
        (Memory.mk (imageBytes trace.image) trace.κ).count (ofK (gpow (counts i)))
          (MetaPrefix.countBound i) = .ok (counts i)) ∧
      counts 0 + counts 1 + counts 3 + counts 4 < 65536 := by
  classical
  let counts (i : Fin 8) := Classical.choose (MetaPrefix.counts_of_valid input trace valid i)
  have bounded (i : Fin 8) : counts i < MetaPrefix.countBound i :=
    (Classical.choose_spec (MetaPrefix.counts_of_valid input trace valid i)).1
  have reads (i : Fin 8) : trace.image.read (gpow (2 + i.val)) = some (ofK (gpow (counts i))) :=
    (Classical.choose_spec (MetaPrefix.counts_of_valid input trace valid i)).2
  let memory := Memory.mk (imageBytes trace.image) trace.κ
  let span := (siteEvent memory 1 ⟨"meta", false, 2, 0, 8⟩).destination
  have small : trace.κ < 64 := lt_of_le_of_lt valid.1.2.1 (by decide)
  have cells : span.cells 0 8 = .ok (Array.ofFn (fun i => ofK (gpow (counts i)))) := by
    apply cells_ofFn
    intro i
    have cell := memory_cellAt_of_read trace.image small 1 (2 + i.val) _
      (by simpa only [one_mul] using reads i)
    simpa only [span, siteEvent, Span.cell, Nat.zero_add, Nat.add_zero, i.isLt,
      ↓reduceIte, Bool.false_eq_true, memory] using cell
  obtain ⟨tail, queue⟩ := meta_queue input trace valid fuel states replayed width recovered eventsChecked
  have stateQueue : (state["meta"]?).getD [] = span :: tail := by rw [sameQueue]; exact queue
  refine ⟨counts, state.insert "meta" tail,
    pop_of_queue _ "meta" span tail 8 _ stateQueue rfl cells, ?_, ?_⟩
  · intro i
    have capacity : (2 : Nat) ^ minLogMem ≤ 2 ^ trace.κ := Nat.pow_le_pow_right (by decide) valid.1.1
    have upper : MetaPrefix.countBound i ≤ 65536 := by fin_cases i <;> decide
    have countBound : counts i < 2 ^ trace.κ := by
      change 65536 ≤ 2 ^ trace.κ at capacity
      exact lt_of_lt_of_le (bounded i) (le_trans upper capacity)
    refine ⟨bounded i, ?_⟩
    rw [Memory.count, Memory.log_of_power memory small ⟨counts i, countBound⟩]
    simp only [bounded i, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
  · exact MetaPrefix.total_of_valid input trace valid (counts 0) (counts 1) (counts 3) (counts 4)
      (reads 0) (reads 1) (reads 3) (reads 4) (bounded 0) (bounded 1) (bounded 3) (bounded 4)

/-- The preceding seed read preserves the actual meta advice and every count guard. -/
theorem meta_pop_after_seed (input : PublicInput) (trace : Trace Pinned.program)
    (valid : ValidExecution Pinned.program input trace) (fuel : Nat) (states : List (Regs K))
    (replayed : replay Pinned.program trace.image fuel Regs.initial = .ok states)
    (width : states.length = trace.steps) (recovered : Array Event)
    (eventsChecked : eventsAt (Memory.mk (imageBytes trace.image) trace.κ) sites
      Pinned.program.logSize states = .ok recovered)
    (seed : Array E) (afterSeed : Channels)
    (seedRead : pop "fs_seed" 2 (channels recovered) = .ok (seed, afterSeed)) :
    ∃ (counts : Fin 8 → Nat) (after : Channels),
      pop "meta" 8 afterSeed = .ok (Array.ofFn (fun i => ofK (gpow (counts i))), after) ∧
      (∀ i, counts i < MetaPrefix.countBound i ∧
        (Memory.mk (imageBytes trace.image) trace.κ).count (ofK (gpow (counts i)))
          (MetaPrefix.countBound i) = .ok (counts i)) ∧
      counts 0 + counts 1 + counts 3 + counts 4 < 65536 :=
  meta_pop_of_replay input trace valid fuel states replayed width recovered eventsChecked afterSeed
    (pop_preserves_other "fs_seed" "meta" 2 (channels recovered) afterSeed seed (by decide) seedRead)

/-- Every valid execution with sufficient replay fuel passes the real meta pop and all its count guards. -/
theorem meta_pop_of_valid (input : PublicInput) (trace : Trace Pinned.program)
    (valid : ValidExecution Pinned.program input trace) (fuel : Nat) (enough : trace.steps ≤ fuel) :
    ∃ (recovered : Array Event) (counts : Fin 8 → Nat) (after : Channels),
      events Pinned.program trace.κ fuel input (imageBytes trace.image) =
        .ok (Memory.mk (imageBytes trace.image) trace.κ, recovered) ∧
      pop "meta" 8 (channels recovered) = .ok (Array.ofFn (fun i => ofK (gpow (counts i))), after) ∧
      (∀ i, counts i < MetaPrefix.countBound i ∧
        (Memory.mk (imageBytes trace.image) trace.κ).count (ofK (gpow (counts i)))
          (MetaPrefix.countBound i) = .ok (counts i)) ∧
      counts 0 + counts 1 + counts 3 + counts 4 < 65536 := by
  obtain ⟨states, replayed, width⟩ := replay_of_valid Pinned.program input trace valid fuel enough
  obtain ⟨recovered, eventsChecked⟩ := eventsAt_of_replay Pinned.program trace.image fuel Regs.initial states replayed
    (Memory.mk (imageBytes trace.image) trace.κ) sites
  obtain ⟨counts, after, popped, bounded, total⟩ :=
    meta_pop_of_replay input trace valid fuel states replayed width recovered eventsChecked (channels recovered) rfl
  refine ⟨recovered, counts, after, ?_, popped, bounded, total⟩
  obtain ⟨first, second⟩ := memory_public_cells Pinned.program input trace valid
  simp only [events, imageBytes_size, first, second, beq_self_eq_true, Bool.and_self,
    ↓reduceIte, memory_image_imageBytes, replayed, eventsChecked, Bind.bind, Except.bind, pure, Except.pure, Except.mapError]

end LeanVmSecurity.Recursion.GuestReader.MetaAdvice
