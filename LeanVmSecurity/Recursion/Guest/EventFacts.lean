/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.ChannelFacts

/-! Chronological event recovery decomposes at exact replay positions without an assumed event layout. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Recovering concatenated pre-state sequences preserves event order and the first failure. -/
theorem eventList_append (memory : Memory) (metadata : Std.HashMap Nat (List Site))
    (codeLog : Nat) (before after : List (Regs K)) :
    eventList memory metadata codeLog (before ++ after) =
      (do let left ← eventList memory metadata codeLog before
          let right ← eventList memory metadata codeLog after
          pure (left ++ right)) := by
  induction before with
  | nil =>
      simp only [List.nil_append, eventList, bind, Except.bind]
      cases eventList memory metadata codeLog after <;> rfl
  | cons regs before ih =>
      simp only [List.cons_append, eventList]
      cases (addressTable codeLog)[addressKey regs.pc]? with
      | none => rfl
      | some pc =>
          dsimp only
          rw [ih]
          cases eventList memory metadata codeLog before <;>
            cases eventList memory metadata codeLog after <;>
            simp only [bind, Except.bind, pure, Except.pure, List.append_assoc]

/-- Successful recovery splits into the exact recovered prefix and suffix. -/
theorem eventList_split (memory : Memory) (metadata : Std.HashMap Nat (List Site))
    (codeLog : Nat) (before after : List (Regs K)) (events : List Event)
    (checked : eventList memory metadata codeLog (before ++ after) = .ok events) :
    ∃ left right, eventList memory metadata codeLog before = .ok left ∧
      eventList memory metadata codeLog after = .ok right ∧ events = left ++ right := by
  rw [eventList_append] at checked
  cases left : eventList memory metadata codeLog before with
  | error message => rw [left] at checked; cases checked
  | ok leftEvents =>
      rw [left] at checked
      cases right : eventList memory metadata codeLog after with
      | error message => rw [right] at checked; cases checked
      | ok rightEvents =>
          rw [right] at checked
          exact ⟨leftEvents, rightEvents, rfl, rfl, (Except.ok.inj checked).symm⟩

/-- Every indexed replay pre-state contributes its compiler events between the recovered prefix and suffix. -/
theorem eventList_at (memory : Memory) (metadata : Std.HashMap Nat (List Site)) (codeLog : Nat)
    (states : List (Regs K)) (events : List Event) (index : Nat) (bound : index < states.length)
    (pc : Fin (2 ^ codeLog)) (address : (addressTable codeLog)[addressKey states[index].pc]? = some pc)
    (checked : eventList memory metadata codeLog states = .ok events) :
    ∃ before after,
      eventList memory metadata codeLog (states.take index) = .ok before ∧
      eventList memory metadata codeLog (states.drop (index + 1)) = .ok after ∧
      events = before ++ instructionEvents memory metadata pc.val states[index].fp ++ after := by
  rw [← List.take_append_drop index states] at checked
  obtain ⟨before, rest, firstRecovered, suffix, same⟩ :=
    eventList_split memory metadata codeLog _ _ events checked
  rw [List.drop_eq_getElem_cons bound, eventList, address] at suffix
  cases tail : eventList memory metadata codeLog (states.drop (index + 1)) with
  | error message => rw [tail] at suffix; cases suffix
  | ok after =>
      rw [tail] at suffix
      have restEq := Except.ok.inj suffix
      exact ⟨before, after, firstRecovered, rfl, by rw [same, ← restEq, List.append_assoc]⟩

/-- Channel projection preserves chronological concatenation. -/
theorem channelEvents_append (name : String) (before after : List Event) :
    channelEvents name (before ++ after) = channelEvents name before ++ channelEvents name after := by
  exact List.filterMap_append

/-- A channel absent from each instruction of a pre-state prefix is absent from its recovered events. -/
theorem eventList_channel_empty (memory : Memory) (metadata : Std.HashMap Nat (List Site))
    (codeLog : Nat) (states : List (Regs K)) (events : List Event) (name : String)
    (absent : ∀ state ∈ states, ∀ pc : Fin (2 ^ codeLog),
      (addressTable codeLog)[addressKey state.pc]? = some pc →
      channelEvents name (instructionEvents memory metadata pc.val state.fp) = [])
    (checked : eventList memory metadata codeLog states = .ok events) :
    channelEvents name events = [] := by
  induction states generalizing events with
  | nil => cases checked; rfl
  | cons state states ih =>
      rw [eventList] at checked
      cases found : (addressTable codeLog)[addressKey state.pc]? with
      | none => rw [found] at checked; cases checked
      | some pc =>
          rw [found] at checked
          cases tail : eventList memory metadata codeLog states with
          | error message => rw [tail] at checked; cases checked
          | ok rest =>
              rw [tail] at checked
              have same := Except.ok.inj checked
              rw [← same, channelEvents_append, absent state (List.mem_cons_self ..) pc found]
              exact ih rest (fun item member => absent item (List.mem_cons_of_mem _ member)) tail

/-- Successful array-valued event recovery retains its exact chronological list. -/
theorem eventsAt_eventList (memory : Memory) (metadata : Std.HashMap Nat (List Site))
    (codeLog : Nat) (states : List (Regs K)) (events : Array Event)
    (checked : eventsAt memory metadata codeLog states = .ok events) :
    eventList memory metadata codeLog states = .ok events.toList := by
  unfold eventsAt at checked
  cases recovered : eventList memory metadata codeLog states with
  | error message => rw [recovered] at checked; cases checked
  | ok found =>
      rw [recovered] at checked
      have same : found.toArray = events := Except.ok.inj checked
      rw [← same, List.toList_toArray]

/-- The first occurrence of a channel is determined by its actual indexed replay pre-state. -/
theorem channels_at (memory : Memory) (metadata : Std.HashMap Nat (List Site)) (codeLog : Nat)
    (states : List (Regs K)) (events : Array Event) (name : String)
    (index : Nat) (bound : index < states.length) (pc : Fin (2 ^ codeLog))
    (address : (addressTable codeLog)[addressKey states[index].pc]? = some pc)
    (checked : eventsAt memory metadata codeLog states = .ok events)
    (absent : ∀ state ∈ states.take index, ∀ earlier : Fin (2 ^ codeLog),
      (addressTable codeLog)[addressKey state.pc]? = some earlier →
      channelEvents name (instructionEvents memory metadata earlier.val state.fp) = [])
    (first : Span) (rest : List Span)
    (current : channelEvents name (instructionEvents memory metadata pc.val states[index].fp) = first :: rest) :
    ∃ tail, ((channels events)[name]?).getD [] = first :: tail := by
  obtain ⟨before, after, firstRecovered, _, same⟩ := eventList_at memory metadata codeLog states
    events.toList index bound pc address (eventsAt_eventList memory metadata codeLog states events checked)
  have empty := eventList_channel_empty memory metadata codeLog (states.take index) before name absent firstRecovered
  refine ⟨rest ++ channelEvents name after, ?_⟩
  rw [channels_order, same, channelEvents_append, channelEvents_append, empty, current]
  rfl

end LeanVmSecurity.Recursion.GuestReader
