/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Signatures
public import Std.Data.HashMap.Lemmas

/-! Advice queues preserve the exact chronological order of each channel's executed destinations. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader

/-- Project precisely the executed destinations belonging to one advice channel. -/
def channelEvents (name : String) (events : List Event) : List Span :=
  events.filterMap fun event => if event.name = name then some event.destination else none

/-- Events from other channels cannot precede the first matching destination in its queue. -/
theorem channelEvents_first (name : String) (before after : List Event) (first : Span)
    (absent : ∀ event ∈ before, event.name ≠ name) :
    channelEvents name (before ++ ⟨name, first⟩ :: after) = first :: channelEvents name after := by
  have empty : channelEvents name before = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro event member
    simp only [absent event member, ↓reduceIte]
  simp only [channelEvents, List.filterMap_append, List.filterMap_cons, ↓reduceIte] at empty ⊢
  rw [empty]
  rfl

/-- The grouping accumulator stores each channel's chronological projection in reverse order. -/
private theorem channelFold (name : String) (events : List Event) (initial : Channels) :
    ((events.foldl (fun result event =>
      result.insert event.name (event.destination :: (result[event.name]?).getD [])) initial)[name]?).getD [] =
      (channelEvents name events).reverse ++ (initial[name]?).getD [] := by
  induction events generalizing initial with
  | nil => simp only [List.foldl_nil, channelEvents, List.filterMap_nil, List.reverse_nil, List.nil_append]
  | cons event events ih =>
      rw [List.foldl_cons, ih]
      by_cases same : event.name = name
      · simp only [channelEvents, List.filterMap_cons, same, ↓reduceIte, List.reverse_cons,
          Std.HashMap.getElem?_insert_self, Option.getD_some, List.append_assoc, List.singleton_append]
      · simp only [channelEvents, List.filterMap_cons, same, ↓reduceIte,
          Std.HashMap.getElem?_insert, show (event.name == name) = false from beq_eq_false_iff_ne.mpr same,
          Bool.false_eq_true, ↓reduceIte]

/-- Grouping and reversing events recovers each channel in exactly its execution order. -/
theorem channels_order (events : Array Event) (name : String) :
    ((channels events)[name]?).getD [] = channelEvents name events.toList := by
  unfold channels
  rw [Std.HashMap.getElem?_map]
  have reversed := channelFold name events.toList ({} : Channels)
  rw [Array.foldl_toList] at reversed
  simp only [Std.HashMap.getElem?_empty, Option.getD_none, List.append_nil] at reversed
  cases found : (events.foldl (fun result event =>
      result.insert event.name (event.destination :: (result[event.name]?).getD [])) ({} : Channels))[name]? with
  | none =>
      rw [found] at reversed
      simp only [Option.getD_none] at reversed
      have empty := congrArg List.reverse reversed
      simpa only [List.reverse_nil, List.reverse_reverse, Option.map_none, Option.getD_none] using empty
  | some values =>
      rw [found] at reversed
      simp only [Option.getD_some] at reversed
      simp only [Option.map_some, Option.getD_some, reversed, List.reverse_reverse]

/-- Popping a nonempty queue returns its exact first destination and advances only that channel. -/
theorem popSpan_of_queue (state : Channels) (name : String) (first : Span) (rest : List Span)
    (queue : (state[name]?).getD [] = first :: rest) :
    popSpan name state = .ok (first, state.insert name rest) := by
  simp only [popSpan, get, getThe,
    MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set, queue, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]

/-- The first matching executed event is the first destination returned by its advice channel. -/
theorem popSpan_of_events (events : Array Event) (name : String) (first : Span) (rest : List Span)
    (occurrences : channelEvents name events.toList = first :: rest) :
    popSpan name (channels events) = .ok (first, (channels events).insert name rest) :=
  popSpan_of_queue _ name first rest ((channels_order events name).trans occurrences)

/-- A chronological destination of the requested width passes the region guard unchanged. -/
theorem popRegion_of_queue (state : Channels) (name : String) (first : Span) (rest : List Span)
    (width : Nat) (queue : (state[name]?).getD [] = first :: rest) (size : first.size = width) :
    popRegion name width state = .ok (first, state.insert name rest) := by
  have firstRead := popSpan_of_queue state name first rest queue
  simp [popRegion, bind, StateT.bind, firstRead, size, pure, StateT.pure, Except.bind, Except.pure]

/-- Reading the first chronological destination consumes exactly its cells and advances its queue. -/
theorem pop_of_queue (state : Channels) (name : String) (first : Span) (rest : List Span)
    (width : Nat) (cells : Array LeanVmSecurity.Field.E)
    (queue : (state[name]?).getD [] = first :: rest) (size : first.size = width)
    (accessed : first.cells 0 width = .ok cells) :
    pop name width state = .ok (cells, state.insert name rest) := by
  have region := popRegion_of_queue state name first rest width queue size
  simp only [pop, bind, StateT.bind, region, accessed, StateT.lift, pure, Except.bind, Except.pure, liftM, monadLift, MonadLift.monadLift]

/-- A matching executed destination supplies the exact successful advice read used by decoding. -/
theorem pop_of_events (events : Array Event) (name : String) (first : Span) (rest : List Span)
    (width : Nat) (cells : Array LeanVmSecurity.Field.E)
    (occurrences : channelEvents name events.toList = first :: rest) (size : first.size = width)
    (accessed : first.cells 0 width = .ok cells) :
    pop name width (channels events) = .ok (cells, (channels events).insert name rest) :=
  pop_of_queue _ name first rest width cells ((channels_order events name).trans occurrences) size accessed

/-- An executed first occurrence supplies the reader even when other channels precede it in replay. -/
theorem pop_of_first_event (events : Array Event) (name : String) (before after : List Event)
    (first : Span) (width : Nat) (cells : Array LeanVmSecurity.Field.E)
    (execution : events.toList = before ++ ⟨name, first⟩ :: after)
    (absent : ∀ event ∈ before, event.name ≠ name) (size : first.size = width)
    (accessed : first.cells 0 width = .ok cells) :
    pop name width (channels events) =
      .ok (cells, (channels events).insert name (channelEvents name after)) := by
  apply pop_of_events events name first (channelEvents name after) width cells
  · rw [execution]
    exact channelEvents_first name before after first absent
  · exact size
  · exact accessed

/-- A successful advice read changes only its own channel queue. -/
theorem pop_preserves_other (name other : String) (width : Nat) (before after : Channels)
    (cells : Array LeanVmSecurity.Field.E) (different : name ≠ other)
    (checked : pop name width before = .ok (cells, after)) : after[other]? = before[other]? := by
  cases queue : (before[name]?).getD [] with
  | nil =>
      simp only [pop, popRegion, popSpan, get, getThe, MonadStateOf.get, StateT.get,
        bind, StateT.bind, Except.bind, pure, Except.pure, queue] at checked
      cases checked
  | cons first rest =>
      have firstRead := popSpan_of_queue before name first rest queue
      by_cases size : first.size = width
      · have region := popRegion_of_queue before name first rest width queue size
        simp only [pop, bind, StateT.bind, region, liftM, monadLift, MonadLift.monadLift,
          StateT.lift, Except.bind, pure, Except.pure] at checked
        cases accessed : first.cells 0 width with
        | error message => rw [accessed] at checked; cases checked
        | ok values =>
            rw [accessed] at checked
            have same := congrArg Prod.snd (Except.ok.inj checked)
            change before.insert name rest = after at same
            rw [← same, Std.HashMap.getElem?_insert,
              show (name == other) = false from beq_eq_false_iff_ne.mpr different]
            rfl
      · simp only [pop, popRegion, bind, StateT.bind, firstRead, Except.bind,
          show (first.size == width) = false from beq_eq_false_iff_ne.mpr size,
          Bool.false_eq_true, ↓reduceIte] at checked
        cases checked

end LeanVmSecurity.Recursion.GuestReader
