/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.NativeRouteRefinement
public import LeanVmSecurity.Prover.Fast.NativeRecordRefinement
public import LeanVmSecurity.Prover.Fast.NativeBytesRefinement

/-! Pure transition model for the direct builder's counted, placed and emitted buffers. -/

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048

@[expose] public section
namespace LeanVmSecurity.Prover.Fast.Native

attribute [local irreducible] middleState writeColumn
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol LeanVmSecurity.Instance BF64

/-- Pure successful list loops have exactly their ordered fold result. -/
theorem forIn_transition {α β : Type} (items : List α) (action : α → β → Except Error (ForInStep β))
    (transition : β → α → β) (agree : ∀ item state, action item state = .ok (.yield (transition state item)))
    (initial : β) : forIn items initial action = .ok (items.foldl transition initial) := by
  induction items generalizing initial with
  | nil => rfl
  | cons item items ih =>
    rw [List.forIn_cons, agree]
    exact ih _

/-- Builder preparation retains packed bytes, the running word offset and semantic-column routes. -/
abbrev Prepared := Bytes × Nat × Array (Array USize)

/-- One Keccak slot installs its route and fills only its required nonzero middle-state padding. -/
def prepareSlot (layout : Layout) (counts : Array Nat) (offset : Nat)
    (state : Bytes × Array (Array USize)) (slot : Nat) : Bytes × Array (Array USize) :=
  let height := 2 ^ layout.height 5
  let routes := writeRoute state.2 ⟨5, slotColumn slot, (8 * (offset + slot * height)).toUSize⟩
  let bytes := if 25 ≤ slot ∧ slot < 50 then
      writeColumn state.1 (offset + slot * height + counts[5]!) (height - counts[5]!)
        (fun _ => ⟨(middleState (Array.replicate 25 0))[slot - 25]!⟩)
    else state.1
  (bytes, routes)

/-- One physical piece's preparation as an explicit pure state transition. -/
def preparePiece (prog : Program) (machine : Machine n) (layout : Layout) (counts : Array Nat)
    (state : Prepared) (piece : Piece) : Prepared :=
  let bytes := state.1
  let offset := state.2.1
  let routes := state.2.2
  let length := 2 ^ piece.height prog layout
  match piece with
  | .column table column =>
    (bytes, offset + length,
      writeRoute routes ⟨table.val, if table.val = 5 then column.val + 14 else column.val, (8 * offset).toUSize⟩)
  | .memory limb =>
    (writeColumn bytes offset n (fun i => if hi : i < n then
        if machine.memory.initialized[i]! = 0 then ⟨0⟩
        else Packed.read machine.memory.values ⟨3 * i + limb.val, by omega⟩ else ⟨0⟩),
      offset + length, routes)
  | .memoryFinalize =>
    (writeColumn bytes offset n (fun i => machine.book.power machine.memory.counts[i]!), offset + length, routes)
  | .bytecodeFinalize =>
    (writeColumn bytes offset length (fun i => machine.book.power (machine.bytecodeCounts[i]?.getD 0)),
      offset + length, routes)
  | .keccak =>
    let filled := (List.range 64).foldl (prepareSlot layout counts offset) (bytes, routes)
    (filled.1, offset + length, filled.2)

/-- The native packed-slot loop, with its original exception-monad control structure. -/
def prepareSlotsAction (layout : Layout) (counts : Array Nat) (offset : Nat)
    (state : Bytes × Array (Array USize)) : Except Error (Bytes × Array (Array USize)) := do
  let mut bytes := state.1
  let mut routes := state.2
  let executed := counts[5]!
  let height := 2 ^ layout.height 5
  let middle := middleState (Array.replicate 25 0)
  for slot in [0:64] do
    let c := if slot < 50 then slot + 40 else slot - 50
    routes := routes.modify 5 (fun cols => cols.set! c (8 * (offset + slot * height)).toUSize)
    if 25 ≤ slot ∧ slot < 50 then
      bytes := writeColumn bytes (offset + slot * height + executed) (height - executed)
        fun _ => ⟨middle[slot - 25]!⟩
  return (bytes, routes)

/-- The packed-slot exception loop has exactly its pure transition result. -/
theorem prepareSlotsAction_eq (layout : Layout) (counts : Array Nat) (offset : Nat)
    (state : Bytes × Array (Array USize)) :
    prepareSlotsAction layout counts offset state =
      .ok ((List.range 64).foldl (prepareSlot layout counts offset) state) := by
  simp only [prepareSlotsAction, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Nat.sub_zero, Nat.div_one, ← List.range_eq_range']
  have agree := fun (slot : Nat) (state : Bytes × Array (Array USize)) =>
    (show (if 25 ≤ slot ∧ slot < 50 then
      (pure (ForInStep.yield
        (writeColumn state.1 (offset + slot * 2 ^ layout.height 5 + counts[5]!)
          (2 ^ layout.height 5 - counts[5]!)
          (fun _ => ⟨(middleState (Array.replicate 25 0))[slot - 25]!⟩),
          state.2.modify 5 (fun cols => cols.set! (if slot < 50 then slot + 40 else slot - 50)
            (8 * (offset + slot * 2 ^ layout.height 5)).toUSize))) : Except Error _)
      else pure (ForInStep.yield (state.1,
        state.2.modify 5 (fun cols => cols.set! (if slot < 50 then slot + 40 else slot - 50)
          (8 * (offset + slot * 2 ^ layout.height 5)).toUSize)))) =
        .ok (.yield (prepareSlot layout counts offset state slot)) from by
      unfold prepareSlot writeRoute slotColumn
      split <;> rfl)
  rw [forIn_transition (List.range 64) _ (prepareSlot layout counts offset) agree state]
  exact congrArg (Except.ok (ε := Error)) (Prod.eta _)

/-- One physical piece's exception-monad action, preserving the native loop's state ordering. -/
def prepareAction (prog : Program) (machine : Machine n) (layout : Layout) (counts : Array Nat)
    (piece : Piece) (state : Prepared) : Except Error (ForInStep Prepared) := do
  let mut bytes := state.1
  let offset := state.2.1
  let mut routes := state.2.2
  let length := 2 ^ piece.height prog layout
  match piece with
  | .column table column =>
    let c := if table.val = 5 then column.val + 14 else column.val
    routes := routes.modify table.val (fun cols => cols.set! c (8 * offset).toUSize)
  | .memory limb =>
    bytes := writeColumn bytes offset n (fun i => if hi : i < n then
      if machine.memory.initialized[i]! = 0 then ⟨0⟩
      else Packed.read machine.memory.values ⟨3 * i + limb.val, by omega⟩ else ⟨0⟩)
  | .memoryFinalize =>
    bytes := writeColumn bytes offset n (fun i => machine.book.power machine.memory.counts[i]!)
  | .bytecodeFinalize =>
    bytes := writeColumn bytes offset length (fun i => machine.book.power (machine.bytecodeCounts[i]?.getD 0))
  | .keccak =>
    let executed := counts[5]!
    let height := 2 ^ layout.height 5
    let middle := middleState (Array.replicate 25 0)
    for slot in [0:64] do
      let c := if slot < 50 then slot + 40 else slot - 50
      routes := routes.modify 5 (fun cols => cols.set! c (8 * (offset + slot * height)).toUSize)
      if 25 ≤ slot ∧ slot < 50 then
        bytes := writeColumn bytes (offset + slot * height + executed) (height - executed)
          fun _ => ⟨middle[slot - 25]!⟩
  return .yield (bytes, offset + length, routes)

/-- Each native preparation action has exactly its pure transition result. -/
theorem prepareAction_eq (prog : Program) (machine : Machine n) (layout : Layout) (counts : Array Nat)
    (piece : Piece) (state : Prepared) :
    prepareAction prog machine layout counts piece state =
      .ok (.yield (preparePiece prog machine layout counts state piece)) := by
  cases piece with
  | column table column => rfl
  | memory limb => rfl
  | memoryFinalize => rfl
  | bytecodeFinalize => rfl
  | keccak =>
    have normalized := congrArg
      (fun result : Except Error (Bytes × Array (Array USize)) => do
        let filled ← result
        pure (ForInStep.yield (filled.1, state.2.1 + 2 ^ (layout.height 5 + 6), filled.2)))
      (prepareSlotsAction_eq layout counts state.2.1 (state.1, state.2.2))
    simpa only [prepareAction, preparePiece, prepareSlotsAction, Piece.height,
      bind_assoc, pure_bind, ok_bind, pure, Except.pure] using normalized

/-- The initial route arrays have the exact physical widths of all six logical table prefixes. -/
def initialRoutes : Array (Array USize) :=
  #[Array.replicate 15 0, Array.replicate 15 0, Array.replicate 8 0,
    Array.replicate 15 0, Array.replicate 14 0, Array.replicate 90 0]

/-- One chronological emission writes its row at the current table prefix length and advances that prefix. -/
def emitStep (machine : Machine n) (routes : Array (Array USize))
    (state : Bytes × Array Nat) (step : WordStep) : Bytes × Array Nat :=
  let t := table step.instruction
  let i := state.2[t]!
  (emitRow machine step routes[t]! i.toUSize state.1, state.2.set! t (i + 1))

/-- The pure transition model uses the same counts, stable piece order, padding and final row destinations. -/
def builderModel (memoryLog : Nat) (prog : Program) (machine : Machine n) : Except Error ByteArray :=
  let counts := tableCountsFrom machine.steps.toList (Array.replicate 6 0)
  let layout : Layout := ⟨fun t => counts[t.val]!, memoryLog⟩
  let ordered := pieces prog layout
  let total := (ordered.map fun p => 2 ^ p.height prog layout).sum
  let block := 2 ^ (Fast.stackLog prog layout - 6)
  let committed := (total + block - 1) / block * block
  let initial := ByteArray.zeros (8 * committed)
  if hf : initial.size < USize.size then
    let prepared := ordered.foldl (preparePiece prog machine layout counts)
      (⟨initial, hf⟩, 0, initialRoutes)
    let emitted := machine.steps.toList.foldl (emitStep machine prepared.2.2) (prepared.1, Array.replicate 6 0)
    .ok emitted.1.data
  else .error .shape

/-- The exception-monad piece traversal is its pure ordered state fold. -/
theorem prepareActions_eq (prog : Program) (machine : Machine n) (layout : Layout) (counts : Array Nat)
    (ordered : List Piece) (initial : Prepared) :
    forIn ordered initial (prepareAction prog machine layout counts) =
      .ok (ordered.foldl (preparePiece prog machine layout counts) initial) :=
  forIn_transition ordered _ _ (prepareAction_eq prog machine layout counts) initial

/-- The complete native builder equals its pure counted transition model. -/
theorem stack_eq_builderModel (memoryLog : Nat) (prog : Program) (machine : Machine n) :
    stack memoryLog prog machine = builderModel memoryLog prog machine := by
  simp only [stack, builderModel, Array.forIn_pure_yield_eq_foldl, pure_bind,
    ← Array.foldl_toList, tableCountsFrom]
  apply dite_congr rfl
  · intro fits
    unfold initialRoutes
    conv_lhs =>
      arg 1
      change forIn _ _ (prepareAction prog machine _ _)
    rw [prepareActions_eq prog machine]
    simp only [ok_bind]
    rfl
  · intro denied
    rfl

/-- Every prepared piece advances the running word offset by precisely its physical length. -/
theorem preparePiece_offset (prog : Program) (machine : Machine n) (layout : Layout) (counts : Array Nat)
    (state : Prepared) (piece : Piece) :
    (preparePiece prog machine layout counts state piece).2.1 = state.2.1 + 2 ^ piece.height prog layout := by
  cases piece <;> rfl

/-- Preparing an arbitrary list of slots projects to its exact route-write fold. -/
theorem prepareSlotList_routes (layout : Layout) (counts : Array Nat) (offset : Nat)
    (slots : List Nat) (state : Bytes × Array (Array USize)) :
    (slots.foldl (prepareSlot layout counts offset) state).2 =
      slots.foldl (fun routes slot => writeRoute routes
        ⟨5, slotColumn slot, (8 * (offset + slot * 2 ^ layout.height 5)).toUSize⟩) state.2 := by
  induction slots generalizing state with
  | nil => rfl
  | cons slot slots ih =>
    rw [List.foldl_cons, ih, List.foldl_cons]
    rfl

/-- The packed-slot buffer updates do not affect the exact route-write schedule. -/
theorem prepareSlots_routes (layout : Layout) (counts : Array Nat) (offset : Nat)
    (state : Bytes × Array (Array USize)) :
    ((List.range 64).foldl (prepareSlot layout counts offset) state).2 =
      (pieceRouteWrites layout .keccak offset).foldl writeRoute state.2 := by
  rw [pieceRouteWrites, List.foldl_map]
  exact prepareSlotList_routes layout counts offset (List.range 64) state

section
attribute [local irreducible] List.foldl
set_option backward.isDefEq.respectTransparency true in
/-- Native piece preparation installs exactly that piece's scheduled physical-column routes. -/
theorem preparePiece_routes (prog : Program) (machine : Machine n) (layout : Layout) (counts : Array Nat)
    (state : Prepared) (piece : Piece) :
    (preparePiece prog machine layout counts state piece).2.2 =
      (pieceRouteWrites layout piece state.2.1).foldl writeRoute state.2.2 := by
  cases piece with
  | column table column => simp only [preparePiece, pieceRouteWrites, List.foldl_cons, List.foldl_nil]
  | memory limb | memoryFinalize | bytecodeFinalize =>
    simp only [preparePiece, pieceRouteWrites, List.foldl_nil]
  | keccak =>
    unfold preparePiece
    change ((List.range 64).foldl (prepareSlot layout counts state.2.1) (state.1, state.2.2)).2 = _
    rw [prepareSlots_routes]

end

/-- The complete physical route-write schedule, retaining stable piece order and prefix-sum offsets. -/
def routeSchedule (prog : Program) (layout : Layout) : Nat → List Piece → List RouteWrite
  | _, [] => []
  | offset, piece :: pieces => pieceRouteWrites layout piece offset ++
    routeSchedule prog layout (offset + 2 ^ piece.height prog layout) pieces

/-- Pure piece traversal computes the same sum of lengths used by the reference placements. -/
theorem preparePieces_offset (prog : Program) (machine : Machine n) (layout : Layout) (counts : Array Nat)
    (ordered : List Piece) (state : Prepared) :
    (ordered.foldl (preparePiece prog machine layout counts) state).2.1 =
      state.2.1 + (ordered.map (fun piece => 2 ^ piece.height prog layout)).sum := by
  induction ordered generalizing state with
  | nil => exact (Nat.add_zero _).symm
  | cons piece pieces ih =>
    rw [List.foldl_cons, ih, preparePiece_offset]
    simp only [List.map_cons, List.sum_cons, Nat.add_assoc]

/-- The actual native route arrays equal the full scheduled route-write fold at every prefix. -/
theorem preparePieces_routes (prog : Program) (machine : Machine n) (layout : Layout) (counts : Array Nat)
    (ordered : List Piece) (state : Prepared) :
    (ordered.foldl (preparePiece prog machine layout counts) state).2.2 =
      (routeSchedule prog layout state.2.1 ordered).foldl writeRoute state.2.2 := by
  induction ordered generalizing state with
  | nil => rfl
  | cons piece pieces ih =>
    rw [List.foldl_cons, ih, preparePiece_offset, preparePiece_routes, routeSchedule, List.foldl_append]

/-- A schedule containing no owner of a semantic column preserves its incoming route. -/
theorem routeSchedule_missing (prog : Program) (layout : Layout)
    (table : Fin 6) (column : Nat) (physical : column < physicalWidth table)
    (ordered : List Piece) (missing : routePiece table column physical ∉ ordered)
    (offset : Nat) (initial : USize) :
    (routeSchedule prog layout offset ordered).foldl (fun value entry =>
      if entry.table = table.val ∧ entry.column = column then entry.offset else value) initial = initial := by
  induction ordered generalizing offset initial with
  | nil => rfl
  | cons piece ordered ih =>
    rw [routeSchedule, List.foldl_append, pieceRoute_scalar layout piece offset table column physical]
    have different : piece ≠ routePiece table column physical := fun h => missing (h ▸ List.mem_cons_self ..)
    rw [ite_eq_right different]
    exact ih (fun h => missing (List.mem_cons_of_mem piece h)) _ _

/-- The unique owning piece installs the exact prefix-sum origin, independent of incoming routes. -/
theorem routeSchedule_selected (prog : Program) (layout : Layout)
    (table : Fin 6) (column : Nat) (physical : column < physicalWidth table)
    (ordered : List Piece) (unique : ordered.Nodup) (present : routePiece table column physical ∈ ordered)
    (offset : Nat) (initial : USize) :
    (routeSchedule prog layout offset ordered).foldl (fun value entry =>
      if entry.table = table.val ∧ entry.column = column then entry.offset else value) initial =
      (8 * (offset + ((ordered.take (ordered.idxOf (routePiece table column physical))).map
        (fun piece => 2 ^ piece.height prog layout)).sum + routeLocal layout table column 0)).toUSize := by
  induction ordered generalizing offset initial with
  | nil => cases present
  | cons piece ordered ih =>
    rw [routeSchedule, List.foldl_append, pieceRoute_scalar layout piece offset table column physical]
    by_cases same : piece = routePiece table column physical
    · rw [ite_eq_left same]
      have missing : routePiece table column physical ∉ ordered := by
        rw [← same]
        exact (List.nodup_cons.mp unique).1
      rw [routeSchedule_missing prog layout table column physical ordered missing]
      simp only [← same, List.idxOf_cons_self, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]
    · rw [ite_eq_right same]
      have rest : routePiece table column physical ∈ ordered := by
        rcases List.mem_cons.mp present with h | h
        · exact (same h.symm).elim
        · exact h
      rw [ih (List.nodup_cons.mp unique).2 rest, List.idxOf_cons_ne ordered same]
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_assoc]

/-- Initial route arrays cover every physically emitted logical coordinate. -/
theorem initialRoutes_shape (table : Fin 6) :
    table.val < initialRoutes.size ∧ physicalWidth table = (initialRoutes[table.val]!).size := by
  fin_cases table <;> decide

/-- Native route preparation computes precisely the extractor's named placement for every physical column. -/
theorem preparePieces_placement (prog : Program) (machine : Machine (2 ^ memoryLog))
    (bytes : Bytes) (table : Fin 6) (column : Nat)
    (physical : column < physicalWidth table) :
    let counts := tableCountsFrom machine.steps.toList (Array.replicate 6 0)
    let layout := witnessLayout ((machine.view memoryLog).witness prog)
    (((pieces prog layout).foldl (preparePiece prog machine layout counts)
      (bytes, 0, initialRoutes)).2.2[table.val]!)[column]! =
        (8 * routeAddress ((machine.view memoryLog).witness prog) table column physical 0).toUSize := by
  dsimp only
  rw [preparePieces_routes, routeWrites_get _ initialRoutes table.val column
    (initialRoutes_shape table).1 (by rw [← (initialRoutes_shape table).2]; exact physical),
    routeSchedule_selected prog _ table column physical _ (pieces_nodup prog _)
      (mem_pieces prog _ _)]
  simp only [Nat.zero_add, routeAddress, placement]

/-- Preparing a packed Keccak slot retains the complete preallocated byte length. -/
theorem prepareSlot_size (layout : Layout) (counts : Array Nat) (offset : Nat)
    (state : Bytes × Array (Array USize)) (slot : Nat) :
    (prepareSlot layout counts offset state slot).1.data.size = state.1.data.size := by
  unfold prepareSlot
  split
  · exact writeColumn_size ..
  · rfl

/-- Preparing any ordered packed-slot prefix retains the preallocated byte length. -/
theorem prepareSlotList_size (layout : Layout) (counts : Array Nat) (offset : Nat)
    (slots : List Nat) (state : Bytes × Array (Array USize)) :
    (slots.foldl (prepareSlot layout counts offset) state).1.data.size = state.1.data.size := by
  induction slots generalizing state with
  | nil => rfl
  | cons slot slots ih => rw [List.foldl_cons, ih, prepareSlot_size]

section
attribute [local irreducible] List.foldl
set_option backward.isDefEq.respectTransparency true in
/-- Every physical piece preparation retains the complete preallocated byte length. -/
theorem preparePiece_size (prog : Program) (machine : Machine n) (layout : Layout) (counts : Array Nat)
    (state : Prepared) (piece : Piece) :
    (preparePiece prog machine layout counts state piece).1.data.size = state.1.data.size := by
  cases piece with
  | column table column => rfl
  | memory limb | memoryFinalize | bytecodeFinalize => exact writeColumn_size ..
  | keccak =>
    unfold preparePiece
    change ((List.range 64).foldl (prepareSlot layout counts state.2.1) (state.1, state.2.2)).1.data.size = _
    rw [prepareSlotList_size]
end

/-- Preparing the entire physical piece schedule preserves the committed byte count. -/
theorem preparePieces_size (prog : Program) (machine : Machine n) (layout : Layout) (counts : Array Nat)
    (ordered : List Piece) (state : Prepared) :
    (ordered.foldl (preparePiece prog machine layout counts) state).1.data.size = state.1.data.size := by
  induction ordered generalizing state with
  | nil => rfl
  | cons piece ordered ih => rw [List.foldl_cons, ih, preparePiece_size]

/-- The complete pure builder transition with an explicit committed capacity and the reference layout. -/
def fullBuffer (memoryLog capacity : Nat) (prog : Program) (machine : Machine n)
    (fits : (ByteArray.zeros (8 * capacity)).size < USize.size) : Bytes :=
  let w := (machine.view memoryLog).witness prog
  let layout := witnessLayout w
  let counts := tableCountsFrom machine.steps.toList (Array.replicate 6 0)
  let prepared := (pieces prog layout).foldl (preparePiece prog machine layout counts)
    (⟨ByteArray.zeros (8 * capacity), fits⟩, 0, initialRoutes)
  (machine.steps.toList.foldl (emitStep machine prepared.2.2) (prepared.1, Array.replicate 6 0)).1

end LeanVmSecurity.Prover.Fast.Native
