/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.NativeBytesRefinement
public import LeanVmSecurity.Prover.Fast.NativeBuilderModel

/-! Complete row emission and preservation of physical coordinates outside the emitted row. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast.Native
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol LeanVmSecurity.Instance BF64

/-- The logical physical-prefix width selected by the fused native emitter. -/
def emittedWidth (machine : Machine n) (step : WordStep) : Nat :=
  match step.instruction with
  | .keccak .. => 90
  | _ => (row machine step).size

/-- Every fused emission uses exactly the physical prefix width of its instruction table. -/
theorem emittedWidth_eq (machine : Machine n) (step : WordStep) :
    emittedWidth machine step = physicalWidth ⟨table step.instruction, table_bound _⟩ := by
  rcases step with ⟨pc, fp, instruction, counts, cells, bc⟩
  cases instruction <;> rfl

/-- Emit an explicit ordered list of logical columns into their final routed destinations. -/
def emitColumns (offsets : Array USize) (index : USize) (values : Array Word)
    (columns : List Nat) (bytes : Bytes) : Bytes :=
  columns.foldl (fun bytes c => emit offsets index bytes c values[c]!) bytes

/-- The scalar fused row emitter equals its ordered physical-column fold. -/
theorem emitRow_columns (machine : Machine n) (step : WordStep) (offsets : Array USize)
    (index : USize) (bytes : Bytes) :
    emitRow machine step offsets index bytes =
      emitColumns offsets index (row machine step) (List.range (emittedWidth machine step)) bytes := by
  rw [emitRow_eq]
  simp only [emitArray, emittedWidth, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range',
    List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, emitColumns]
  rfl

/-- Any ordered row-prefix write retains the exact byte length of its input buffer. -/
theorem emitColumns_size (offsets : Array USize) (index : USize) (values : Array Word)
    (columns : List Nat) (bytes : Bytes) :
    (emitColumns offsets index values columns bytes).data.size = bytes.data.size := by
  induction columns generalizing bytes with
  | nil => rfl
  | cons c columns ih =>
    change (emitColumns offsets index values columns (emit offsets index bytes c values[c]!)).data.size = _
    rw [ih, emit_size]

/-- Every fused instruction emission retains the preallocated stack length. -/
theorem emitRow_size (machine : Machine n) (step : WordStep) (offsets : Array USize)
    (index : USize) (bytes : Bytes) :
    (emitRow machine step offsets index bytes).data.size = bytes.data.size := by
  rw [emitRow_columns, emitColumns_size]

/-- A column schedule writes one queried coordinate precisely when its matching column occurs. -/
theorem emitColumns_wordAt (offsets : Array USize) (index : Nat) (values : Array Word)
    (columns : List Nat) (locations : Nat → Nat)
    (routed : ∀ c ∈ columns, offsets[c]! = (8 * locations c).toUSize)
    (bounded : ∀ c ∈ columns, locations c + index < capacity)
    (query : Fin capacity) (selected : Prop) [Decidable selected] (column : Nat)
    (agreeAt : ∀ c ∈ columns, locations c + index = query.val ↔ selected ∧ c = column)
    (bytes : Bytes) (size : bytes.data.size = 8 * capacity) :
    wordAt (emitColumns offsets index.toUSize values columns bytes) query.val =
      if selected ∧ column ∈ columns then values[column]! else wordAt bytes query.val := by
  induction columns generalizing bytes with
  | nil => simp only [emitColumns, List.foldl_nil, List.not_mem_nil, and_false, ↓reduceIte]
  | cons c columns ih =>
    change wordAt (emitColumns offsets index.toUSize values columns
      (emit offsets index.toUSize bytes c values[c]!)) query.val = _
    rw [ih (fun d hd => routed d (List.mem_cons_of_mem c hd))
      (fun d hd => bounded d (List.mem_cons_of_mem c hd))
      (fun d hd => agreeAt d (List.mem_cons_of_mem c hd)) _
      ((emit_size ..).trans size),
      wordAt_emit bytes size offsets c (locations c) index (routed c (List.mem_cons_self ..))
        (bounded c (List.mem_cons_self ..)) _ query]
    have matchHead := agreeAt c (List.mem_cons_self ..)
    by_cases later : selected ∧ column ∈ columns
    · rw [ite_eq_left later, ite_eq_left ⟨later.1, List.mem_cons_of_mem c later.2⟩]
    · rw [ite_eq_right later]
      by_cases here : selected ∧ c = column
      · rw [ite_eq_left (matchHead.mpr here), here.2,
          ite_eq_left ⟨here.1, List.mem_cons_self ..⟩]
      · rw [ite_eq_right (fun h => here (matchHead.mp h)),
          ite_eq_right (by
            rintro ⟨active, member⟩
            rcases List.mem_cons.mp member with equal | member
            · exact here ⟨active, equal.symm⟩
            · exact later ⟨active, member⟩)]

/-- One complete fused row changes exactly its own table and chronological row coordinates. -/
theorem emitRow_wordAt {prog : Program} (w : Witness prog) (shape : WellShapedData w.data)
    (machine : Machine n) (step : WordStep) (offsets : Array USize) (index : Nat)
    (indexBound : index < 2 ^ (witnessLayout w).height ⟨table step.instruction, table_bound _⟩)
    (routed : ∀ c (physical : c < physicalWidth ⟨table step.instruction, table_bound _⟩),
      offsets[c]! = (8 * routeAddress w ⟨table step.instruction, table_bound _⟩ c physical 0).toUSize)
    (capacityBound : (liveWords w).size ≤ capacity) (bytes : Bytes) (size : bytes.data.size = 8 * capacity)
    (queryTable : Fin 6) (queryColumn : Nat) (queryPhysical : queryColumn < physicalWidth queryTable)
    (queryRow : Fin (2 ^ (witnessLayout w).height queryTable)) :
    wordAt (emitRow machine step offsets index.toUSize bytes)
      (routeAddress w queryTable queryColumn queryPhysical queryRow.val) =
      if table step.instruction = queryTable.val ∧ index = queryRow.val then
        (row machine step)[queryColumn]! else wordAt bytes
          (routeAddress w queryTable queryColumn queryPhysical queryRow.val) := by
  let t : Fin 6 := ⟨table step.instruction, table_bound _⟩
  let locations := fun c => if physical : c < physicalWidth t then routeAddress w t c physical 0 else 0
  let query : Fin capacity := ⟨routeAddress w queryTable queryColumn queryPhysical queryRow.val,
    (routeAddress_live w shape queryTable queryColumn queryPhysical queryRow).trans_le capacityBound⟩
  have columnsBound : ∀ c ∈ List.range (physicalWidth t), c < physicalWidth t := fun _ h => List.mem_range.mp h
  have routes : ∀ c ∈ List.range (physicalWidth t), offsets[c]! = (8 * locations c).toUSize := by
    intro c member
    simp only [locations, columnsBound c member, ↓reduceDIte]
    exact routed c (columnsBound c member)
  have inside : ∀ c ∈ List.range (physicalWidth t), locations c + index < capacity := by
    intro c member
    simp only [locations, columnsBound c member, ↓reduceDIte]
    rw [← routeAddress_row]
    exact (routeAddress_live w shape t c (columnsBound c member) ⟨index, indexBound⟩).trans_le capacityBound
  have agreeAt : ∀ c ∈ List.range (physicalWidth t), locations c + index = query.val ↔
      (t.val = queryTable.val ∧ index = queryRow.val) ∧ c = queryColumn := by
    intro c member
    simp only [locations, columnsBound c member, ↓reduceDIte]
    rw [← routeAddress_row]
    constructor
    · intro equal
      obtain ⟨tables, columns, rows⟩ := routeAddress_injective w t queryTable c queryColumn
        (columnsBound c member) queryPhysical ⟨index, indexBound⟩ queryRow equal
      exact ⟨⟨congrArg Fin.val tables, rows⟩, columns⟩
    · rintro ⟨⟨tables, rows⟩, columns⟩
      have tablesEq : t = queryTable := Fin.ext tables
      subst queryTable
      subst c
      simp only [query, rows]
  rw [emitRow_columns, emittedWidth_eq]
  have result := emitColumns_wordAt offsets index (row machine step) (List.range (physicalWidth t))
    locations routes inside query (t.val = queryTable.val ∧ index = queryRow.val) queryColumn
    agreeAt bytes size
  have selected : ((t.val = queryTable.val ∧ index = queryRow.val) ∧
      queryColumn ∈ List.range (physicalWidth t)) ↔ t.val = queryTable.val ∧ index = queryRow.val := by
    constructor
    · exact And.left
    · intro same
      have tables : t = queryTable := Fin.ext same.1
      exact ⟨same, List.mem_range.mpr (by rw [tables]; exact queryPhysical)⟩
  simpa only [selected] using result

/-- Complete row emission preserves every physical coordinate outside that row's routed destinations. -/
theorem emitRow_unrouted {prog : Program} (w : Witness prog) (shape : WellShapedData w.data)
    (machine : Machine n) (step : WordStep) (offsets : Array USize) (index : Nat)
    (indexBound : index < 2 ^ (witnessLayout w).height ⟨table step.instruction, table_bound _⟩)
    (routed : ∀ c (physical : c < physicalWidth ⟨table step.instruction, table_bound _⟩),
      offsets[c]! = (8 * routeAddress w ⟨table step.instruction, table_bound _⟩ c physical 0).toUSize)
    (capacityBound : (liveWords w).size ≤ capacity) (bytes : Bytes) (size : bytes.data.size = 8 * capacity)
    (query : Fin capacity)
    (outside : ∀ c (physical : c < physicalWidth ⟨table step.instruction, table_bound _⟩),
      routeAddress w ⟨table step.instruction, table_bound _⟩ c physical index ≠ query.val) :
    wordAt (emitRow machine step offsets index.toUSize bytes) query.val = wordAt bytes query.val := by
  let t : Fin 6 := ⟨table step.instruction, table_bound _⟩
  let locations := fun c => if physical : c < physicalWidth t then routeAddress w t c physical 0 else 0
  have routes : ∀ c ∈ List.range (physicalWidth t), offsets[c]! = (8 * locations c).toUSize := by
    intro c member
    have bound := List.mem_range.mp member
    simp only [locations, bound, ↓reduceDIte]
    exact routed c bound
  have inside : ∀ c ∈ List.range (physicalWidth t), locations c + index < capacity := by
    intro c member
    have bound := List.mem_range.mp member
    simp only [locations, bound, ↓reduceDIte]
    rw [← routeAddress_row]
    exact (routeAddress_live w shape t c bound ⟨index, indexBound⟩).trans_le capacityBound
  have unrelated : ∀ c ∈ List.range (physicalWidth t), locations c + index = query.val ↔ False ∧ c = 0 := by
    intro c member
    have bound := List.mem_range.mp member
    simp only [locations, bound, ↓reduceDIte, false_and, iff_false]
    rw [← routeAddress_row]
    exact outside c bound
  rw [emitRow_columns, emittedWidth_eq]
  have result := emitColumns_wordAt offsets index (row machine step) (List.range (physicalWidth t))
    locations routes inside query False 0 unrelated bytes size
  simpa only [false_and, ↓reduceIte] using result

end LeanVmSecurity.Prover.Fast.Native
