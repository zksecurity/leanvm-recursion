/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.NativePieceRefinement
public import LeanVmSecurity.Prover.StackRefinement

/-! Physical destinations of the direct builder's logical columns. -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace LeanVmSecurity.Prover.Fast.Native
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol LeanVmSecurity.Instance BF64

/-- The logical prefix physically stored by the direct builder; Keccak outputs remain virtual. -/
def physicalWidth (table : Fin 6) : Nat :=
  if table.val = 5 then 90 else opcodeWidth (tableOpcode table)

/-- Every physically emitted coordinate belongs either to its own column or the packed Keccak region. -/
def routePiece (table : Fin 6) (column : Nat) (physical : column < physicalWidth table) : Piece :=
  if ht : table.val = 5 then
    if packed : column < 14 ∨ 40 ≤ column then .keccak
    else .column table ⟨column - 14, by simp only [committedWidth, ht, ↓reduceIte]; omega⟩
  else .column table ⟨column, by simpa only [physicalWidth, committedWidth, ht, ↓reduceIte] using physical⟩

/-- Packed slots add a whole-column displacement; ordinary columns start at their piece origin. -/
def routeLocal (layout : Layout) (table : Fin 6) (column row : Nat) : Nat :=
  if packedColumn table column then keccakSlot column * 2 ^ layout.height 5 + row else row

/-- A packed column's slot is injective on precisely the metadata/input/middle coordinates. -/
theorem keccakSlot_injective (a b : Nat)
    (ha : a < 14 ∨ 40 ≤ a ∧ a < 90) (hb : b < 14 ∨ 40 ≤ b ∧ b < 90)
    (equal : keccakSlot a = keccakSlot b) : a = b := by
  unfold keccakSlot at equal
  split_ifs at equal <;> omega

/-- Every routed local coordinate fits the exact physical piece selected by its logical column. -/
theorem routeLocal_bound (prog : Program) (layout : Layout) (table : Fin 6)
    (column : Nat) (physical : column < physicalWidth table) (row : Fin (2 ^ layout.height table)) :
    routeLocal layout table column row.val < 2 ^ (routePiece table column physical).height prog layout := by
  unfold routePiece
  split
  · next ht =>
    have tableEq : table = 5 := Fin.ext ht
    subst table
    have bound : column < 90 := by change column < 90 at physical; exact physical
    split
    · next packed =>
      have belongs : packedColumn 5 column := ⟨rfl, by omega⟩
      have slotBound := keccakSlot_lt belongs
      simp only [routeLocal, belongs, ↓reduceIte, Piece.height, pow_add]
      have pos := Nat.two_pow_pos (layout.height 5)
      have rows := row.isLt
      have upper := Nat.mul_le_mul_right (2 ^ layout.height 5) (show keccakSlot column + 1 ≤ 64 by omega)
      simp only [Nat.add_mul, Nat.one_mul] at upper
      norm_num only at upper ⊢
      omega
    · next ordinary =>
      have notPacked : ¬ packedColumn 5 column := by simp only [packedColumn]; omega
      simp only [routeLocal, notPacked, ↓reduceIte, Piece.height]
      exact row.isLt
  · next ht =>
    have notPacked : ¬ packedColumn table column := fun h => ht h.1
    simp only [routeLocal, notPacked, ↓reduceIte, Piece.height]
    exact row.isLt

/-- The native route destination expressed using the extractor's named physical placement. -/
def routeAddress {prog : Program} (w : Witness prog) (table : Fin 6)
    (column : Nat) (physical : column < physicalWidth table) (row : Nat) : Nat :=
  (placement w (routePiece table column physical)).offset + routeLocal (witnessLayout w) table column row

/-- Every routed row coordinate lies within its selected physical window. -/
theorem routeAddress_window {prog : Program} (w : Witness prog) (table : Fin 6)
    (column : Nat) (physical : column < physicalWidth table)
    (row : Fin (2 ^ (witnessLayout w).height table)) :
    (blocks prog (witnessLayout w)).InWindow
      (pieceIndex prog (witnessLayout w) (routePiece table column physical))
      (routeAddress w table column physical row.val) := by
  have bound := routeLocal_bound prog (witnessLayout w) table column physical row
  simp only [routeAddress, placement_offset, Algebra.Blocks.InWindow, block_size]
  omega

/-- A route stays inside the live stack, before the committed PCS tail padding. -/
theorem routeAddress_live {prog : Program} (w : Witness prog) (shape : WellShapedData w.data)
    (table : Fin 6) (column : Nat) (physical : column < physicalWidth table)
    (row : Fin (2 ^ (witnessLayout w).height table)) :
    routeAddress w table column physical row.val < (liveWords w).size := by
  rw [liveWords_size w shape]
  have window := routeAddress_window w table column physical row
  have bound := (blocks prog (witnessLayout w)).offset_add_pow_le_total
    (pieceIndex prog (witnessLayout w) (routePiece table column physical))
  exact window.2.trans_le bound

/-- Two equal route addresses must belong to the same physical piece. -/
theorem routeAddress_piece_eq {prog : Program} (w : Witness prog) (a b : Fin 6)
    (ca cb : Nat) (ha : ca < physicalWidth a) (hb : cb < physicalWidth b)
    (ra : Fin (2 ^ (witnessLayout w).height a)) (rb : Fin (2 ^ (witnessLayout w).height b))
    (equal : routeAddress w a ca ha ra.val = routeAddress w b cb hb rb.val) :
    routePiece a ca ha = routePiece b cb hb := by
  have left := routeAddress_window w a ca ha ra
  have right := routeAddress_window w b cb hb rb
  rw [← equal] at right
  have index := (blocks prog (witnessLayout w)).inWindow_unique left right
  have piecesEq := congrArg (pieceEquiv prog (witnessLayout w)) index
  simpa only [pieceIndex, Equiv.apply_symm_apply] using piecesEq

/-- The semantic column assigned to one of the native builder's sixty-four Keccak slots. -/
def slotColumn (slot : Nat) : Nat := if slot < 50 then slot + 40 else slot - 50

/-- Native Keccak slots select only the packed metadata/input/middle columns. -/
theorem slotColumn_packed (slot : Nat) (bound : slot < 64) : packedColumn 5 (slotColumn slot) := by
  unfold packedColumn slotColumn
  split <;> exact ⟨rfl, by omega⟩

/-- The extractor's slot map is inverse to native route construction. -/
theorem keccakSlot_slotColumn (slot : Nat) (bound : slot < 64) : keccakSlot (slotColumn slot) = slot := by
  unfold keccakSlot slotColumn
  split_ifs <;> omega

/-- Packed semantic columns recover their exact native slot-construction index. -/
theorem slotColumn_keccakSlot (column : Nat) (packed : packedColumn 5 column) :
    slotColumn (keccakSlot column) = column := by
  dsimp only [packedColumn] at packed
  unfold keccakSlot slotColumn
  split_ifs <;> omega

/-- Distinct native Keccak slots cannot overwrite one another's semantic route. -/
theorem slotColumn_injective (a b : Nat) (ha : a < 64) (hb : b < 64)
    (equal : slotColumn a = slotColumn b) : a = b := by
  have same := congrArg keccakSlot equal
  rwa [keccakSlot_slotColumn a ha, keccakSlot_slotColumn b hb] at same

/-- One assignment made to a semantic column route during physical piece traversal. -/
structure RouteWrite where
  /-- Table index receiving this destination. -/
  table : Nat
  /-- Semantic column index receiving this destination. -/
  column : Nat
  /-- Byte offset of the physical column origin. -/
  offset : USize

/-- Apply one of the direct builder's mutable route updates. -/
def writeRoute (routes : Array (Array USize)) (entry : RouteWrite) : Array (Array USize) :=
  routes.modify entry.table (fun cols => cols.set! entry.column entry.offset)

/-- Route updates preserve the number of table entries. -/
theorem writeRoute_size (routes : Array (Array USize)) (entry : RouteWrite) :
    (writeRoute routes entry).size = routes.size := Array.size_modify

/-- Route updates preserve every table's semantic-column capacity. -/
theorem writeRoute_columns (routes : Array (Array USize)) (entry : RouteWrite) (table : Nat)
    (inside : table < routes.size) :
    ((writeRoute routes entry)[table]!).size = (routes[table]!).size := by
  rw [getElem!_pos _ _ (by rw [writeRoute_size]; exact inside), getElem!_pos routes table inside]
  simp only [writeRoute, Array.getElem_modify]
  split <;> simp only [Array.size_set!]

/-- Reading an updated route changes precisely its named table and column. -/
theorem writeRoute_get (routes : Array (Array USize)) (entry : RouteWrite) (table column : Nat)
    (tableBound : table < routes.size) (columnBound : column < (routes[table]!).size) :
    ((writeRoute routes entry)[table]!)[column]! =
      if entry.table = table ∧ entry.column = column then entry.offset else (routes[table]!)[column]! := by
  rw [getElem!_pos (writeRoute routes entry) table (by rw [writeRoute_size]; exact tableBound),
    getElem!_pos routes table tableBound]
  simp only [writeRoute, Array.getElem_modify]
  by_cases sameTable : entry.table = table
  · rw [ite_eq_left sameTable]
    by_cases sameColumn : entry.column = column
    · rw [ite_eq_left ⟨sameTable, sameColumn⟩]
      simp only [sameColumn]
      exact Array.getElem!_set!_self _ _ _ (by simpa only [getElem!_pos routes table tableBound] using columnBound)
    · rw [ite_eq_right (by omega)]
      exact Array.getElem!_set!_ne _ _ _ _ sameColumn
  · rw [ite_eq_right sameTable, ite_eq_right (by omega)]

/-- An arbitrary route-write schedule retains both table and semantic-column capacities. -/
theorem routeWrites_shape (entries : List RouteWrite) (routes : Array (Array USize)) :
    (entries.foldl writeRoute routes).size = routes.size ∧
      ∀ table, table < routes.size →
        ((entries.foldl writeRoute routes)[table]!).size = (routes[table]!).size := by
  induction entries generalizing routes with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons entry entries ih =>
    obtain ⟨size, columns⟩ := ih (writeRoute routes entry)
    refine ⟨size.trans (writeRoute_size routes entry), ?_⟩
    intro table inside
    exact (columns table (by rw [writeRoute_size]; exact inside)).trans
      (writeRoute_columns routes entry table inside)

/-- Every route read through the entire schedule is the scalar fold of exactly the matching assignments. -/
theorem routeWrites_get (entries : List RouteWrite) (routes : Array (Array USize)) (table column : Nat)
    (tableBound : table < routes.size) (columnBound : column < (routes[table]!).size) :
    ((entries.foldl writeRoute routes)[table]!)[column]! =
      entries.foldl (fun offset entry =>
        if entry.table = table ∧ entry.column = column then entry.offset else offset) (routes[table]!)[column]! := by
  induction entries generalizing routes with
  | nil => rfl
  | cons entry entries ih =>
    rw [List.foldl_cons, ih _ (by rw [writeRoute_size]; exact tableBound)
      (by rw [writeRoute_columns routes entry table tableBound]; exact columnBound),
      writeRoute_get routes entry table column tableBound columnBound]
    rfl

/-- A matching route-write schedule selects its common destination exactly when a matching assignment occurs. -/
theorem routeScalar_value (entries : List RouteWrite) (table column : Nat) (value initial : USize)
    (consistent : ∀ entry ∈ entries, entry.table = table ∧ entry.column = column → entry.offset = value) :
    entries.foldl (fun offset entry =>
      if entry.table = table ∧ entry.column = column then entry.offset else offset) initial =
      if ∃ entry ∈ entries, entry.table = table ∧ entry.column = column then value else initial := by
  induction entries generalizing initial with
  | nil => rfl
  | cons entry entries ih =>
    rw [List.foldl_cons]
    have rest := fun e he => consistent e (List.mem_cons_of_mem entry he)
    rw [ih _ rest]
    by_cases head : entry.table = table ∧ entry.column = column
    · rw [ite_eq_left head, consistent entry (List.mem_cons_self ..) head]
      split
      · rw [ite_eq_left ⟨entry, List.mem_cons_self .., head⟩]
      · rw [ite_eq_left ⟨entry, List.mem_cons_self .., head⟩]
    · rw [ite_eq_right head]
      have selected : (∃ e ∈ entry :: entries, e.table = table ∧ e.column = column) ↔
          ∃ e ∈ entries, e.table = table ∧ e.column = column := by
        constructor
        · rintro ⟨e, he, equal⟩
          rcases List.mem_cons.mp he with rfl | he
          · exact (head equal).elim
          · exact ⟨e, he, equal⟩
        · rintro ⟨e, he, equal⟩
          exact ⟨e, List.mem_cons_of_mem entry he, equal⟩
      simp only [selected]

/-- The route-write schedule contributed by one physical piece at its chronological stack offset. -/
def pieceRouteWrites (layout : Layout) (piece : Piece) (offset : Nat) : List RouteWrite :=
  match piece with
  | .column table column =>
    [⟨table.val, if table.val = 5 then column.val + 14 else column.val, (8 * offset).toUSize⟩]
  | .keccak => (List.range 64).map fun slot =>
    ⟨5, slotColumn slot, (8 * (offset + slot * 2 ^ layout.height 5)).toUSize⟩
  | _ => []

/-- Packed Keccak route construction assigns precisely its sixty-four semantic columns. -/
theorem keccakRoute_selected (layout : Layout) (offset table column : Nat) :
    (∃ entry ∈ pieceRouteWrites layout .keccak offset,
      entry.table = table ∧ entry.column = column) ↔
      table = 5 ∧ packedColumn 5 column := by
  constructor
  · rintro ⟨entry, member, equal⟩
    obtain ⟨slot, inside, rfl⟩ := List.mem_map.mp member
    have bound := List.mem_range.mp inside
    exact ⟨equal.1.symm, equal.2 ▸ slotColumn_packed slot bound⟩
  · rintro ⟨rfl, packed⟩
    let slot := keccakSlot column
    have inside : slot ∈ List.range 64 := List.mem_range.mpr (keccakSlot_lt packed)
    refine ⟨⟨5, slotColumn slot, (8 * (offset + slot * 2 ^ layout.height 5)).toUSize⟩,
      List.mem_map.mpr ⟨slot, inside, rfl⟩, rfl, ?_⟩
    exact slotColumn_keccakSlot column packed

/-- Every assignment to a packed Keccak column has the exact extractor slot displacement. -/
theorem keccakRoute_value (layout : Layout) (offset table column : Nat) (entry : RouteWrite)
    (member : entry ∈ pieceRouteWrites layout .keccak offset)
    (equal : entry.table = table ∧ entry.column = column) :
    entry.offset = (8 * (offset + keccakSlot column * 2 ^ layout.height 5)).toUSize := by
  obtain ⟨slot, inside, rfl⟩ := List.mem_map.mp member
  have bound := List.mem_range.mp inside
  have selected : slotColumn slot = column := equal.2
  rw [← selected, keccakSlot_slotColumn slot bound]

/-- Applying all packed-slot updates preserves every other table/column and installs the exact slot origins. -/
theorem keccakRoute_get (layout : Layout) (offset : Nat) (routes : Array (Array USize))
    (table column : Nat) (tableBound : table < routes.size) (columnBound : column < (routes[table]!).size) :
    (((pieceRouteWrites layout .keccak offset).foldl writeRoute routes)[table]!)[column]! =
      if table = 5 ∧ packedColumn 5 column then
        (8 * (offset + keccakSlot column * 2 ^ layout.height 5)).toUSize else (routes[table]!)[column]! := by
  rw [routeWrites_get _ routes table column tableBound columnBound,
    routeScalar_value _ table column _ _ (keccakRoute_value layout offset table column)]
  simp only [keccakRoute_selected]

/-- A physical piece contributes a route exactly for the semantic columns it owns. -/
theorem pieceRoute_selected (layout : Layout) (piece : Piece) (offset : Nat)
    (table : Fin 6) (column : Nat) (physical : column < physicalWidth table) :
    (∃ entry ∈ pieceRouteWrites layout piece offset,
      entry.table = table.val ∧ entry.column = column) ↔ piece = routePiece table column physical := by
  cases piece with
  | memory limb | memoryFinalize | bytecodeFinalize =>
    simp only [pieceRouteWrites, List.not_mem_nil, false_and, exists_false]
    unfold routePiece
    split_ifs <;> simp
  | keccak =>
    rw [keccakRoute_selected]
    by_cases ht : table.val = 5
    · have bound : column < 90 := by simpa only [physicalWidth, ht, ↓reduceIte] using physical
      simp only [routePiece, ht, ↓reduceDIte, packedColumn, true_and]
      split
      · next packed => simp only [eq_self, iff_true]; omega
      · next ordinary => simp only [reduceCtorEq, iff_false]; omega
    · simp only [routePiece, ht, ↓reduceDIte, false_and, reduceCtorEq]
  | column t c =>
    simp only [pieceRouteWrites, List.mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨same, selected⟩
      have tableEq : t = table := Fin.ext same
      subst t
      unfold routePiece
      split
      · next ht =>
        have hc : c.val < 26 := by simpa only [committedWidth, ht, ↓reduceIte] using c.isLt
        simp only [ht, ↓reduceIte] at selected
        rw [dite_eq_right (by omega)]
        congr 1
        apply Fin.ext
        change c.val = column - 14
        omega
      · next ht =>
        simp only [ht, ↓reduceIte] at selected
        congr 1
        exact Fin.ext selected
    · intro same
      unfold routePiece at same
      split at same
      · next ht =>
        split at same
        · cases same
        · cases same
          exact ⟨rfl, by simp only [ht, ↓reduceIte]; omega⟩
      · next ht =>
        cases same
        exact ⟨rfl, by simp only [ht, ↓reduceIte]⟩

/-- A selected piece route has exactly its piece origin plus its packed-slot displacement. -/
theorem pieceRoute_value (layout : Layout) (piece : Piece) (offset : Nat)
    (table : Fin 6) (column : Nat) (_physical : column < physicalWidth table)
    (entry : RouteWrite) (member : entry ∈ pieceRouteWrites layout piece offset)
    (selected : entry.table = table.val ∧ entry.column = column) :
    entry.offset = (8 * (offset + routeLocal layout table column 0)).toUSize := by
  cases piece with
  | memory limb | memoryFinalize | bytecodeFinalize => cases member
  | keccak =>
    have packed := (keccakRoute_selected layout offset table.val column).mp ⟨entry, member, selected⟩
    have belongs : packedColumn table column := ⟨packed.1, packed.2.2⟩
    rw [keccakRoute_value layout offset table.val column entry member selected]
    simp only [routeLocal, belongs, ↓reduceIte, Nat.add_zero]
  | column t c =>
    have equal : entry = ⟨t.val, if t.val = 5 then c.val + 14 else c.val, (8 * offset).toUSize⟩ :=
      List.mem_singleton.mp member
    subst entry
    have tableEq : t = table := Fin.ext selected.1
    subst t
    have ordinary : ¬ packedColumn table column := by
      intro packed
      have hc := c.isLt
      simp only [committedWidth, packed.1, ↓reduceIte] at hc
      simp only [packed.1, ↓reduceIte] at selected
      have hp := packed.2
      omega
    simp only [routeLocal, ordinary, ↓reduceIte, Nat.add_zero]

/-- Folding one piece's routes changes precisely the columns belonging to that piece. -/
theorem pieceRoute_scalar (layout : Layout) (piece : Piece) (offset : Nat)
    (table : Fin 6) (column : Nat) (physical : column < physicalWidth table) (initial : USize) :
    (pieceRouteWrites layout piece offset).foldl (fun value entry =>
      if entry.table = table.val ∧ entry.column = column then entry.offset else value) initial =
      if piece = routePiece table column physical then
        (8 * (offset + routeLocal layout table column 0)).toUSize else initial := by
  rw [routeScalar_value _ table.val column _ initial
    (pieceRoute_value layout piece offset table column physical)]
  exact if_congr (pieceRoute_selected layout piece offset table column physical) rfl rfl

/-- Whole-column displacement and an in-range row have unique quotient and remainder. -/
theorem slot_row_injective (height : Nat) (positive : 0 < height) (a b ra rb : Nat)
    (ha : ra < height) (hb : rb < height) (equal : a * height + ra = b * height + rb) :
    a = b ∧ ra = rb := by
  have quotient := congrArg (fun i => i / height) equal
  change (a * height + ra) / height = (b * height + rb) / height at quotient
  rw [Nat.add_comm (a * height), Nat.add_mul_div_right _ _ positive,
    Nat.add_comm (b * height), Nat.add_mul_div_right _ _ positive,
    Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, Nat.zero_add, Nat.zero_add] at quotient
  exact ⟨quotient, by rw [quotient] at equal; omega⟩

/-- Distinct physical table coordinates never alias, including the packed Keccak metadata slots. -/
theorem routeAddress_injective {prog : Program} (w : Witness prog) (a b : Fin 6)
    (ca cb : Nat) (ha : ca < physicalWidth a) (hb : cb < physicalWidth b)
    (ra : Fin (2 ^ (witnessLayout w).height a)) (rb : Fin (2 ^ (witnessLayout w).height b))
    (equal : routeAddress w a ca ha ra.val = routeAddress w b cb hb rb.val) :
    a = b ∧ ca = cb ∧ ra.val = rb.val := by
  have owner := routeAddress_piece_eq w a b ca cb ha hb ra rb equal
  have coordinate : routeLocal (witnessLayout w) a ca ra.val = routeLocal (witnessLayout w) b cb rb.val := by
    unfold routeAddress at equal
    rw [owner] at equal
    omega
  unfold routePiece at owner
  split_ifs at owner with aFive aPacked bFive bPacked bFive bFive bPacked bFive
  · have tableEq : a = b := Fin.ext (aFive.trans bFive.symm)
    subst b
    have aEq : a = 5 := Fin.ext aFive
    subst a
    have boundA : ca < 90 := ha
    have boundB : cb < 90 := hb
    have packedA : packedColumn 5 ca := ⟨rfl, by omega⟩
    have packedB : packedColumn 5 cb := ⟨rfl, by omega⟩
    simp only [routeLocal, packedA, packedB, ↓reduceIte] at coordinate
    obtain ⟨slots, rows⟩ := slot_row_injective _ (Nat.two_pow_pos _) _ _ _ _ ra.isLt rb.isLt coordinate
    exact ⟨rfl, keccakSlot_injective ca cb (by omega) (by omega) slots, rows⟩
  all_goals
    obtain ⟨tables, columns⟩ := Piece.column.inj owner
    subst b
    have columnEq := congrArg Fin.val (eq_of_heq columns)
    dsimp only at columnEq
    have equalColumns : ca = cb := by omega
    rw [← equalColumns] at coordinate ⊢
    have notPacked : ¬ packedColumn a ca := by
      unfold packedColumn
      omega
    simp only [routeLocal, notPacked, ↓reduceIte] at coordinate
    exact ⟨rfl, rfl, coordinate⟩

/-- Advancing a logical row adds precisely one word per row to its physical column base. -/
theorem routeAddress_row {prog : Program} (w : Witness prog) (table : Fin 6)
    (column : Nat) (physical : column < physicalWidth table) (row : Nat) :
    routeAddress w table column physical row = routeAddress w table column physical 0 + row := by
  unfold routeAddress routeLocal
  split <;> omega

end LeanVmSecurity.Prover.Fast.Native
