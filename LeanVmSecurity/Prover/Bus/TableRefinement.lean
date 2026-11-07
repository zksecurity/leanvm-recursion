/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.DescentRefinement
public import LeanVmSecurity.Prover.Bus.EndpointRefinement
public import LeanVmSecurity.Prover.Bus.Table

/-! High-variable restrictions of the packed factors in the late-joining table sumcheck. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- A low coordinate interpolates the two interleaved source tables at the remaining point. -/
theorem mle_cons (f : Nat → E) (r : E) (point : List E) :
    Protocol.mle (point.length + 1) f (r :: point) =
      (1 - r) * Protocol.mle point.length (fun i => f (2 * i)) point +
        r * Protocol.mle point.length (fun i => f (1 + 2 * i)) point := by
  have line (i : Nat) : Protocol.mle 1 (fun j => f (j + 2 * i)) [r] =
      (1 - r) * f (2 * i) + r * f (1 + 2 * i) := by
    change (∑ j : Fin 2, f (j.val + 2 * i) * ∏ k : Fin 1,
      eqFactor ([r].getD k.val 0) (bit j.val k.val)) = _
    rw [Fin.sum_univ_two]
    simp only [Fin.prod_univ_one, Fin.val_zero, Fin.val_one, List.getD_cons_zero,
      show bit 0 0 = (0 : E) from rfl, show bit 1 0 = (1 : E) from rfl,
      eqFactor, sub_zero, sub_self, mul_one, mul_zero, zero_add, add_zero]
    ring
  have split := Protocol.GrandProduct.mle_append f [r] point
  simp only [List.length_singleton] at split
  rw [Nat.add_comm point.length 1, show r :: point = [r] ++ point from rfl, split]
  simp only [pow_one, line, Protocol.mle_add, Protocol.mle_smul]

/-- Every packed factor column equals its original source restricted on the sampled high suffix. -/
def TableRestriction (source : Nat → Nat → E) (remaining : Nat) (suffix : List Scalar)
    (table : PackedColumns) : Prop :=
  table.height = 2 ^ remaining ∧
    ∀ i < 2 ^ remaining, ∀ c < table.width,
      (table.getD i.toUSize c.toUSize).toField =
        Protocol.mle suffix.length (fun b => source (i + 2 ^ remaining * b) c)
          (suffix.map BF64.WordExt3.toField)

/-- A newly joined packed table has the original factors and an empty sampled suffix. -/
theorem tableRestriction_initial (source : Nat → Nat → E) (height : Nat) (table : PackedColumns)
    (size : table.height = 2 ^ height)
    (entries : ∀ i < 2 ^ height, ∀ c < table.width,
      (table.getD i.toUSize c.toUSize).toField = source i c) :
    TableRestriction source height [] table := by
  refine ⟨size, ?_⟩
  intro i hi c hc
  simpa only [List.length_nil, List.map_nil, Protocol.GrandProduct.mle_zero,
    Nat.mul_zero, Nat.add_zero] using entries i hi c hc

/-- Natural-coordinate proof statements read exactly the same packed scalar as the native kernel. -/
theorem PackedColumns.getD_nat (table : PackedColumns) (i c : Nat)
    (row : i < table.height) (column : c < table.width) :
    table.getD i.toUSize c.toUSize = (table.toRows[i]!)[c]! := by
  have ib : i.toUSize.toNat = i := USize.toNat_ofNat_of_lt' (by have := table.heightBound; omega)
  have cb : c.toUSize.toNat = c := USize.toNat_ofNat_of_lt' (by have := table.widthBound; omega)
  simpa only [ib, cb] using table.getD_refines i.toUSize c.toUSize
    (by rw [ib]; exact row) (by rw [cb]; exact column)

/-- The production base-row join establishes the packed factor restriction invariant. -/
theorem groupedJoin_restricts (form : Grouped) (rows : Array (Array BF64.Word))
    (height : Nat) (size : rows.size = 2 ^ height) (table : PackedColumns)
    (success : PackedColumns.ofRows form.width (form.join rows) = .ok table) :
    TableRestriction (fun i c => (((form.join rows)[i]!)[c]!).toField) height [] table := by
  have shape : ∀ row ∈ form.join rows, row.size = form.width := by
    intro row member
    simp only [Grouped.join, Array.mem_map] at member
    obtain ⟨original, _, rfl⟩ := member
    exact Array.size_ofFn
  have unpacked := PackedColumns.ofRows_refines form.width (form.join rows) table success shape
  have packedHeight : table.height = 2 ^ height := by
    have sameSize := congrArg Array.size unpacked
    simpa only [PackedColumns.size_toRows, Grouped.join, Array.size_map, size] using sameSize
  apply tableRestriction_initial _ height table packedHeight
  intro i hi c hc
  rw [PackedColumns.getD_nat table i c (by rw [packedHeight]; exact hi) hc, unpacked]

/-- One production packed fold extends the restricted high suffix by its next lower challenge. -/
theorem tableRestriction_bindHigh (source : Nat → Nat → E) (remaining : Nat) (suffix : List Scalar)
    (table : PackedColumns) (restricted : TableRestriction source (remaining + 1) suffix table)
    (r : Scalar) :
    TableRestriction source remaining (r :: suffix) (table.bindHigh (CompStark.Sumcheck.prepare r)) := by
  have half : table.height / 2 = 2 ^ remaining := by rw [restricted.1, pow_succ]; omega
  refine ⟨by simpa only [PackedColumns.bindHigh, PackedColumns.bindHighWith] using half, ?_⟩
  intro i hi c hc
  have ib : i.toUSize.toNat = i := USize.toNat_ofNat_of_lt' (by have := table.heightBound; omega)
  have column : c < table.width := hc
  have cb : c.toUSize.toNat = c := USize.toNat_ofNat_of_lt' (by have := table.widthBound; omega)
  have highBound : i + 2 ^ remaining < 2 ^ (remaining + 1) := by rw [pow_succ]; omega
  have high : i.toUSize + (table.height / 2).toUSize = (i + 2 ^ remaining).toUSize := by
    apply USize.toNat_inj.mp
    rw [table.highIndex i.toUSize (by rw [ib, half]; exact hi), ib, half,
      USize.toNat_ofNat_of_lt' (by have := table.heightBound; rw [restricted.1] at this; omega)]
  rw [PackedColumns.bindHigh_getD table (CompStark.Sumcheck.prepare r) i.toUSize c.toUSize
    (by rw [ib, half]; exact hi) (by rw [cb]; exact column),
    CompStark.Sumcheck.toField_interpolate, high,
    restricted.2 i (by rw [pow_succ]; omega) c column,
    restricted.2 (i + 2 ^ remaining) highBound c column]
  simp only [List.length_cons, List.map_cons]
  rw [show suffix.length + 1 = (suffix.map BF64.WordExt3.toField).length + 1 by
    rw [List.length_map], mle_cons]
  simp only [List.length_map]
  apply congrArg₂ (fun a b : E => (1 - r.toField) * a + r.toField * b)
  · apply congrArg (fun f : Nat → E => Protocol.mle suffix.length f (suffix.map BF64.WordExt3.toField))
    funext b
    congr 1
    rw [pow_succ]
    ring
  · apply congrArg (fun f : Nat → E => Protocol.mle suffix.length f (suffix.map BF64.WordExt3.toField))
    funext b
    congr 1
    rw [pow_succ]
    ring

/-- Every sampled descending challenge preserves the original packed factor source. -/
theorem tableRestriction_folds (source : Nat → Nat → E) (remaining : Nat)
    (suffix challenges : List Scalar) (table : PackedColumns)
    (restricted : TableRestriction source (remaining + challenges.length) suffix table) :
    TableRestriction source remaining (challenges.reverse ++ suffix)
      (challenges.foldl (fun rows r => rows.bindHigh (CompStark.Sumcheck.prepare r)) table) := by
  induction challenges generalizing suffix table with
  | nil => simpa only [List.length_nil, Nat.add_zero, List.reverse_nil, List.nil_append, List.foldl_nil] using restricted
  | cons r rest ih =>
    have first := tableRestriction_bindHigh source (remaining + rest.length) suffix table
      (by simpa only [List.length_cons, Nat.add_assoc] using restricted) r
    have complete := ih (r :: suffix) (table.bindHigh (CompStark.Sumcheck.prepare r)) first
    simpa only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using complete

/-- Terminal packed factors are the full source-column MLEs at the sampled point. -/
theorem tableRestriction_terminal (source : Nat → Nat → E) (suffix : List Scalar)
    (table : PackedColumns) (restricted : TableRestriction source 0 suffix table)
    (c : Nat) (column : c < table.width) :
    (table.getD 0 c.toUSize).toField =
      Protocol.mle suffix.length (fun i => source i c) (suffix.map BF64.WordExt3.toField) := by
  have zeroIndex : (0 : Nat).toUSize = (0 : USize) := by
    apply USize.toNat_inj.mp
    rw [Nat.toUSize_eq, USize.toNat_ofNat_of_lt_32 (by decide)]
    rfl
  simpa only [pow_zero, Nat.one_mul, Nat.zero_add, zeroIndex] using
    restricted.2 0 (by simp only [pow_zero]; omega) c column

/-- Joining the six tables executes the declared join transition at every coordinate. -/
theorem joinTables_coordinates {prog : Semantics.Program} (input : Input prog) (forms : Vector Grouped 6)
    (remaining : Nat) (before after : Vector (Option PackedColumns) 6)
    (success : joinTables input forms remaining before = .ok after) (t : Fin 6) :
    joinTable forms[t] input.rows[t] (input.layout.height t) remaining before[t] = .ok after[t] := by
  have entry := vectorMapM_coordinates id _ after success t
  simpa only [id_eq, Fin.getElem_fin, Vector.getElem_ofFn] using entry

/-- Binding the six tables executes the shared-challenge fold at every coordinate. -/
theorem bindTables_coordinates {prog : Semantics.Program} (input : Input prog) (remaining : Nat)
    (shared : CompStark.Sumcheck.Prepared) (before after : Vector (Option PackedColumns) 6)
    (success : bindTables input remaining shared before = .ok after) (t : Fin 6) :
    bindTable (input.layout.height t) remaining shared before[t] = .ok after[t] := by
  have entry := vectorMapM_coordinates id _ after success t
  simpa only [id_eq, Fin.getElem_fin, Vector.getElem_ofFn] using entry

/-- Inserting the next descending challenge prepends it to every active table's sampled suffix. -/
theorem point_set_extract (point : Array Scalar) (remaining height : Nat) (active : remaining < height)
    (fits : height ≤ point.size) (r : Scalar) :
    ((point.set! remaining r).extract remaining height).toList =
      r :: (point.extract (remaining + 1) height).toList := by
  simp only [Array.toList_extract, Array.toList_set!, List.extract_eq_take_drop,
    List.drop_set, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self]
  rw [List.drop_eq_getElem_cons (by simpa only [Array.length_toList] using lt_of_lt_of_le active fits)]
  have positive : height - remaining = (height - (remaining + 1)) + 1 := by omega
  rw [List.set_cons_zero, positive, List.take_succ_cons]

/-- Successful packing retains its declared compact factor-column width. -/
theorem PackedColumns.ofRows_width (width : Nat) (rows : Array (Array Scalar)) (table : PackedColumns)
    (success : PackedColumns.ofRows width rows = .ok table) : table.width = width := by
  unfold PackedColumns.ofRows at success
  split at success
  · split at success
    · cases success
      rfl
    · cases success
  · cases success

/-- A table's late-join boundary retains waiting state or the exact sampled factor-column suffix. -/
def LateTableRestriction (form : Grouped) (rows : Array (Array BF64.Word))
    (height remaining : Nat) (point : Array Scalar) (state : Option PackedColumns) : Prop :=
  if height ≤ remaining then state = none
  else ∃ table, state = some table ∧ table.width = form.width ∧
    TableRestriction (fun i c => (((form.join rows)[i]!)[c]!).toField) remaining
      (point.extract remaining height).toList table

/-- The real join and shared fold preserve one table's complete late-joining column invariant. -/
theorem lateTable_step (form : Grouped) (rows : Array (Array BF64.Word)) (height remaining : Nat)
    (size : rows.size = 2 ^ height) (point : Array Scalar) (fits : height ≤ point.size) (r : Scalar)
    (before joined after : Option PackedColumns)
    (initial : LateTableRestriction form rows height (remaining + 1) point before)
    (join : joinTable form rows height remaining before = .ok joined)
    (bound : bindTable height remaining (CompStark.Sumcheck.prepare r) joined = .ok after) :
    LateTableRestriction form rows height remaining (point.set! remaining r) after := by
  by_cases active : remaining < height
  · have updated := point_set_extract point remaining height active fits r
    simp only [LateTableRestriction, show ¬ height ≤ remaining by omega, ↓reduceIte]
    by_cases joins : height ≤ remaining + 1
    · have heightEq : height = remaining + 1 := by omega
      have empty : before = none := by
        simpa only [LateTableRestriction, joins, ↓reduceIte] using initial
      simp only [joinTable, active, ↓reduceIte, empty] at join
      cases packed : PackedColumns.ofRows form.width (form.join rows) with
      | error e =>
        simp only [packed, bind, Except.bind] at join
        cases join
      | ok table =>
        simp only [packed, bind, Except.bind, pure, Except.pure] at join
        cases join
        simp only [bindTable, active, ↓reduceIte, pure, Except.pure] at bound
        cases bound
        refine ⟨table.bindHigh (CompStark.Sumcheck.prepare r), rfl,
          PackedColumns.ofRows_width form.width (form.join rows) table packed, ?_⟩
        have initial := groupedJoin_restricts form rows height size table packed
        have same : point.extract (remaining + 1) height = #[] := by
          apply Array.extract_eq_empty_iff.mpr
          omega
        rw [updated, same, Array.toList_empty]
        have first := tableRestriction_bindHigh _ remaining [] table
          (by simpa only [heightEq] using initial) r
        exact first
    · obtain ⟨table, empty, width, restricted⟩ :=
        (show ∃ table, before = some table ∧ table.width = form.width ∧
          TableRestriction (fun i c => (((form.join rows)[i]!)[c]!).toField) (remaining + 1)
            (point.extract (remaining + 1) height).toList table from
          by simpa only [LateTableRestriction, joins, ↓reduceIte] using initial)
      simp only [joinTable, active, ↓reduceIte, empty, pure, Except.pure] at join
      cases join
      simp only [bindTable, active, ↓reduceIte, pure, Except.pure] at bound
      cases bound
      refine ⟨table.bindHigh (CompStark.Sumcheck.prepare r), rfl, width, ?_⟩
      rw [updated]
      exact tableRestriction_bindHigh _ remaining _ table restricted r
  · have waiting : height ≤ remaining := by omega
    have empty : before = none := by
      simpa only [LateTableRestriction, show height ≤ remaining + 1 by omega, ↓reduceIte] using initial
    simp only [joinTable, active, ↓reduceIte, pure, Except.pure] at join
    cases join
    simp only [bindTable, active, ↓reduceIte, pure, Except.pure] at bound
    cases bound
    simp only [LateTableRestriction, waiting, ↓reduceIte, empty]

/-- Every table slot carries its source restriction at a shared descending round boundary. -/
def TableRoundState.Restricts {prog : Semantics.Program} (input : Input prog) (forms : Vector Grouped 6)
    (remaining : Nat) (state : TableRoundState) : Prop :=
  ∀ t : Fin 6, LateTableRestriction forms[t] input.rows[t] (input.layout.height t)
    remaining state.point state.tables[t]

/-- One successful executable round preserves every late-joining packed source column. -/
theorem tableRoundStep_restricts {prog : Semantics.Program} (input : Input prog) (bus : Result)
    (forms : Vector Grouped 6) (sigmas : Vector Scalar 6) (remaining : Nat)
    (state result : TableRoundState)
    (sizes : ∀ t : Fin 6, input.rows[t].size = 2 ^ input.layout.height t)
    (fits : ∀ t : Fin 6, input.layout.height t ≤ state.point.size)
    (initial : state.Restricts input forms (remaining + 1))
    (success : tableRoundStep input bus forms sigmas remaining state = .ok result) :
    (∀ t : Fin 6, input.layout.height t ≤ result.point.size) ∧ result.Restricts input forms remaining := by
  simp only [tableRoundStep, bind, Except.bind, pure, Except.pure] at success
  split at success
  · cases success
  · rename_i equality packed
    split at success
    · cases success
    · rename_i joined join
      split at success
      · cases success
      · rename_i coefficients messages
        split at success
        · cases success
        · rename_i tables bound
          cases success
          refine ⟨?_, ?_⟩
          · intro t
            simpa only [Array.size_set!] using fits t
          · intro t
            exact lateTable_step forms[t] input.rows[t] (input.layout.height t) remaining
              (sizes t) state.point (fits t) _ state.tables[t] joined[t] tables[t] (initial t)
              (joinTables_coordinates input forms remaining state.tables joined join t)
              (bindTables_coordinates input remaining _ joined tables bound t)

/-- The entire executable descending schedule preserves the six late-joining source interpretations. -/
theorem tableRounds_restricts {prog : Semantics.Program} (input : Input prog) (bus : Result)
    (forms : Vector Grouped 6) (sigmas : Vector Scalar 6) (count : Nat)
    (state result : TableRoundState)
    (sizes : ∀ t : Fin 6, input.rows[t].size = 2 ^ input.layout.height t)
    (fits : ∀ t : Fin 6, input.layout.height t ≤ state.point.size)
    (initial : state.Restricts input forms count)
    (success : tableRounds input bus forms sigmas count state = .ok result) :
    (∀ t : Fin 6, input.layout.height t ≤ result.point.size) ∧ result.Restricts input forms 0 := by
  induction count generalizing state with
  | zero =>
    simp only [tableRounds] at success
    cases success
    exact ⟨fits, initial⟩
  | succ count ih =>
    simp only [tableRounds] at success
    cases first : tableRoundStep input bus forms sigmas count state with
    | error e =>
      simp only [first, bind, Except.bind] at success
      cases success
    | ok next =>
      simp only [first, bind, Except.bind] at success
      obtain ⟨bounded, restricted⟩ := tableRoundStep_restricts input bus forms sigmas count state next
        sizes fits initial first
      exact ih next bounded restricted success

/-- The production initial state leaves every table waiting before the first descending coordinate. -/
theorem tableInitial_restricts {prog : Semantics.Program} (input : Input prog) (forms : Vector Grouped 6)
    (sigmas : Vector Scalar 6) (count : Nat) (bounded : ∀ t : Fin 6, input.layout.height t ≤ count)
    (writer : Writer) :
    (TableRoundState.mk (Vector.replicate 6 none) (Vector.replicate 6 one) (Array.replicate count zero)
      (sum sigmas.toArray) one writer).Restricts input forms count := by
  intro t
  simp only [LateTableRestriction, bounded t, ↓reduceIte, Fin.getElem_fin, Vector.getElem_replicate]

/-- Starting from the actual prover state, every positive-height table ends at its true factor-column MLEs. -/
theorem tableRounds_complete_columns {prog : Semantics.Program} (input : Input prog) (bus : Result)
    (forms : Vector Grouped 6) (sigmas : Vector Scalar 6) (count : Nat) (writer : Writer)
    (result : TableRoundState)
    (sizes : ∀ t : Fin 6, input.rows[t].size = 2 ^ input.layout.height t)
    (bounded : ∀ t : Fin 6, input.layout.height t ≤ count)
    (success : tableRounds input bus forms sigmas count
      ⟨Vector.replicate 6 none, Vector.replicate 6 one, Array.replicate count zero,
        sum sigmas.toArray, one, writer⟩ = .ok result) :
    ∀ t : Fin 6, 0 < input.layout.height t →
      ∃ table, result.tables[t] = some table ∧ table.width = (forms[t]).width ∧
        ∀ c < table.width, (table.getD 0 c.toUSize).toField =
          Protocol.mle (input.layout.height t) (fun i => ((((forms[t]).join input.rows[t])[i]!)[c]!).toField)
            (((result.point.extract 0 (input.layout.height t)).toList).map BF64.WordExt3.toField) := by
  obtain ⟨fits, restricted⟩ := tableRounds_restricts input bus forms sigmas count _ result sizes
    (fun t => by simpa only [Array.size_replicate] using bounded t)
    (tableInitial_restricts input forms sigmas count bounded writer) success
  intro t positive
  obtain ⟨table, same, width, terminal⟩ :=
    (show ∃ table, result.tables[t] = some table ∧ table.width = (forms[t]).width ∧
      TableRestriction (fun i c => ((((forms[t]).join input.rows[t])[i]!)[c]!).toField) 0
        (result.point.extract 0 (input.layout.height t)).toList table from
      by simpa only [TableRoundState.Restricts, LateTableRestriction,
        show ¬ input.layout.height t ≤ 0 by omega, ↓reduceIte] using restricted t)
  refine ⟨table, same, width, ?_⟩
  intro c column
  have evaluated := tableRestriction_terminal _ _ table terminal c column
  simpa only [Array.length_toList, Array.size_extract, Nat.min_eq_left (fits t), Nat.sub_zero] using evaluated

/-- Characteristic-two equality weights are the sum of one and their two coordinates. -/
theorem eqFactor_word (z r : Scalar) : eqFactor z.toField r.toField = 1 + z.toField + r.toField := by
  simp only [eqFactor, CharTwo.sub_eq_add]
  ring_nf
  simp only [CharTwo.ofNat_eq_mod (R := E)]
  norm_num

/-- A processed high suffix contributes equality factors below the table height and challenges above it. -/
def suffixWeight (height remaining : Nat) (recycled point : Array Scalar) : E :=
  ((List.range' remaining (point.size - remaining)).map fun k =>
    if k < height then eqFactor recycled[k]!.toField point[k]!.toField else point[k]!.toField).prod

/-- Updating the next descending coordinate extends its exact processed-suffix weight. -/
theorem suffixWeight_step (height remaining : Nat) (recycled point : Array Scalar) (r : Scalar)
    (index : remaining < point.size) :
    suffixWeight height remaining recycled (point.set! remaining r) =
      (if remaining < height then eqFactor recycled[remaining]!.toField r.toField else r.toField) *
        suffixWeight height (remaining + 1) recycled point := by
  simp only [suffixWeight, Array.size_set!]
  have length : point.size - remaining = (point.size - (remaining + 1)) + 1 := by omega
  rw [length, List.range'_succ, List.map_cons, List.prod_cons, Array.getElem!_set!_self point remaining r index]
  apply congrArg (fun tail : E => (if remaining < height then
    eqFactor recycled[remaining]!.toField r.toField else r.toField) * tail)
  apply congrArg List.prod
  apply List.map_congr_left
  intro k member
  have bound := List.mem_range'.mp member
  rw [Array.getElem!_set!_ne point remaining k r (by omega)]

/-- Native table weights and waiting-table debt carry the exact processed high suffix. -/
def TableRoundState.WeightsCorrect {prog : Semantics.Program} (input : Input prog) (bus : Result)
    (remaining : Nat) (state : TableRoundState) : Prop :=
  (∀ t : Fin 6, state.weights[t].toField =
    suffixWeight (input.layout.height t) remaining bus.gkr.point state.point) ∧
    state.waitingWeight.toField = suffixWeight 0 remaining bus.gkr.point state.point

/-- One successful executable table round extends both active and waiting weight invariants. -/
theorem tableRoundStep_weights {prog : Semantics.Program} (input : Input prog) (bus : Result)
    (forms : Vector Grouped 6) (sigmas : Vector Scalar 6) (remaining : Nat)
    (state result : TableRoundState) (index : remaining < state.point.size)
    (initial : state.WeightsCorrect input bus (remaining + 1))
    (success : tableRoundStep input bus forms sigmas remaining state = .ok result) :
    result.point.size = state.point.size ∧ result.WeightsCorrect input bus remaining := by
  simp only [tableRoundStep, bind, Except.bind, pure, Except.pure] at success
  split at success
  · cases success
  · rename_i equality packed
    split at success
    · cases success
    · rename_i joined join
      split at success
      · cases success
      · rename_i coefficients messages
        split at success
        · cases success
        · rename_i tables bound
          cases success
          refine ⟨by simp only [Array.size_set!], ?_⟩
          refine ⟨?_, ?_⟩
          · intro t
            simp only [Fin.getElem_fin, Vector.getElem_ofFn, mul_toField]
            have old := initial.1 t
            simp only [Fin.getElem_fin] at old
            rw [old, suffixWeight_step _ remaining _ state.point _ index]
            split_ifs
            · simp only [add_toField, one_toField, eqFactor_word]
              exact mul_comm _ _
            · exact mul_comm _ _
          · rw [mul_toField, initial.2, suffixWeight_step 0 remaining _ state.point _ index]
            simp only [Nat.not_lt_zero, ↓reduceIte]
            exact mul_comm _ _

/-- The whole executable descending schedule preserves every active and waiting scalar weight. -/
theorem tableRounds_weights {prog : Semantics.Program} (input : Input prog) (bus : Result)
    (forms : Vector Grouped 6) (sigmas : Vector Scalar 6) (count : Nat)
    (state result : TableRoundState) (countBound : count ≤ state.point.size)
    (initial : state.WeightsCorrect input bus count)
    (success : tableRounds input bus forms sigmas count state = .ok result) :
    result.point.size = state.point.size ∧ result.WeightsCorrect input bus 0 := by
  induction count generalizing state with
  | zero =>
    simp only [tableRounds] at success
    cases success
    exact ⟨rfl, initial⟩
  | succ count ih =>
    simp only [tableRounds] at success
    cases first : tableRoundStep input bus forms sigmas count state with
    | error e =>
      simp only [first, bind, Except.bind] at success
      cases success
    | ok next =>
      simp only [first, bind, Except.bind] at success
      obtain ⟨length, weighted⟩ := tableRoundStep_weights input bus forms sigmas count state next
        (by omega) initial first
      obtain ⟨finalLength, finalWeights⟩ := ih next (by omega) weighted success
      exact ⟨finalLength.trans length, finalWeights⟩

/-- The production initial weights are the empty processed-suffix products. -/
theorem tableInitial_weights {prog : Semantics.Program} (input : Input prog) (bus : Result)
    (sigmas : Vector Scalar 6) (count : Nat) (writer : Writer) :
    (TableRoundState.mk (Vector.replicate 6 none) (Vector.replicate 6 one) (Array.replicate count zero)
      (sum sigmas.toArray) one writer).WeightsCorrect input bus count := by
  constructor
  · intro t
    simp only [Fin.getElem_fin, Vector.getElem_replicate, one_toField, suffixWeight,
      Array.size_replicate, Nat.sub_self, List.range'_zero, List.map_nil, List.prod_nil]
  · simp only [one_toField, suffixWeight, Array.size_replicate, Nat.sub_self,
      List.range'_zero, List.map_nil, List.prod_nil]

/-- The actual prover schedule ends with exact terminal table weights and an unchanged point dimension. -/
theorem tableRounds_complete_weights {prog : Semantics.Program} (input : Input prog) (bus : Result)
    (forms : Vector Grouped 6) (sigmas : Vector Scalar 6) (count : Nat) (writer : Writer)
    (result : TableRoundState)
    (success : tableRounds input bus forms sigmas count
      ⟨Vector.replicate 6 none, Vector.replicate 6 one, Array.replicate count zero,
        sum sigmas.toArray, one, writer⟩ = .ok result) :
    result.point.size = count ∧ result.WeightsCorrect input bus 0 := by
  have complete := tableRounds_weights input bus forms sigmas count _ result
    (by simp only [Array.size_replicate, le_refl])
    (tableInitial_weights input bus sigmas count writer) success
  simpa only [Array.size_replicate] using complete

end
end LeanVmSecurity.Prover.Bus
