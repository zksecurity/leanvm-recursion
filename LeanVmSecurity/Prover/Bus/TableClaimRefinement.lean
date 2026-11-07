/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.TableAggregateRefinement

/-! Boolean-cube claims for the descending late-join table schedule. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- Equality-weighted compact row values on a complete Boolean cube. -/
def tableRowCube (form : Grouped) (rows : Array (Array Scalar)) (equality : Array Scalar) : E :=
  ((List.range rows.size).map fun i => equality[i]!.toField *
    compactValue form.groups.size (fun c => (rows[i]!)[c]!.toField)).sum

/-- A new high equality coordinate splits its Boolean cube into the two weighted row halves. -/
theorem equalityTable_split_sum (point : Array Scalar) (z : Scalar) (f : Nat → E) :
    ((List.range (2 * 2 ^ point.size)).map fun i => (equalityTable (point.push z))[i]!.toField * f i).sum =
      (1 + z.toField) * ((List.range (2 ^ point.size)).map fun i => (equalityTable point)[i]!.toField * f i).sum +
        z.toField * ((List.range (2 ^ point.size)).map fun i => (equalityTable point)[i]!.toField * f (i + 2 ^ point.size)).sum := by
  have hn := equalityTable_size point
  rw [show 2 * 2 ^ point.size = 2 ^ point.size + 2 ^ point.size by omega,
    List.range_add, List.map_append, List.sum_append]
  simp only [List.map_map, Function.comp_def]
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
  apply congrArg₂ (· + ·)
  · apply congrArg List.sum
    apply List.map_congr_left
    intro i member
    have hi : i < (equalityTable point).size := by
      rw [equalityTable_size]
      exact List.mem_range.mp member
    rw [equalityTable_push, getElem!_pos _ i (by simp only [Array.size_append, Array.size_map]; omega)]
    simp only [Array.getElem_append, Array.size_map, hi, ↓reduceDIte, Array.getElem_map,
      mul_toField, add_toField, one_toField, getElem!_pos (equalityTable point) i hi]
    ring
  · apply congrArg List.sum
    apply List.map_congr_left
    intro i member
    have hi : i < (equalityTable point).size := by
      rw [equalityTable_size]
      exact List.mem_range.mp member
    have high : ¬ 2 ^ point.size + i < 2 ^ point.size := by omega
    rw [equalityTable_push, getElem!_pos _ (2 ^ point.size + i)
      (by simp only [Array.size_append, Array.size_map, equalityTable_size]; omega)]
    simp only [Array.getElem_append, Array.size_map, high, ↓reduceDIte, Array.getElem_map,
      equalityTable_size, Nat.add_sub_cancel_left, mul_toField, getElem!_pos (equalityTable point) i hi]
    simp only [Nat.add_comm (2 ^ point.size) i]
    ring

/-- A packed descending fold evaluates each retained column on its endpoint line. -/
theorem PackedColumns.bindHigh_value (table : PackedColumns) (r : Scalar) (i c : Nat)
    (row : i < table.height / 2) (column : c < table.width) :
    (((table.bindHigh (CompStark.Sumcheck.prepare r)).toRows[i]!)[c]!).toField =
      (interpolate (table.toRows[i]!)[c]! (table.toRows[i + table.height / 2]!)[c]! r).toField := by
  have ib : i.toUSize.toNat = i := USize.toNat_ofNat_of_lt' (by have := table.heightBound; omega)
  have cb : c.toUSize.toNat = c := USize.toNat_ofNat_of_lt' (by have := table.widthBound; omega)
  have high : i.toUSize + (table.height / 2).toUSize = (i + table.height / 2).toUSize := by
    apply USize.toNat_inj.mp
    rw [table.highIndex i.toUSize (by rw [ib]; exact row), ib,
      USize.toNat_ofNat_of_lt' (by have := table.heightBound; omega)]
  rw [← PackedColumns.getD_nat (table.bindHigh (CompStark.Sumcheck.prepare r)) i c row column,
    PackedColumns.bindHigh_getD table (CompStark.Sumcheck.prepare r) i.toUSize c.toUSize
      (by rw [ib]; exact row) (by rw [cb]; exact column), high,
    PackedColumns.getD_nat table i c (by omega) column,
    PackedColumns.getD_nat table (i + table.height / 2) c (by omega) column,
    CompStark.Sumcheck.toField_interpolate, interpolate_toField]

/-- Folding a packed table makes its complete next Boolean claim the current quadratic evaluated at the challenge. -/
theorem tableRowCube_bindHigh (table : PackedColumns) (form : Grouped)
    (width : form.width ≤ table.width) (equality : ScalarBuffer)
    (enough : table.height / 2 ≤ equality.length) (r : Scalar) :
    let p := table.round form.groups.size.toUSize equality
    tableRowCube form (table.bindHigh (CompStark.Sumcheck.prepare r)).toRows equality.toArray =
      p[0].toField + p[1].toField * r.toField + p[2].toField * r.toField ^ 2 := by
  dsimp only
  rw [PackedColumns.round_refines table form width equality enough, Grouped.round_evaluate]
  simp only [tableRowCube, PackedColumns.size_toRows, PackedColumns.bindHigh, PackedColumns.bindHighWith]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i member
  have row : i < table.height / 2 := List.mem_range.mp member
  apply congrArg (fun v : E => equality.toArray[i]!.toField * v)
  apply compactValue_congr form
  intro c column
  exact table.bindHigh_value r i c row (by omega)

/-- The complete current Boolean claim determines the omitted endpoint of its quadratic cofactor. -/
theorem tableRowCube_round (table : PackedColumns) (form : Grouped)
    (width : form.width ≤ table.width) (point : Array Scalar) (z : Scalar)
    (height : table.height = 2 ^ (point.size + 1)) (equality : ScalarBuffer)
    (packed : equality.toArray = equalityTable point) :
    let p := table.round form.groups.size.toUSize equality
    tableRowCube form table.toRows (equalityTable (point.push z)) =
      p[0].toField + z.toField * (p[1].toField + p[2].toField) := by
  have half : table.height / 2 = 2 ^ point.size := by rw [height, pow_succ]; omega
  have enough : table.height / 2 ≤ equality.length := by
    have size := congrArg Array.size packed
    rw [ScalarBuffer.size_toArray, equalityTable_size] at size
    omega
  have same := PackedColumns.round_refines table form width equality enough
  have low := Grouped.round_evaluate form table.toRows equality.toArray zero
  have high := Grouped.round_evaluate form table.toRows equality.toArray one
  rw [← same] at low high
  simp only [PackedColumns.size_toRows, half, packed, interpolate_toField, zero_toField,
    zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, sub_zero, one_mul, add_zero] at low
  simp only [PackedColumns.size_toRows, half, packed, interpolate_toField, one_toField,
    one_pow, mul_one, one_mul, sub_self, zero_mul, zero_add] at high
  dsimp only
  rw [tableRowCube, PackedColumns.size_toRows, height, pow_succ', equalityTable_split_sum]
  rw [← low, ← high]
  ring_nf
  simp only [CharTwo.two_eq_zero, mul_zero, zero_add]

/-- Tables below the remaining dimension carry only the common unused-coordinate monomial. -/
theorem suffixWeight_waiting (height remaining : Nat) (recycled point : Array Scalar)
    (waiting : height ≤ remaining) :
    suffixWeight height remaining recycled point = suffixWeight 0 remaining recycled point := by
  unfold suffixWeight
  apply congrArg List.prod
  apply List.map_congr_left
  intro k member
  have bound := List.mem_range'.mp member
  simp only [show ¬ k < height by omega, Nat.not_lt_zero, ↓reduceIte]

/-- Every waiting table has exactly the scalar multiplier used for the shared waiting debt. -/
theorem TableRoundState.waiting_weight {prog : Semantics.Program} (input : Input prog) (bus : Result)
    (remaining : Nat) (state : TableRoundState) (correct : state.WeightsCorrect input bus remaining)
    (t : Fin 6) (waiting : input.layout.height t ≤ remaining) :
    state.weights[t].toField = state.waitingWeight.toField := by
  rw [correct.1 t, correct.2, suffixWeight_waiting _ remaining _ _ waiting]

/-- Native ordered scalar sums agree with the field's finite sum. -/
theorem sum_toField (values : Array Scalar) :
    (sum values).toField = (values.toList.map BF64.WordExt3.toField).sum := by
  have h := Array.foldl_hom BF64.WordExt3.toField (xs := values) (init := zero)
    (g₁ := add) (g₂ := fun a b => a + b.toField) (fun a b => (add_toField a b).symm)
  simpa only [sum, zero_toField, ← Array.foldl_toList, List.sum_eq_foldl, List.foldl_map] using h.symm

/-- The remaining scalar claim is a sum of active Boolean cubes and the original waiting sigmas. -/
def TableRoundState.claimValue {prog : Semantics.Program} (input : Input prog) (bus : Result)
    (forms : Vector Grouped 6) (sigmas : Vector Scalar 6) (remaining : Nat) (state : TableRoundState) : E :=
  ((List.finRange 6).map fun t =>
    if remaining < input.layout.height t then
      match state.tables[t] with
      | none => 0
      | some table => state.weights[t].toField * tableRowCube forms[t] table.toRows
          (equalityTable (bus.gkr.point.extract 0 remaining))
    else state.waitingWeight.toField * sigmas[t].toField).sum

/-- The running scalar equals the current six-table Boolean-cube claim. -/
def TableRoundState.ClaimCorrect {prog : Semantics.Program} (input : Input prog) (bus : Result)
    (forms : Vector Grouped 6) (sigmas : Vector Scalar 6) (remaining : Nat) (state : TableRoundState) : Prop :=
  state.claim.toField = state.claimValue input bus forms sigmas remaining

/-- The actual initial scalar and waiting debts satisfy the aggregate claim equation. -/
theorem tableInitial_claim {prog : Semantics.Program} (input : Input prog) (bus : Result)
    (forms : Vector Grouped 6) (sigmas : Vector Scalar 6) (count : Nat)
    (bounded : ∀ t : Fin 6, input.layout.height t ≤ count) (writer : Writer) :
    (TableRoundState.mk (Vector.replicate 6 none) (Vector.replicate 6 one) (Array.replicate count zero)
      (sum sigmas.toArray) one writer).ClaimCorrect input bus forms sigmas count := by
  unfold TableRoundState.ClaimCorrect TableRoundState.claimValue
  rw [sum_toField]
  simp only [one_toField, one_mul]
  have he : (sigmas.toArray.toList.map BF64.WordExt3.toField) =
      (List.finRange 6).map (fun t => sigmas[t].toField) := by
    apply List.ext_getElem
    · simp only [List.length_map, Array.length_toList, Vector.size_toArray, List.length_finRange]
    · intro i hi hj
      have bound : i < 6 := by simpa only [List.length_map, List.length_finRange] using hj
      simp only [List.getElem_map, Array.getElem_toList, List.getElem_finRange]
      rfl
  rw [he]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  simp only [show ¬ count < input.layout.height t by have := bounded t; omega, ↓reduceIte]

/-- The scalar claim immediately after late joins, before sampling the next high coordinate. -/
def tableJoinedClaim {prog : Semantics.Program} (input : Input prog) (bus : Result)
    (forms : Vector Grouped 6) (sigmas : Vector Scalar 6) (remaining : Nat)
    (tables : Vector (Option PackedColumns) 6) (weights : Vector Scalar 6) (waitingWeight : Scalar) : E :=
  ((List.finRange 6).map fun t =>
    if remaining < input.layout.height t then
      match tables[t] with
      | none => 0
      | some table => weights[t].toField * tableRowCube forms[t] table.toRows
          (equalityTable (bus.gkr.point.extract 0 (remaining + 1)))
    else waitingWeight.toField * sigmas[t].toField).sum

/-- Original table cubes discharge every newly joining table's private sigma debt. -/
def TableSigmasCorrect {prog : Semantics.Program} (input : Input prog) (bus : Result)
    (forms : Vector Grouped 6) (sigmas : Vector Scalar 6) : Prop :=
  ∀ t : Fin 6, sigmas[t].toField = tableRowCube forms[t] ((forms[t]).join input.rows[t])
    (equalityTable (bus.gkr.point.extract 0 (input.layout.height t)))

/-- Joining each table at its first active coordinate preserves the complete aggregate scalar claim. -/
theorem joinTables_claim {prog : Semantics.Program} (input : Input prog) (bus : Result)
    (forms : Vector Grouped 6) (sigmas : Vector Scalar 6) (remaining : Nat)
    (state : TableRoundState) (joined : Vector (Option PackedColumns) 6)
    (restricted : state.Restricts input forms (remaining + 1))
    (weights : state.WeightsCorrect input bus (remaining + 1))
    (sigmasCorrect : TableSigmasCorrect input bus forms sigmas)
    (current : state.ClaimCorrect input bus forms sigmas (remaining + 1))
    (success : joinTables input forms remaining state.tables = .ok joined) :
    state.claim.toField = tableJoinedClaim input bus forms sigmas remaining joined state.weights state.waitingWeight := by
  rw [current]
  unfold TableRoundState.claimValue tableJoinedClaim
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  have joinedAt := joinTables_coordinates input forms remaining state.tables joined success t
  by_cases active : remaining < input.layout.height t
  · by_cases oldActive : remaining + 1 < input.layout.height t
    · obtain ⟨table, before, _, _⟩ :=
        (show ∃ table, state.tables[t] = some table ∧ table.width = (forms[t]).width ∧
          TableRestriction (fun i c => ((((forms[t]).join input.rows[t])[i]!)[c]!).toField)
            (remaining + 1) (state.point.extract (remaining + 1) (input.layout.height t)).toList table from by
          simpa only [TableRoundState.Restricts, LateTableRestriction,
            show ¬ input.layout.height t ≤ remaining + 1 by omega, ↓reduceIte] using restricted t)
      simp only [joinTable, active, ↓reduceIte, before, pure, Except.pure] at joinedAt
      have after : joined[t] = some table := (Except.ok.inj joinedAt).symm
      simp only [oldActive, active, ↓reduceIte, before, after]
    · have height : input.layout.height t = remaining + 1 := by omega
      have before : state.tables[t] = none := by
        simpa only [TableRoundState.Restricts, LateTableRestriction, height, le_refl, ↓reduceIte] using restricted t
      simp only [joinTable, active, ↓reduceIte, before] at joinedAt
      cases packed : PackedColumns.ofRows (forms[t]).width ((forms[t]).join input.rows[t]) with
      | error e => simp only [packed, bind, Except.bind] at joinedAt; cases joinedAt
      | ok table =>
        simp only [packed, bind, Except.bind, pure, Except.pure] at joinedAt
        have after : joined[t] = some table := (Except.ok.inj joinedAt).symm
        have rows : table.toRows = (forms[t]).join input.rows[t] :=
          PackedColumns.ofRows_refines _ _ table packed (by
            intro row member
            simp only [Grouped.join, Array.mem_map] at member
            obtain ⟨original, _, rfl⟩ := member
            exact Array.size_ofFn)
        simp only [oldActive, active, ↓reduceIte, after]
        rw [TableRoundState.waiting_weight input bus (remaining + 1) state weights t (by omega),
          rows, sigmasCorrect t, height]
  · simp only [active, show ¬ remaining + 1 < input.layout.height t by omega, ↓reduceIte]

/-- Extending a bounded prefix appends its next coordinate. -/
theorem extract_prefix_succ (point : Array Scalar) (remaining : Nat) (bound : remaining < point.size) :
    point.extract 0 (remaining + 1) = (point.extract 0 remaining).push point[remaining]! := by
  have lowSize : (point.extract 0 remaining).size = remaining := by
    simp only [Array.size_extract, Nat.min_eq_left (by omega : remaining ≤ point.size), Nat.sub_zero]
  apply Array.ext
  · simp only [Array.size_extract, Array.size_push, lowSize, Nat.sub_zero,
      Nat.min_eq_left (by omega : remaining + 1 ≤ point.size)]
  · intro i hi hj
    rw [Array.getElem_extract, Array.getElem_push]
    by_cases low : i < remaining
    · simp only [lowSize, low, ↓reduceDIte, Array.getElem_extract, Nat.zero_add]
    · have last : i = remaining := by rw [Array.size_push, lowSize] at hj; omega
      subst i
      simp only [lowSize, Nat.lt_irrefl, ↓reduceDIte, Nat.zero_add,
        getElem!_pos point remaining bound]

/-- Every active table after the real joins has the exact current cube dimensions. -/
theorem joinTables_shape {prog : Semantics.Program} (input : Input prog) (forms : Vector Grouped 6)
    (remaining : Nat) (state : TableRoundState) (joined : Vector (Option PackedColumns) 6)
    (sizes : ∀ t : Fin 6, input.rows[t].size = 2 ^ input.layout.height t)
    (restricted : state.Restricts input forms (remaining + 1))
    (success : joinTables input forms remaining state.tables = .ok joined) :
    ∀ t : Fin 6, remaining < input.layout.height t →
      ∃ table, joined[t] = some table ∧ (forms[t]).width = table.width ∧ table.height = 2 ^ (remaining + 1) := by
  intro t active
  have joinedAt := joinTables_coordinates input forms remaining state.tables joined success t
  by_cases oldActive : remaining + 1 < input.layout.height t
  · obtain ⟨table, before, width, original⟩ :=
      (show ∃ table, state.tables[t] = some table ∧ table.width = (forms[t]).width ∧
        TableRestriction (fun i c => ((((forms[t]).join input.rows[t])[i]!)[c]!).toField)
          (remaining + 1) (state.point.extract (remaining + 1) (input.layout.height t)).toList table from by
        simpa only [TableRoundState.Restricts, LateTableRestriction,
          show ¬ input.layout.height t ≤ remaining + 1 by omega, ↓reduceIte] using restricted t)
    simp only [joinTable, active, ↓reduceIte, before, pure, Except.pure] at joinedAt
    exact ⟨table, (Except.ok.inj joinedAt).symm, width.symm, original.1⟩
  · have height : input.layout.height t = remaining + 1 := by omega
    have before : state.tables[t] = none := by
      simpa only [TableRoundState.Restricts, LateTableRestriction, height, le_refl, ↓reduceIte] using restricted t
    simp only [joinTable, active, ↓reduceIte, before] at joinedAt
    cases packed : PackedColumns.ofRows (forms[t]).width ((forms[t]).join input.rows[t]) with
    | error e => simp only [packed, bind, Except.bind] at joinedAt; cases joinedAt
    | ok table =>
      simp only [packed, bind, Except.bind, pure, Except.pure] at joinedAt
      refine ⟨table, (Except.ok.inj joinedAt).symm, (PackedColumns.ofRows_width _ _ table packed).symm, ?_⟩
      have shape := (groupedJoin_restricts forms[t] input.rows[t] (input.layout.height t) (sizes t) table packed).1
      simpa only [height] using shape

/-- The joined Boolean cubes give the exact aggregate quadratic claim plus the waiting-table debt. -/
theorem tableJoinedClaim_coefficients {prog : Semantics.Program} (input : Input prog) (bus : Result)
    (forms : Vector Grouped 6) (sigmas : Vector Scalar 6) (remaining : Nat)
    (tables : Vector (Option PackedColumns) 6) (weights : Vector Scalar 6) (waitingWeight : Scalar)
    (equality : ScalarBuffer) (packed : equality.toArray = equalityTable (bus.gkr.point.extract 0 remaining))
    (bound : remaining < bus.gkr.point.size)
    (shapes : ∀ t : Fin 6, remaining < input.layout.height t →
      ∃ table, tables[t] = some table ∧ (forms[t]).width = table.width ∧ table.height = 2 ^ (remaining + 1)) :
    let q := tableQuadraticCoefficients input forms remaining tables weights equality
    tableJoinedClaim input bus forms sigmas remaining tables weights waitingWeight =
      q 0 + bus.gkr.point[remaining]!.toField * (q 1 + q 2) +
        waitingWeight.toField * ((List.finRange 6).map fun t =>
          if input.layout.height t ≤ remaining then sigmas[t].toField else 0).sum := by
  have prefixSize : (bus.gkr.point.extract 0 remaining).size = remaining := by
    simp only [Array.size_extract, Nat.min_eq_left (by omega : remaining ≤ bus.gkr.point.size), Nat.sub_zero]
  unfold tableJoinedClaim
  rw [extract_prefix_succ _ remaining bound]
  have each (t : Fin 6) :
      (if remaining < input.layout.height t then
        match tables[t] with
        | none => 0
        | some table => weights[t].toField * tableRowCube forms[t] table.toRows
            (equalityTable ((bus.gkr.point.extract 0 remaining).push bus.gkr.point[remaining]!))
      else waitingWeight.toField * sigmas[t].toField) =
        tableQuadraticContribution input forms remaining tables weights equality 0 t +
          bus.gkr.point[remaining]!.toField *
            (tableQuadraticContribution input forms remaining tables weights equality 1 t +
              tableQuadraticContribution input forms remaining tables weights equality 2 t) +
          waitingWeight.toField * (if input.layout.height t ≤ remaining then sigmas[t].toField else 0) := by
    by_cases active : remaining < input.layout.height t
    · obtain ⟨table, same, width, height⟩ := shapes t active
      simp only [active, ↓reduceIte, same, tableQuadraticContribution,
        show ¬ input.layout.height t ≤ remaining by omega, mul_zero, add_zero]
      rw [tableRowCube_round table forms[t] width.le (bus.gkr.point.extract 0 remaining)
        bus.gkr.point[remaining]! (by simpa only [prefixSize] using height) equality packed]
      simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_one, Fin.val_two]
      ring
    · simp only [active, ↓reduceIte, tableQuadraticContribution,
        show input.layout.height t ≤ remaining by omega, zero_add, add_zero, mul_zero]
  simp_rw [each]
  simp only [List.sum_map_add, List.sum_map_mul_left, tableQuadraticCoefficients]


/-- The executable waiting-sigma fold is the sum of exactly the tables below the active height. -/
theorem waitingSigmas_toField {prog : Semantics.Program} (input : Input prog)
    (sigmas : Vector Scalar 6) (remaining : Nat) (indices : List (Fin 6)) (initial : Scalar) :
    (indices.foldl (fun acc t => if input.layout.height t ≤ remaining then add acc sigmas[t] else acc) initial).toField =
      initial.toField + (indices.map fun t => if input.layout.height t ≤ remaining then sigmas[t].toField else 0).sum := by
  induction indices generalizing initial with
  | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
  | cons t rest ih =>
    rw [List.foldl_cons, List.map_cons, List.sum_cons]
    by_cases waiting : input.layout.height t ≤ remaining
    · simp only [waiting, ↓reduceIte, ih, add_toField, add_assoc]
    · simp only [waiting, ↓reduceIte, ih, zero_add]

/-- Binding the six table cubes updates their aggregate by the shared equality factor and waiting monomial. -/
theorem bindTables_claimValue {prog : Semantics.Program} (input : Input prog) (bus : Result)
    (forms : Vector Grouped 6) (sigmas : Vector Scalar 6) (remaining : Nat)
    (before after : Vector (Option PackedColumns) 6) (weights : Vector Scalar 6)
    (waitingWeight r : Scalar) (point : Array Scalar) (claim : Scalar) (writer : Writer)
    (equality : ScalarBuffer) (packed : equality.toArray = equalityTable (bus.gkr.point.extract 0 remaining))
    (bound : remaining ≤ bus.gkr.point.size)
    (shapes : ∀ t : Fin 6, remaining < input.layout.height t →
      ∃ table, before[t] = some table ∧ (forms[t]).width = table.width ∧ table.height = 2 ^ (remaining + 1))
    (success : bindTables input remaining (CompStark.Sumcheck.prepare r) before = .ok after) :
    let q := tableQuadraticCoefficients input forms remaining before weights equality
    (TableRoundState.mk after
      (Vector.ofFn fun t : Fin 6 => mul weights[t]
        (if remaining < input.layout.height t then add (add one bus.gkr.point[remaining]!) r else r))
      point claim (mul waitingWeight r) writer).claimValue input bus forms sigmas remaining =
      (1 + bus.gkr.point[remaining]!.toField + r.toField) *
        (q 0 + q 1 * r.toField + q 2 * r.toField ^ 2) +
      r.toField * waitingWeight.toField * ((List.finRange 6).map fun t =>
        if input.layout.height t ≤ remaining then sigmas[t].toField else 0).sum := by
  have prefixSize : (bus.gkr.point.extract 0 remaining).size = remaining := by
    simp only [Array.size_extract, Nat.min_eq_left bound, Nat.sub_zero]
  have enough (table : PackedColumns) (height : table.height = 2 ^ (remaining + 1)) :
      table.height / 2 ≤ equality.length := by
    have size := congrArg Array.size packed
    rw [ScalarBuffer.size_toArray, equalityTable_size, prefixSize] at size
    rw [height, pow_succ]
    omega
  unfold TableRoundState.claimValue
  have each (t : Fin 6) :
      (if remaining < input.layout.height t then
        match after[t] with
        | none => 0
        | some table =>
          (mul weights[t] (if remaining < input.layout.height t then add (add one bus.gkr.point[remaining]!) r else r)).toField *
            tableRowCube forms[t] table.toRows (equalityTable (bus.gkr.point.extract 0 remaining))
      else (mul waitingWeight r).toField * sigmas[t].toField) =
        (1 + bus.gkr.point[remaining]!.toField + r.toField) *
          (tableQuadraticContribution input forms remaining before weights equality 0 t +
            tableQuadraticContribution input forms remaining before weights equality 1 t * r.toField +
            tableQuadraticContribution input forms remaining before weights equality 2 t * r.toField ^ 2) +
        r.toField * waitingWeight.toField * (if input.layout.height t ≤ remaining then sigmas[t].toField else 0) := by
    have boundAt := bindTables_coordinates input remaining (CompStark.Sumcheck.prepare r) before after success t
    by_cases active : remaining < input.layout.height t
    · obtain ⟨table, same, width, height⟩ := shapes t active
      simp only [bindTable, active, ↓reduceIte, same, pure, Except.pure] at boundAt
      have updated : after[t] = some (table.bindHigh (CompStark.Sumcheck.prepare r)) := (Except.ok.inj boundAt).symm
      simp only [active, ↓reduceIte, updated, tableQuadraticContribution, same,
        show ¬ input.layout.height t ≤ remaining by omega, mul_zero, add_zero]
      rw [← packed, tableRowCube_bindHigh table forms[t] width.le equality (enough table height) r]
      simp only [mul_toField, add_toField, one_toField, Fin.getElem_fin, Fin.val_zero, Fin.val_one, Fin.val_two]
      ring
    · simp only [active, ↓reduceIte, tableQuadraticContribution, show input.layout.height t ≤ remaining by omega,
        zero_mul, mul_zero, add_zero, zero_add, mul_toField]
      ring
  simp only [Fin.getElem_fin, Vector.getElem_ofFn] at each ⊢
  simp_rw [each]
  simp only [List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_right, tableQuadraticCoefficients]

/-- Every successful production table round preserves the full six-table scalar-claim invariant. -/
theorem tableRoundStep_claim {prog : Semantics.Program} (input : Input prog) (bus : Result)
    (forms : Vector Grouped 6) (sigmas : Vector Scalar 6) (remaining : Nat)
    (state result : TableRoundState)
    (sizes : ∀ t : Fin 6, input.rows[t].size = 2 ^ input.layout.height t)
    (index : remaining < bus.gkr.point.size)
    (restricted : state.Restricts input forms (remaining + 1))
    (weights : state.WeightsCorrect input bus (remaining + 1))
    (sigmasCorrect : TableSigmasCorrect input bus forms sigmas)
    (current : state.ClaimCorrect input bus forms sigmas (remaining + 1))
    (success : tableRoundStep input bus forms sigmas remaining state = .ok result) :
    result.ClaimCorrect input bus forms sigmas remaining := by
  simp only [tableRoundStep, bind, Except.bind, pure, Except.pure] at success
  split at success
  · cases success
  · rename_i equality packing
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
          let z := bus.gkr.point[remaining]!
          let waiting := mul state.waitingWeight ((List.finRange 6).foldl (fun acc t =>
            if input.layout.height t ≤ remaining then add acc sigmas[t] else acc) zero)
          let message := endpointCubic z state.claim waiting coefficients[0] coefficients[1]
          let r := (state.writer.writeAll message.toArray).sample.1
          let sampled := (state.writer.writeAll message.toArray).sample.2
          have packed := ScalarBuffer.ofArray_refines _ equality packing
          have shapes := joinTables_shape input forms remaining state joined sizes restricted join
          have joinedClaim := joinTables_claim input bus forms sigmas remaining state joined
            restricted weights sigmasCorrect current join
          have joinedPolynomial := tableJoinedClaim_coefficients input bus forms sigmas remaining joined
            state.weights state.waitingWeight equality packed index shapes
          have waitingField : waiting.toField = state.waitingWeight.toField *
              ((List.finRange 6).map fun t => if input.layout.height t ≤ remaining then sigmas[t].toField else 0).sum := by
            simp only [waiting, mul_toField, waitingSigmas_toField, zero_toField, zero_add]
          have honest : let q := tableQuadraticCoefficients input forms remaining joined state.weights equality
              state.claim.toField = q 0 + z.toField * (q 1 + q 2) + waiting.toField := by
            rw [joinedClaim, joinedPolynomial, waitingField]
          have cubic := (tableAggregate_cubic_evaluate input forms remaining joined state.weights equality
            z state.claim waiting r coefficients messages honest).2
          have next := bindTables_claimValue input bus forms sigmas remaining joined tables state.weights
            state.waitingWeight r (state.point.set! remaining r) (evaluateCubic state.claim message r)
            sampled equality packed index.le shapes bound
          unfold TableRoundState.ClaimCorrect
          change (evaluateCubic state.claim message r).toField = _
          rw [next]
          change (evaluateCubic state.claim message r).toField = _ at cubic
          rw [cubic, waitingField]
          ring

/-- The complete executable late-join loop preserves the aggregate scalar claim through every joining height. -/
theorem tableRounds_claim {prog : Semantics.Program} (input : Input prog) (bus : Result)
    (forms : Vector Grouped 6) (sigmas : Vector Scalar 6) (count : Nat)
    (state result : TableRoundState)
    (sizes : ∀ t : Fin 6, input.rows[t].size = 2 ^ input.layout.height t)
    (fits : ∀ t : Fin 6, input.layout.height t ≤ state.point.size)
    (pointBound : count ≤ state.point.size) (busBound : count ≤ bus.gkr.point.size)
    (restricted : state.Restricts input forms count)
    (weights : state.WeightsCorrect input bus count)
    (sigmasCorrect : TableSigmasCorrect input bus forms sigmas)
    (current : state.ClaimCorrect input bus forms sigmas count)
    (success : tableRounds input bus forms sigmas count state = .ok result) :
    result.ClaimCorrect input bus forms sigmas 0 := by
  induction count generalizing state with
  | zero =>
    simp only [tableRounds] at success
    cases success
    exact current
  | succ count ih =>
    simp only [tableRounds] at success
    cases first : tableRoundStep input bus forms sigmas count state with
    | error e => simp only [first, bind, Except.bind] at success; cases success
    | ok next =>
      simp only [first, bind, Except.bind] at success
      obtain ⟨nextFits, nextRestricted⟩ := tableRoundStep_restricts input bus forms sigmas count
        state next sizes fits restricted first
      obtain ⟨length, nextWeights⟩ := tableRoundStep_weights input bus forms sigmas count state next
        (by omega) weights first
      have nextClaim := tableRoundStep_claim input bus forms sigmas count state next sizes
        (by omega) restricted weights sigmasCorrect current first
      exact ih next nextFits (by omega) (by omega) nextRestricted nextWeights nextClaim success

/-- Starting with the actual prover state, the final scalar equals the exact weighted terminal table cubes. -/
theorem tableRounds_complete_claim {prog : Semantics.Program} (input : Input prog) (bus : Result)
    (forms : Vector Grouped 6) (sigmas : Vector Scalar 6) (count : Nat) (writer : Writer)
    (result : TableRoundState)
    (sizes : ∀ t : Fin 6, input.rows[t].size = 2 ^ input.layout.height t)
    (bounded : ∀ t : Fin 6, input.layout.height t ≤ count)
    (busBound : count ≤ bus.gkr.point.size)
    (sigmasCorrect : TableSigmasCorrect input bus forms sigmas)
    (success : tableRounds input bus forms sigmas count
      ⟨Vector.replicate 6 none, Vector.replicate 6 one, Array.replicate count zero,
        sum sigmas.toArray, one, writer⟩ = .ok result) :
    result.ClaimCorrect input bus forms sigmas 0 := by
  exact tableRounds_claim input bus forms sigmas count _ result sizes
    (fun t => by simpa only [Array.size_replicate] using bounded t)
    (by simp only [Array.size_replicate, le_refl]) busBound
    (tableInitial_restricts input forms sigmas count bounded writer)
    (tableInitial_weights input bus sigmas count writer) sigmasCorrect
    (tableInitial_claim input bus forms sigmas count bounded writer) success

end
end LeanVmSecurity.Prover.Bus
