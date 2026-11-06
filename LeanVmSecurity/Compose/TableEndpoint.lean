/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compose.TableRider

/-! The physical claim pool and the table-to-Keccak endpoint seam. -/

set_option Elab.async false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

@[expose] public section
namespace LeanVmSecurity.Compose

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol

noncomputable section

/-- Bus and table aborts remain explicit in every subsequent predicate. -/
abbrev TableOutput := Option TableSumcheck.Output

/-- Locate the known Keccak column in the parsed table's fixed-width column list. The zero defaults only totalize rejected or malformed authored endpoints. -/
def tableColumn (out : TableOutput) (column : ℕ) : Option ColumnClaim := do
  let out ← out
  out.columns.find? fun claim => match claim.column with
    | .table table c => table.val == 5 && c == column
    | .boundary _ => false

/-- The table phase's existing Keccak point, without sampling a replacement. -/
def instancePoint (packs : ℕ) (out : TableOutput) : Fin (packs + 4) → E :=
  fun i => ((tableColumn out 0).map ColumnClaim.point).getD [] |>.getD i.val 0

/-- The fixed public output-lane values are those sent by the table phase. -/
def outputValues (out : TableOutput) (lane : Fin 25) : E :=
  ((tableColumn out (90 + lane.val)).map ColumnClaim.value).getD 0

/-- A constant table with the public output evaluations; GKR uses it only at the already-fixed instance point. -/
def outputTable (packs : ℕ) (out : TableOutput) : Fin (2 ^ (packs + 4)) → Fin 25 → E :=
  fun _ lane => outputValues out lane

/-- The existing column claim pool, retaining source order and appending the public-input claims. -/
def columnPool (prog : Program) (layout : Layout) (input : PublicInput)
    (out : TableOutput) (publicPoint : Option E) : List ColumnClaim :=
  match out with
  | none => []
  | some out => out.bus.claims prog layout ++ out.columns ++
      match publicPoint with | none => [] | some r => publicInputClaims layout input r

/-- Public shape/check flags and every actual committed-column claim. Virtual output values are consumed by GKR. -/
def pooled {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput)
    (out : TableOutput) (publicPoint : Option E) (q : Whir.Table K M) : Prop :=
  match out with
  | none => False
  | some out => out.active = true ∧ (stack.interpret q).Fits layout ∧
      out.bus.point.length = layout.busDepth prog ∧
      (∀ claim ∈ columnPool prog layout input (some out) publicPoint,
        ¬ virtualOutput claim → claim.Holds (stack.interpret q) layout)

/-- The GKR residual before segment/lane batching, evaluated at the recycled instance point. -/
def keccakStart {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (out : TableOutput) (q : Whir.Table K M) : Prop :=
  ∀ rest : Fin 6 → E, Keccak.Gkr.initialIdentity (ofK g) (outputTable p out)
    (stack.bits q) (initialPoint (instancePoint p out) rest)

/-- Physical weighted claims and their nonvirtual logical column claims are equivalent candidate by candidate. -/
theorem physicalClaims_hold_iff {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (claims : List ColumnClaim) (q : Whir.Table K M) :
    (∀ claim ∈ physicalClaims stack claims, claim.Holds (fun u => ofK (q u))) ↔
      ∀ claim ∈ claims, ¬ virtualOutput claim → claim.Holds (stack.interpret q) layout := by
  classical
  constructor
  · intro holds claim member ordinary
    apply (stack.column_correct q claim ordinary).mp
    apply holds (stack.columnClaim claim)
    exact List.mem_map.mpr ⟨claim, List.mem_filter.mpr ⟨member, decide_eq_true ordinary⟩, rfl⟩
  · intro holds claim member
    obtain ⟨logical, filtered, rfl⟩ := List.mem_map.mp member
    obtain ⟨member, ordinary⟩ := List.mem_filter.mp filtered
    exact (stack.column_correct q logical (of_decide_eq_true ordinary)).mpr
      (holds logical member (of_decide_eq_true ordinary))

/-- Public table checks together with the physical claims are exactly the pooled column obligation. -/
theorem pooled_physical_iff {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (out : TableOutput)
    (r : Option E) (q : Whir.Table K M) :
    pooled stack input out r q ↔
      (match out with
        | none => False
        | some out => out.active = true ∧ out.bus.point.length = layout.busDepth prog) ∧
      ∀ claim ∈ physicalClaims stack (columnPool prog layout input out r),
        claim.Holds (fun u => ofK (q u)) := by
  rw [physicalClaims_hold_iff]
  cases out with
  | none => exact ⟨False.elim, And.left⟩
  | some out =>
      constructor
      · rintro ⟨active, _, shape, claims⟩
        exact ⟨⟨active, shape⟩, claims⟩
      · rintro ⟨⟨active, shape⟩, claims⟩
        exact ⟨active, stack.fits q, shape, claims⟩

/-- The table phase transfers both ordinary claims and the sampled Keccak discrepancy, while still owing the public-input line check. -/
def tableEndpoint {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (out : TableOutput)
    (q : Whir.Table K M) : Prop :=
  pooled stack input out none q ∧
    (stack.interpret q).execution.PublicBoundary input ∧ keccakStart stack out q

/-- A unique matching member is exactly the result of a total list search. -/
theorem find?_unique {A : Type} (predicate : A → Bool) (list : List A) (value : A)
    (member : value ∈ list) (matching : predicate value = true)
    (unique : ∀ other ∈ list, predicate other = true → other = value) :
    list.find? predicate = some value := by
  induction list with
  | nil => cases member
  | cons head tail ih =>
      by_cases yes : predicate head = true
      · rw [List.find?_cons_of_pos yes, unique head (List.mem_cons_self ..) yes]
      · rw [List.find?_cons_of_neg yes]
        apply ih
        · obtain same | member := List.mem_cons.mp member
          · exact False.elim (yes (same ▸ matching))
          · exact member
        · intro other member
          exact unique other (List.mem_cons_of_mem head member)

/-- Every table/column position occurs in the final value message's logical claim list. -/
theorem finalClaim_mem (layout : Layout) (point : List E) (values : TableSumcheck.Values)
    (table : Fin 6) (column : Fin (tableValueWidth table)) :
    (⟨.table table (tableValueColumn table column), point.take (layout.height table), values table column⟩ : ColumnClaim) ∈
      TableSumcheck.finalClaims layout point values := by
  exact List.mem_flatMap.mpr ⟨table, List.mem_finRange table,
    List.mem_map.mpr ⟨column, List.mem_finRange column, rfl⟩⟩

/-- Searching the final column message recovers its actual Keccak column, point and value. -/
theorem tableColumn_final (layout : Layout) (bus : Bus.Output) (point : List E)
    (values : TableSumcheck.Values) (active : Bool)
    (column : Fin (tableValueWidth 5)) :
    tableColumn (some ⟨bus, TableSumcheck.finalClaims layout point values, active⟩) (tableValueColumn 5 column) =
      some ⟨.table 5 (tableValueColumn 5 column), point.take (layout.height 5), values 5 column⟩ := by
  change (TableSumcheck.finalClaims layout point values).find? (fun claim => match claim.column with
    | .table table c => table.val == 5 && c == tableValueColumn 5 column
    | .boundary _ => false) = _
  apply find?_unique
  · exact finalClaim_mem layout point values 5 column
  · simp only [show (5 : Fin 6).val = 5 from rfl, beq_self_eq_true, Bool.and_self]
  · intro other member matching
    obtain ⟨table, _, member⟩ := List.mem_flatMap.mp member
    obtain ⟨col, _, rfl⟩ := List.mem_map.mp member
    have matched : table.val = 5 ∧ tableValueColumn table col = tableValueColumn 5 column := by
      exact Bool.and_eq_true_iff.mp matching |>.imp (fun h => beq_iff_eq.mp h) (fun h => beq_iff_eq.mp h)
    have ht : table = 5 := Fin.ext matched.1
    subst table
    have hc : col = column := tableValueColumn_injective 5 matched.2
    subst col
    rfl

/-- The recycled instance point is the low-coordinate prefix of the actual final table point. -/
theorem instancePoint_final {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (bus : Bus.Output) (point : List E)
    (values : TableSumcheck.Values) (active : Bool) :
    instancePoint p (some ⟨bus, TableSumcheck.finalClaims layout point values, active⟩) =
      fun i => point.getD i.val 0 := by
  funext i
  have first := tableColumn_final layout bus point values active
    (⟨0, by decide⟩ : Fin (tableValueWidth 5))
  change tableColumn _ 0 = _ at first
  rw [instancePoint, first]
  change (point.take (layout.height 5)).getD i.val 0 = point.getD i.val 0
  rw [List.getD_eq_getElem?_getD, List.getElem?_take]
  simp only [stack.keccakHeight, i.isLt, ↓reduceIte, List.getD_eq_getElem?_getD]

/-- Each exported virtual lane is exactly its transmitted scalar in the final table message. -/
theorem outputValues_final (layout : Layout) (bus : Bus.Output) (point : List E)
    (values : TableSumcheck.Values) (active : Bool) (lane : Fin 25) :
    outputValues (some ⟨bus, TableSumcheck.finalClaims layout point values, active⟩) lane =
      values 5 ⟨38 + lane.val, by change 38 + lane.val < 90; omega⟩ := by
  have mapped := tableValueColumn_output lane
  rw [outputValues, ← mapped, tableColumn_final]
  rfl

/-- A constant output table evaluates to its transmitted lane scalar. -/
theorem outputTable_mle (p : ℕ) (out : TableOutput) (point : Fin (p + 4) → E) (lane : Fin 25) :
    Keccak.Gkr.mle (fun b => outputTable p out b lane) point = outputValues out lane := by
  simp only [Keccak.Gkr.mle, outputTable, ← Finset.sum_mul, Keccak.Gkr.eqWeight_sum, one_mul]

/-- A virtual output column evaluates the computed Keccak lane table on the same instance coordinates. -/
theorem outputColumn_eq {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (q : Whir.Table K M) (point : List E) (lane : Fin 25) :
    column (stack.interpret q) layout 5 (90 + lane.val) (point.take (layout.height 5)) =
      Keccak.Gkr.mle (fun b => stack.outputs q b lane) (fun i => point.getD i.val 0) := by
  unfold column
  rw [logical_mle_eq, stack.keccakHeight]
  congr 1
  funext i
  rw [List.getD_eq_getElem?_getD, List.getElem?_take]
  simp only [i.isLt, ↓reduceIte, List.getD_eq_getElem?_getD]

/-- Ordinary final columns and the 25 output-lane evaluations partition the complete logical column pool. -/
theorem finalClaims_partition {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (q : Whir.Table K M) (point : List E)
    (values : TableSumcheck.Values) :
    (∀ claim ∈ TableSumcheck.finalClaims layout point values, claim.Holds (stack.interpret q) layout) ↔
      (∀ claim ∈ TableSumcheck.finalClaims layout point values,
        ¬ virtualOutput claim → claim.Holds (stack.interpret q) layout) ∧
      ∀ lane : Fin 25, values 5 ⟨38 + lane.val, by change 38 + lane.val < 90; omega⟩ =
        Keccak.Gkr.mle (fun b => stack.outputs q b lane) (fun i => point.getD i.val 0) := by
  constructor
  · intro known
    refine ⟨fun claim member _ => known claim member, ?_⟩
    intro lane
    have mapped := tableValueColumn_output lane
    exact (known _ (finalClaim_mem layout point values 5
      ⟨38 + lane.val, by change 38 + lane.val < 90; omega⟩)).trans
        (by simpa only [mapped] using outputColumn_eq stack q point lane)
  · rintro ⟨ordinary, outputs⟩ claim member
    by_cases physical : ¬ virtualOutput claim
    · exact ordinary claim member physical
    · obtain ⟨table, _, member⟩ := List.mem_flatMap.mp member
      obtain ⟨col, _, rfl⟩ := List.mem_map.mp member
      have virtual : table.val = 5 ∧ 90 ≤ tableValueColumn table col ∧ tableValueColumn table col < 115 := Classical.not_not.mp physical
      have table_eq : table = 5 := Fin.ext virtual.1
      subst table
      have range : 38 ≤ col.val ∧ col.val < 63 := by
        have hc : col.val < 90 := col.isLt
        simp only [tableValueColumn, show (5 : Fin 6).val = 5 from rfl, ↓reduceIte] at virtual
        split_ifs at virtual <;> omega
      let lane : Fin 25 := ⟨col.val - 38, by omega⟩
      have col_eq : col = (⟨38 + lane.val, by change 38 + lane.val < 90; omega⟩ :
          Fin (tableValueWidth 5)) := Fin.ext (by dsimp only [lane]; omega)
      change values 5 col = column (stack.interpret q) layout 5 (tableValueColumn 5 col) _
      calc
        values 5 col = values 5 ⟨38 + lane.val, by change 38 + lane.val < 90; omega⟩ :=
          congrArg (values 5) col_eq
        _ = column (stack.interpret q) layout 5 (90 + lane.val) _ :=
          (outputs lane).trans (outputColumn_eq stack q point lane).symm
        _ = column (stack.interpret q) layout 5 (tableValueColumn 5 col) _ := by
          rw [col_eq, tableValueColumn_output]


/-- The table's public flags and ordinary claims are the physical part of its terminal relation. -/
theorem finalTerminal_iff_pool {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (bus : Bus.Output)
    (point : List E) (values : TableSumcheck.Values) (active : Bool) (q : Whir.Table K M) :
    TableSumcheck.Terminal layout ⟨bus, TableSumcheck.finalClaims layout point values, active⟩ (stack.interpret q) ↔
      pooled stack input (some ⟨bus, TableSumcheck.finalClaims layout point values, active⟩) none q ∧
      ∀ lane : Fin 25, values 5 ⟨38 + lane.val, by change 38 + lane.val < 90; omega⟩ =
        Keccak.Gkr.mle (fun b => stack.outputs q b lane) (fun i => point.getD i.val 0) := by
  rw [TableSumcheck.Terminal, finalClaims_partition]
  constructor
  · rintro ⟨checks, fits, shape, boundaries, columns, outputs⟩
    refine ⟨⟨checks, fits, shape, ?_⟩, outputs⟩
    intro claim member physical
    obtain old | fresh := List.mem_append.mp (by simpa only [columnPool, List.append_nil] using member)
    · exact boundaries claim old
    · exact columns claim fresh physical
  · rintro ⟨⟨checks, fits, shape, claims⟩, outputs⟩
    refine ⟨checks, fits, shape, ?_, ?_, outputs⟩
    · intro claim member
      have physical : ¬ virtualOutput claim := by
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp member
        cases c <;> exact id
      apply claims claim _ physical
      simpa only [columnPool, List.append_nil, List.mem_append] using Or.inl member
    · intro claim member physical
      apply claims claim _ physical
      simpa only [columnPool, List.append_nil, List.mem_append] using Or.inr member

/-- The final Keccak suffix replaces virtual column truth while retaining the sampled chain discrepancy. -/
theorem keccakStart_final_iff {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (bus : Bus.Output) (point : List E)
    (values : TableSumcheck.Values) (active : Bool) (q : Whir.Table K M) :
    keccakStart stack (some ⟨bus, TableSumcheck.finalClaims layout point values, active⟩) q ↔
      (∀ rest : Fin 6 → E, Keccak.Gkr.initialIdentity (ofK g) (stack.outputs q) (stack.bits q)
        (initialPoint (fun i => point.getD i.val 0) rest)) ∧
      ∀ lane : Fin 25, values 5 ⟨38 + lane.val, by change 38 + lane.val < 90; omega⟩ =
        Keccak.Gkr.mle (fun b => stack.outputs q b lane) (fun i => point.getD i.val 0) := by
  let out : TableOutput := some ⟨bus, TableSumcheck.finalClaims layout point values, active⟩
  let atPoint : Fin (p + 4) → E := fun i => point.getD i.val 0
  have actual (lane : Fin 25) :
      Keccak.Gkr.mle (fun b => stack.outputs q b lane) atPoint =
        Keccak.Gkr.mle (fun b => Keccak.Gkr.segmentLane (ofK g) (stack.bits q) b 1 lane) atPoint := by
    congr 1
    exact funext fun b => stack.virtual_correct q b lane
  have supplied (lane : Fin 25) :
      Keccak.Gkr.mle (fun b => outputTable p out b lane) atPoint =
        values 5 ⟨38 + lane.val, by change 38 + lane.val < 90; omega⟩ :=
    (outputTable_mle p out atPoint lane).trans (outputValues_final layout bus point values active lane)
  unfold keccakStart
  rw [instancePoint_final stack]
  constructor
  · intro known
    have outputs (lane : Fin 25) : values 5 ⟨38 + lane.val, by change 38 + lane.val < 90; omega⟩ =
        Keccak.Gkr.mle (fun b => stack.outputs q b lane) atPoint := by
      exact (supplied lane).symm.trans
        ((initialSuffix_output (ofK g) (outputTable p out) (stack.bits q) atPoint known lane).trans
          (actual lane).symm)
    refine ⟨?_, outputs⟩
    apply (initialSuffix_congr (ofK g) (outputTable p out) (stack.outputs q) (stack.bits q) atPoint
      (fun lane => (supplied lane).trans (outputs lane))).mp known
  · rintro ⟨known, outputs⟩
    exact (initialSuffix_congr (ofK g) (stack.outputs q) (outputTable p out) (stack.bits q) atPoint
      (fun lane => (outputs lane).symm.trans (supplied lane).symm)).mp known

/-- The final table endpoint is exactly the source column relation, public boundary and same-coordinate Keccak rider. -/
theorem table_final_iff {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (bus : Bus.Output)
    (draws : List E) (length : draws.length = layout.maxHeight) (values : TableSumcheck.Values)
    (active : Bool) (q : Whir.Table K M) :
    tableEndpoint stack input (some ⟨bus, TableSumcheck.finalClaims layout draws.reverse values, active⟩) q ↔
      TableSumcheck.Terminal layout ⟨bus, TableSumcheck.finalClaims layout draws.reverse values, active⟩
        (stack.interpret q) ∧ (stack.interpret q).execution.PublicBoundary input ∧ keccakRider stack draws q := by
  rw [tableEndpoint, keccakStart_final_iff, finalTerminal_iff_pool,
    keccakRider_complete_iff stack draws length]
  tauto

end
end LeanVmSecurity.Compose
