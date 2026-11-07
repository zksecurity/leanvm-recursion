/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.LeafAssemblyRefinement
public import LeanVmSecurity.Prover.Bus.TableFormRefinement
/-! Terminal factor restrictions recover the retained table polynomial on logical column openings. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Arithmetization
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- Every affine sparse form commutes with multilinear extension of its logical columns. -/
theorem eval_linear_mle (form : Form) (linear : LinearForm form) (n : Nat)
    (rows : Nat → Nat → Scalar) (point : List E) :
    Protocol.mle n (fun i => (eval form (rows i)).toField) point =
      (eval form (fun c => BF64.WordExt3.ofField
        (Protocol.mle n (fun i => (rows i c).toField) point))).toField := by
  induction form with
  | nil => simp only [eval, zero_toField, Protocol.mle_const]
  | cons term rest ih =>
    obtain ⟨weight, columns⟩ := term
    have tail := ih (fun t ht => linear t (List.mem_cons_of_mem _ ht))
    have bound := linear (weight, columns) (List.mem_cons_self ..)
    cases columns with
    | nil =>
      simp only [eval, monomial, mul_toField, one_toField, add_toField, mul_one,
        Protocol.mle_add, Protocol.mle_const, tail]
    | cons c cs =>
      have empty : cs = [] := by simpa only [List.length_cons, Nat.add_one_le_iff,
        Nat.lt_one_iff, List.length_eq_zero_iff] using bound
      subst cs
      simp only [eval, monomial, mul_toField, one_toField, add_toField, mul_one,
        Protocol.mle_add, Protocol.mle_smul, tail, BF64.WordExt3.toField_ofField]

/-- Each affine factor's extension is that factor evaluated at the original logical-column extensions. -/
theorem Grouped.expand_mle (form : Grouped)
    (linear : LinearForm form.linear ∧ ∀ group ∈ form.groups.toList, LinearForm group.2)
    (n : Nat) (rows : Nat → Nat → Scalar) (point : List E) (c : Fin form.width) :
    Protocol.mle n (fun i => ((form.expand (rows i))[c.val]!).toField) point =
      ((form.expand (fun j => BF64.WordExt3.ofField
        (Protocol.mle n (fun i => (rows i j).toField) point)))[c.val]!).toField := by
  simp only [form.expand_get _ c]
  split_ifs with zero even
  · exact eval_linear_mle _ linear.1 n rows point
  · exact (BF64.WordExt3.toField_ofField _).symm
  · have bound : (c.val - 1) / 2 < form.groups.size := by
      have := c.isLt
      simp only [Grouped.width] at this
      omega
    have member : form.groups[(c.val - 1) / 2]! ∈ form.groups.toList := by
      rw [getElem!_pos form.groups _ bound]
      exact Array.getElem_mem_toList bound
    exact eval_linear_mle _ (linear.2 _ member) n rows point

/-- Joined base-row factor columns extend to the grouped form on the retained logical column MLEs. -/
theorem Grouped.join_mle (form : Grouped)
    (linear : LinearForm form.linear ∧ ∀ group ∈ form.groups.toList, LinearForm group.2)
    (rows : Array (Array BF64.Word)) (n : Nat) (size : rows.size = 2 ^ n)
    (point : List E) (c : Fin form.width) :
    Protocol.mle n (fun i => (((form.join rows)[i]!)[c.val]!).toField) point =
      ((form.expand (fun j => BF64.WordExt3.ofField
        (Protocol.mle n (fun i => ofK ((rows[i]!)[j]!).toField) point)))[c.val]!).toField := by
  have expanded := form.expand_mle linear n (fun i j => base ((rows[i]!)[j]!)) point c
  simp only [base_toField] at expanded
  rw [← expanded]
  unfold Protocol.mle
  apply Finset.sum_congr rfl
  intro i _
  have bound : i.val < rows.size := by rw [size]; exact i.isLt
  dsimp only
  rw [Grouped.join_refines, getElem!_pos _ i.val (by simpa only [Array.size_map] using bound),
    Array.getElem_map, ← getElem!_pos rows i.val bound]

/-- A terminal packed table's one-row cube reads exactly its remaining factor coordinates. -/
theorem tableRowCube_terminal (form : Grouped) (table : PackedColumns)
    (height : table.height = 1) (width : form.width ≤ table.width) :
    tableRowCube form table.toRows (equalityTable #[]) =
      compactValue form.groups.size (fun c => (table.getD 0 c.toUSize).toField) := by
  simp only [tableRowCube, PackedColumns.size_toRows, height, List.range_one,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  change one.toField * compactValue form.groups.size
    (fun c => (table.toRows[0]!)[c]!.toField) = _
  rw [one_toField, one_mul]
  apply compactValue_congr form
  intro c column
  rw [← table.getD_nat 0 c (by omega) (by omega)]
  rfl

/-- The actual terminal packed row evaluates the original quadratic form on logical-column MLEs. -/
theorem tableRestriction_terminal_form (source : Form) (quadratic : ∀ term ∈ source, term.2.length ≤ 2)
    (rows : Array (Array BF64.Word)) (n : Nat) (size : rows.size = 2 ^ n)
    (point : Array Scalar) (dimension : point.size = n) (table : PackedColumns)
    (width : table.width = (Grouped.ofForm source).width)
    (restricted : TableRestriction
      (fun i c => ((((Grouped.ofForm source).join rows)[i]!)[c]!).toField) 0 point.toList table) :
    tableRowCube (Grouped.ofForm source) table.toRows (equalityTable #[]) =
      (eval source (fun c => BF64.WordExt3.ofField
        (Protocol.mle n (fun i => ofK ((rows[i]!)[c]!).toField)
          (point.toList.map BF64.WordExt3.toField)))).toField := by
  rw [tableRowCube_terminal _ table (by simpa only [pow_zero] using restricted.1) (by omega),
    ← Grouped.compactValue_refines source]
  apply compactValue_congr (Grouped.ofForm source)
  intro c column
  rw [tableRestriction_terminal _ point.toList table restricted c (by omega)]
  simp only [Array.length_toList, dimension]
  exact (Grouped.ofForm source).join_mle (Grouped.ofForm_linear source quadratic)
    rows n size _ ⟨c, column⟩

set_option maxHeartbeats 800000 in
/-- Complete high-variable restrictions turn the native terminal scalar into the original six row polynomials. -/
theorem tableState_terminal_polynomial {prog : Semantics.Program} (input : Input prog) (bus : Result)
    (sources : Vector Form 6) (sigmas : Vector Scalar 6) (state : TableRoundState)
    (quadratic : ∀ t : Fin 6, ∀ term ∈ sources[t], term.2.length ≤ 2)
    (sizes : ∀ t : Fin 6, input.rows[t].size = 2 ^ input.layout.height t)
    (fits : ∀ t : Fin 6, input.layout.height t ≤ state.point.size)
    (restricted : state.Restricts input (sources.map Grouped.ofForm) 0)
    (weights : state.WeightsCorrect input bus 0)
    (sigmasCorrect : TableSigmasCorrect input bus (sources.map Grouped.ofForm) sigmas)
    (current : state.ClaimCorrect input bus (sources.map Grouped.ofForm) sigmas 0) :
    state.claim.toField = ((List.finRange 6).map fun t =>
      suffixWeight (input.layout.height t) 0 bus.gkr.point state.point *
        (eval sources[t] (fun c => BF64.WordExt3.ofField
          (Protocol.mle (input.layout.height t) (fun i => ofK ((input.rows[t][i]!)[c]!).toField)
            ((state.point.extract 0 (input.layout.height t)).toList.map BF64.WordExt3.toField)))).toField).sum := by
  rw [current]
  unfold TableRoundState.claimValue
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  simp only [Fin.getElem_fin, Vector.getElem_map] at restricted sigmasCorrect ⊢
  by_cases positive : 0 < input.layout.height t
  · obtain ⟨table, same, width, columns⟩ :=
      (show ∃ table, state.tables[t] = some table ∧ table.width = (Grouped.ofForm sources[t]).width ∧
        TableRestriction (fun i c => ((((Grouped.ofForm sources[t]).join input.rows[t])[i]!)[c]!).toField)
          0 (state.point.extract 0 (input.layout.height t)).toList table from by
        simpa only [TableRoundState.Restricts, LateTableRestriction,
          show ¬ input.layout.height t ≤ 0 by omega, ↓reduceIte,
          Fin.getElem_fin, Vector.getElem_map] using restricted t)
    simp only [Fin.getElem_fin] at same
    simp only [positive, ↓reduceIte, same, Array.extract_zero]
    have weight := weights.1 t
    simp only [Fin.getElem_fin] at weight
    rw [weight]
    apply congrArg (fun v : E => suffixWeight (input.layout.height t) 0 bus.gkr.point state.point * v)
    exact tableRestriction_terminal_form sources[t] (quadratic t) input.rows[t]
      (input.layout.height t) (sizes t) _
      (by simp only [Array.size_extract, Nat.min_eq_left (fits t), Nat.sub_zero]) table width columns
  · have height : input.layout.height t = 0 := by omega
    simp only [height, Nat.lt_irrefl, ↓reduceIte, Array.extract_zero,
      Protocol.GrandProduct.mle_zero]
    have sigma := sigmasCorrect t
    simp only [Fin.getElem_fin, Vector.getElem_map] at sigma
    rw [weights.2, sigma, tableRowCube_ofForm]
    have size : input.rows[t].size = 1 := by simpa only [height, pow_zero] using sizes t
    simp only [Fin.getElem_fin] at size
    simp only [formRowCube, size, List.range_one, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, height, Array.extract_zero]
    change suffixWeight 0 0 bus.gkr.point state.point *
      (one.toField * (eval sources[t] (fun c => base ((input.rows[t][0]!)[c]!))).toField) = _
    rw [one_toField, one_mul]
    congr 1

/-- Native scalar points preserve defaulted coordinate lookup in their protocol interpretation. -/
theorem scalarPoint_getD (point : Array Scalar) (k : Nat) :
    (point.toList.map BF64.WordExt3.toField).getD k 0 = point[k]!.toField := by
  simp only [List.getD, List.getElem?_map, Array.getElem?_toList, getElem!_def]
  cases point[k]? <;> rfl

/-- Products indexed by the ordered natural range agree with the finite coordinate product. -/
theorem scalarProd_range (n : Nat) (f : Nat → E) :
    ((List.range n).map f).prod = ∏ k : Fin n, f k.val := by
  induction n with
  | zero => simp only [List.range_zero, List.map_nil, List.prod_nil, Fin.prod_univ_zero]
  | succ n ih => rw [List.prod_range_succ, Fin.prod_univ_castSucc, ih]; rfl

/-- The native processed-suffix weight is the retained equality weight times unused high coordinates. -/
theorem suffixWeight_terminal (layout : Layout) (recycled point : Array Scalar)
    (dimension : point.size = layout.maxHeight) (output : Protocol.Bus.Output)
    (busPoint : output.point = recycled.toList.map BF64.WordExt3.toField) (t : Fin 6) :
    suffixWeight (layout.height t) 0 recycled point =
      Protocol.TableSumcheck.tableWeight layout output t (point.toList.map BF64.WordExt3.toField) := by
  have bound := layout.height_le_maxHeight t
  rw [suffixWeight, Nat.sub_zero, ← List.range_eq_range', dimension,
    ← Nat.add_sub_of_le bound, List.range_add, List.map_append, List.prod_append]
  unfold Protocol.TableSumcheck.tableWeight
  simp only [busPoint, scalarPoint_getD]
  apply congrArg₂ (· * ·)
  · rw [scalarProd_range]
    apply Finset.prod_congr rfl
    intro k _
    simp only [k.isLt, ↓reduceIte]
  · rw [List.map_map, scalarProd_range]
    apply Finset.prod_congr rfl
    intro k _
    simp only [Function.comp_def, show ¬ layout.height t + k < layout.height t by omega, ↓reduceIte]

/-- Complete native table descent reaches the retained summand at the exact sampled terminal point. -/
theorem tableRounds_terminal_summand (prog : Semantics.Program) (input : Input prog)
    (w : Witness prog) (refines : input.Refines w) (valid : w.TableConstraints)
    (busWriter busFinalWriter : Writer) (bus : Result)
    (busSuccess : prove prog input busWriter = .ok (bus, busFinalWriter))
    (output : Protocol.Bus.Output)
    (alpha : output.alpha = fun k => (fingerprintAlpha busWriter).1.toArray[k.val]!.toField)
    (beta : output.beta = (fingerprintAlpha busWriter).2.sample.1.toField)
    (busPoint : output.point = bus.gkr.point.toList.map BF64.WordExt3.toField)
    (xi : Scalar) (writer : Writer) (state : TableRoundState)
    (success : tableRounds input bus ((tableForms bus xi).map Grouped.ofForm) (tableSigmas bus xi) input.layout.maxHeight
      ⟨Vector.replicate 6 none, Vector.replicate 6 one, Array.replicate input.layout.maxHeight zero,
        sum (tableSigmas bus xi).toArray, one, writer⟩ = .ok state) :
    state.claim.toField = Protocol.TableSumcheck.summandValue input.layout output xi.toField
      (Prover.logicalStack w) (state.point.toList.map BF64.WordExt3.toField) := by
  have sizes := refines.rowCount input w
  have bounded := input.layout.height_le_maxHeight
  have columns := tableRounds_restricts input bus ((tableForms bus xi).map Grouped.ofForm)
    (tableSigmas bus xi) input.layout.maxHeight _ state sizes
    (fun t => by simpa only [Array.size_replicate] using bounded t)
    (tableInitial_restricts input _ _ _ bounded writer) success
  have weights := tableRounds_complete_weights input bus _ _ _ writer state success
  have dimension : state.point.size = input.layout.maxHeight := by
    simpa only [Layout.maxHeight] using weights.1
  have scalar := tableState_terminal_polynomial input bus (tableForms bus xi) (tableSigmas bus xi) state
    (prove_tableForms_quadratic prog input busWriter bus busFinalWriter busSuccess xi) sizes
    columns.1 columns.2 weights.2
    (prove_tableSigmas_correct prog input w refines valid busWriter busFinalWriter bus busSuccess xi)
    (tableRounds_honest_claim prog input w refines valid busWriter busFinalWriter bus busSuccess xi writer state success)
  rw [scalar, ← List.ofFn_eq_map, List.sum_ofFn]
  unfold Protocol.TableSumcheck.summandValue
  apply Finset.sum_congr rfl
  intro t _
  rw [suffixWeight_terminal input.layout bus.gkr.point state.point dimension output busPoint t,
    prove_tableForms_rowValue prog input busWriter bus busFinalWriter busSuccess output alpha beta busPoint]
  apply congrArg (fun v : E => Protocol.TableSumcheck.tableWeight input.layout output t
    (state.point.toList.map BF64.WordExt3.toField) * v)
  apply congrArg (Protocol.TableSumcheck.rowValue prog input.layout output xi.toField t)
  funext c
  rw [BF64.WordExt3.toField_ofField]
  unfold Protocol.column
  simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero, List.map_take]
  apply congrArg (fun f : Nat → E => Protocol.mle (input.layout.height t) f
    ((state.point.toList.map BF64.WordExt3.toField).take (input.layout.height t)))
  funext i
  rw [refines.rowColumn input w t i c]

/-- Restricting a native point and interpreting its coordinates commutes with taking a protocol prefix. -/
theorem scalarPoint_extract (point : Array Scalar) (n : Nat) :
    ((point.extract 0 n).toList.map BF64.WordExt3.toField) =
      (point.toList.map BF64.WordExt3.toField).take n := by
  simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero, List.map_take]

/-- Successful native table proving retains the actual terminal state of its descending sumcheck. -/
theorem proveTables_round_state (prog : Semantics.Program) (input : Input prog) (bus : Result)
    (writer finalWriter : Writer) (result : TableResult)
    (success : proveTables prog input bus writer = .ok (result, finalWriter)) :
    ∃ state : TableRoundState, result.point = state.point ∧ result.xi = writer.sample.1 ∧
      tableRounds input bus ((tableForms bus result.xi).map Grouped.ofForm) (tableSigmas bus result.xi)
        input.layout.maxHeight
        ⟨Vector.replicate 6 none, Vector.replicate 6 one, Array.replicate input.layout.maxHeight zero,
          sum (tableSigmas bus result.xi).toArray, one, writer.sample.2⟩ = .ok state := by
  simp only [proveTables, Vector.forIn_pure_yield_eq_foldl, bind, Except.bind] at success
  split at success
  · cases success
  · rename_i state rounds
    split at success
    · cases success
    · simp only [pure, Except.pure] at success
      cases success
      exact ⟨state, rfl, rfl, by simpa only [Layout.maxHeight] using rounds⟩

/-- Actual native table messages and terminal openings satisfy the retained verifier's final scalar check. -/
theorem proveTables_terminal_check (prog : Semantics.Program) (input : Input prog)
    (w : Witness prog) (refines : input.Refines w) (valid : w.TableConstraints)
    (busWriter busFinalWriter : Writer) (bus : Result)
    (busSuccess : prove prog input busWriter = .ok (bus, busFinalWriter))
    (output : Protocol.Bus.Output)
    (alpha : output.alpha = fun k => (fingerprintAlpha busWriter).1.toArray[k.val]!.toField)
    (beta : output.beta = (fingerprintAlpha busWriter).2.sample.1.toField)
    (busPoint : output.point = bus.gkr.point.toList.map BF64.WordExt3.toField)
    (writer finalWriter : Writer) (result : TableResult)
    (success : proveTables prog input bus writer = .ok (result, finalWriter)) :
    ∃ state : TableRoundState, result.point = state.point ∧
      tableRounds input bus ((tableForms bus result.xi).map Grouped.ofForm) (tableSigmas bus result.xi)
        input.layout.maxHeight
        ⟨Vector.replicate 6 none, Vector.replicate 6 one, Array.replicate input.layout.maxHeight zero,
          sum (tableSigmas bus result.xi).toArray, one, writer.sample.2⟩ = .ok state ∧
      Protocol.TableSumcheck.formula prog input.layout output result.xi.toField
        (result.point.toList.map BF64.WordExt3.toField)
        (fun t c => (result.values[t][c.val]!).toField) = state.claim.toField ∧
      ∀ claim ∈ Protocol.TableSumcheck.finalClaims input.layout
        (result.point.toList.map BF64.WordExt3.toField)
        (fun t c => (result.values[t][c.val]!).toField), claim.Holds (Prover.logicalStack w) input.layout := by
  obtain ⟨state, point, _, rounds⟩ := proveTables_round_state prog input bus writer finalWriter result success
  have honest := tableRounds_terminal_summand prog input w refines valid busWriter busFinalWriter
    bus busSuccess output alpha beta busPoint result.xi writer.sample.2 state rounds
  have claims : ∀ claim ∈ Protocol.TableSumcheck.finalClaims input.layout
      (result.point.toList.map BF64.WordExt3.toField)
      (fun t c => (result.values[t][c.val]!).toField), claim.Holds (Prover.logicalStack w) input.layout := by
    apply (Protocol.TableSumcheck.finalClaims_holds_iff _ _ _ _).mpr
    intro t c
    simpa only [scalarPoint_extract] using proveTables_columns prog input w refines bus writer finalWriter result success t c
  refine ⟨state, point, rounds, ?_, claims⟩
  rw [Protocol.TableSumcheck.formula_eq_summandValue input.layout (Prover.logicalStack w)
    output result.xi.toField _ _ claims, point, ← honest]

/-- The retained bus endpoint uses actual native GKR claims and the witness's logical boundary openings. -/
def retainedBusOutput (prog : Semantics.Program) (input : Input prog) (w : Witness prog)
    (writer : Writer) (bus : Result) : Protocol.Bus.Output :=
  Protocol.Bus.output prog input.layout
    (fun k => (fingerprintAlpha writer).1.toArray[k.val]!.toField)
    (fingerprintAlpha writer).2.sample.1.toField
    ⟨bus.gkr.point.toList.map BF64.WordExt3.toField, fun side => bus.gkr.values[side].toField⟩
    (Protocol.boundaryValue (Prover.logicalStack w) input.layout
      (bus.gkr.point.toList.map BF64.WordExt3.toField)) true

/-- Exact leaf claims and vanishing riders establish the retained bus endpoint. -/
theorem busOutput_terminal {prog : Semantics.Program} (layout : Layout) (q : Stack prog)
    (fits : q.Fits layout) (riders : GrandProduct.RidersZero layout q)
    (alpha : Fin 4 → E) (beta : E) (claim : GrandProduct.Claim)
    (leaves : claim.Holds (layout.busDepth prog) (layout.busDepth prog)
      (Protocol.Bus.leaves layout alpha beta q)) :
    Protocol.Bus.Terminal layout (Protocol.Bus.output prog layout alpha beta claim
      (Protocol.boundaryValue q layout claim.point) true) q := by
  refine ⟨rfl, fits, leaves.1, ?_, ?_, ?_⟩
  · intro t C member
    unfold GrandProduct.rider Protocol.mle
    apply Finset.sum_eq_zero
    intro i _
    dsimp only
    rw [riders t C member i, zero_mul]
  · intro opened member
    dsimp only [Protocol.Bus.Output.claims] at member
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp member
    dsimp only [ColumnClaim.Holds, Protocol.Bus.output]
    cases b <;> dsimp only [Protocol.boundaryValue] <;> symm <;> apply Protocol.mle_take
  · intro side
    have scalar := leaves.2 side
    have full : GrandProduct.level (layout.busDepth prog) (layout.busDepth prog)
        (Protocol.Bus.leaves layout alpha beta q) side = Protocol.Bus.leaves layout alpha beta q side :=
      funext (GrandProduct.level_full (layout.busDepth prog) _ side)
    rw [full, Protocol.Bus.leaf_decomposition layout q fits alpha beta claim.point leaves.1 side] at scalar
    change claim.values side - _ = _
    rw [scalar, add_sub_cancel_left]
    rfl

/-- Honest native GKR leaves and logical boundary openings satisfy the complete retained bus endpoint. -/
theorem prove_retained_bus_terminal (prog : Semantics.Program) (input : Input prog)
    (w : Witness prog) (refines : input.Refines w) (caps : Caps w) (valid : w.TableConstraints)
    (writer finalWriter : Writer) (bus : Result)
    (success : prove prog input writer = .ok (bus, finalWriter)) :
    Protocol.Bus.Terminal input.layout (retainedBusOutput prog input w writer bus) (Prover.logicalStack w) := by
  have leaves := prove_leaf_claim prog input w refines caps.memory_shape writer bus finalWriter success
  have fits : (Prover.logicalStack w).Fits input.layout := by
    rw [refines.layout]
    exact logicalStack_fits w caps valid
  have riders : GrandProduct.RidersZero input.layout (Prover.logicalStack w) := by
    rw [refines.layout]
    exact logicalStack_ridersZero w valid
  exact busOutput_terminal input.layout (Prover.logicalStack w) fits riders _ _ _ leaves

/-- Successful capped native execution and both native proving phases reach the retained table endpoint. -/
theorem execute_bus_table_terminal (code : Prover.Executable) (publicInput : Semantics.PublicInput)
    (memoryLog fuel : Nat) (fits : 24 * 2 ^ memoryLog < USize.size)
    (machine : Prover.Fast.Native.Machine (2 ^ memoryLog))
    (executed : Prover.Fast.Native.execute code publicInput memoryLog fuel = .ok machine)
    (heights : ∀ op, (((machine.view memoryLog).witness code.program).rows op).length ≤ 2 ^ Semantics.maxLogRows)
    (busWriter busFinalWriter : Writer) (bus : Result)
    (busSuccess : prove code.program (inputOfMachine code.program memoryLog machine) busWriter = .ok (bus, busFinalWriter))
    (writer finalWriter : Writer) (result : TableResult)
    (success : proveTables code.program (inputOfMachine code.program memoryLog machine) bus writer = .ok (result, finalWriter)) :
    let input := inputOfMachine code.program memoryLog machine
    let w := (machine.view memoryLog).witness code.program
    let output := retainedBusOutput code.program input w busWriter bus
    ∃ state : TableRoundState, result.point = state.point ∧
      tableRounds input bus ((tableForms bus result.xi).map Grouped.ofForm) (tableSigmas bus result.xi)
        input.layout.maxHeight
        ⟨Vector.replicate 6 none, Vector.replicate 6 one, Array.replicate input.layout.maxHeight zero,
          sum (tableSigmas bus result.xi).toArray, one, writer.sample.2⟩ = .ok state ∧
      Protocol.TableSumcheck.Terminal input.layout
        ⟨output, Protocol.TableSumcheck.finalClaims input.layout
          (result.point.toList.map BF64.WordExt3.toField) (fun t c => (result.values[t][c.val]!).toField),
          decide (Protocol.TableSumcheck.formula code.program input.layout output result.xi.toField
            (result.point.toList.map BF64.WordExt3.toField)
            (fun t c => (result.values[t][c.val]!).toField) = state.claim.toField)⟩
        (Prover.logicalStack w) := by
  dsimp only
  obtain ⟨refines, satisfied, _⟩ := execute_input_complete code publicInput memoryLog fuel fits machine executed heights
  have busTerminal := prove_retained_bus_terminal code.program _ _ refines satisfied.caps
    satisfied.constraints busWriter busFinalWriter bus busSuccess
  obtain ⟨state, point, rounds, check, claims⟩ := proveTables_terminal_check code.program _ _ refines
    satisfied.constraints busWriter busFinalWriter bus busSuccess
    (retainedBusOutput code.program _ _ busWriter bus) rfl rfl rfl writer finalWriter result success
  refine ⟨state, point, rounds, ?_⟩
  exact ⟨decide_eq_true check, busTerminal.2.1, busTerminal.2.2.1,
    busTerminal.2.2.2.2.1, claims⟩

end
end LeanVmSecurity.Prover.Bus
