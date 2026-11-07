/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.TableTerminalRefinement
/-! Actual compressed messages and sampled challenges form a retained table-protocol path. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Arithmetization
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- Interpret the three transmitted coefficients in their retained compressed-message order. -/
def tableMessage (coefficients : Vector Scalar 3) : Protocol.TableSumcheck.Message :=
  (coefficients[0].toField, ![coefficients[1].toField, coefficients[2].toField])

/-- Recover the exact native coefficient block from a retained compressed message. -/
def tableMessageScalars (message : Protocol.TableSumcheck.Message) : Array Scalar :=
  #[BF64.WordExt3.ofField message.1, BF64.WordExt3.ofField (message.2 0),
    BF64.WordExt3.ofField (message.2 1)]

/-- The retained compressed message preserves all three transmitted machine scalars. -/
theorem tableMessageScalars_message (coefficients : Vector Scalar 3) :
    tableMessageScalars (tableMessage coefficients) = coefficients.toArray := by
  apply Array.ext
  · simp only [tableMessageScalars, List.size_toArray, List.length_cons, List.length_nil,
      Vector.size_toArray]
  · intro i hi hj
    have bound : i < 3 := by simpa only [Vector.size_toArray] using hj
    interval_cases i <;> simp only [tableMessageScalars, tableMessage, List.getElem_toArray,
      List.getElem_cons_zero, List.getElem_cons_succ, Matrix.cons_val_zero, Matrix.cons_val_one,
      BF64.WordExt3.ofField_toField] <;> rfl

/-- Terminal table values in the exact native table and column order. -/
def tableValueScalars (values : Protocol.TableSumcheck.Values) : Vector (Array Scalar) 6 :=
  Vector.ofFn fun t => Array.ofFn fun c : Fin (tableValueWidth t) => BF64.WordExt3.ofField (values t c)

/-- Absorb and transmit the complete retained table-value block. -/
def writeTableValues (writer : Writer) (values : Protocol.TableSumcheck.Values) : Writer :=
  (tableValueScalars values).toArray.foldl Writer.writeAll writer

/-- Every retained path message is transmitted by the native writer and every receiver value is its actual sample. -/
def TablePathFollows : (count : Nat) → Writer →
    (Protocol.TableSumcheck.roundsProtocol count).tree.ExecutionPath → Writer → Prop
  | 0, writer, path, finalWriter => finalWriter = writeTableValues writer path.1
  | count + 1, writer, ⟨message, choice, rest⟩, finalWriter =>
    match choice with
    | none => False
    | some r =>
      let sampled := (writer.writeAll (tableMessageScalars message)).sample
      r = sampled.1.toField ∧ TablePathFollows count sampled.2 rest finalWriter

/-- A successful native round exports exactly its transmitted coefficients and sampled next state. -/
theorem tableRoundStep_transcript {prog : Semantics.Program} (input : Input prog) (bus : Result)
    (forms : Vector Grouped 6) (sigmas : Vector Scalar 6) (remaining : Nat)
    (state next : TableRoundState)
    (success : tableRoundStep input bus forms sigmas remaining state = .ok next) :
    ∃ coefficients : Vector Scalar 3,
      let sampled := (state.writer.writeAll coefficients.toArray).sample
      next.point = state.point.set! remaining sampled.1 ∧
      next.claim = evaluateCubic state.claim coefficients sampled.1 ∧ next.writer = sampled.2 := by
  simp only [tableRoundStep, bind, Except.bind, pure, Except.pure] at success
  split at success
  · cases success
  · split at success
    · cases success
    · split at success
      · cases success
      · split at success
        · cases success
        · cases success
          exact ⟨_, rfl, rfl, rfl⟩

/-- The next sampled challenge extends the retained high-to-low prefix. -/
theorem tablePointSuffix_step (point : Array Scalar) (remaining : Nat)
    (bound : remaining < point.size) (r : Scalar) :
    (((point.set! remaining r).extract remaining (point.set! remaining r).size).toList.map
      BF64.WordExt3.toField).reverse =
      ((point.extract (remaining + 1) point.size).toList.map BF64.WordExt3.toField).reverse ++ [r.toField] := by
  rw [Array.size_set!, point_set_extract point remaining point.size bound (Nat.le_refl _) r]
  simp only [List.map_cons, List.reverse_cons]

/-- The actual late-join loop produces a protocol path with its exact messages, challenges and terminal scalar. -/
theorem tableRounds_transcript {prog : Semantics.Program} (input : Input prog) (bus : Result)
    (forms : Vector Grouped 6) (sigmas : Vector Scalar 6) (count : Nat)
    (state result : TableRoundState) (bound : count ≤ state.point.size)
    (output : Protocol.Bus.Output) (xi : Scalar) (values : Protocol.TableSumcheck.Values)
    (success : tableRounds input bus forms sigmas count state = .ok result) :
    ∃ path : (Protocol.TableSumcheck.roundsProtocol count).tree.ExecutionPath,
      TablePathFollows count state.writer path (writeTableValues result.writer values) ∧
      Protocol.TableSumcheck.roundsOutput prog input.layout output xi.toField count
        (((state.point.extract count state.point.size).toList.map BF64.WordExt3.toField).reverse)
        state.claim.toField true path = some
          ⟨output, Protocol.TableSumcheck.finalClaims input.layout
            (result.point.toList.map BF64.WordExt3.toField) values,
            decide (Protocol.TableSumcheck.formula prog input.layout output xi.toField
              (result.point.toList.map BF64.WordExt3.toField) values = result.claim.toField)⟩ := by
  induction count generalizing state with
  | zero =>
    simp only [tableRounds] at success
    cases success
    refine ⟨⟨values, PUnit.unit⟩, rfl, ?_⟩
    simp only [Protocol.TableSumcheck.roundsOutput, Array.extract_eq_self_of_le (Nat.le_refl _),
      List.reverse_reverse, Bool.true_and]
  | succ count ih =>
    simp only [tableRounds] at success
    cases first : tableRoundStep input bus forms sigmas count state with
    | error e => simp only [first, bind, Except.bind] at success; cases success
    | ok next =>
      simp only [first, bind, Except.bind] at success
      obtain ⟨coefficients, point, claim, writer⟩ :=
        tableRoundStep_transcript input bus forms sigmas count state next first
      have nextBound : count ≤ next.point.size := by rw [point, Array.size_set!]; omega
      obtain ⟨path, follows, parsed⟩ := ih next nextBound success
      refine ⟨⟨tableMessage coefficients,
        some (state.writer.writeAll coefficients.toArray).sample.1.toField, path⟩, ?_, ?_⟩
      · simp only [TablePathFollows, tableMessageScalars_message]
        exact ⟨True.intro, by rw [← writer]; exact follows⟩
      · have accept : Protocol.TableSumcheck.messageOps.accept state.claim.toField
            (tableMessage coefficients) = true := rfl
        simp only [Protocol.TableSumcheck.roundsOutput, accept, Bool.true_and]
        unfold tableMessage
        rw [← evaluateCubic_refines, ← claim]
        rw [point, tablePointSuffix_step _ count (by omega)] at parsed
        exact parsed

/-- Equality-weighted base-row accumulation is the original sparse form's multilinear extension. -/
theorem formRowCube_mle (form : Form) (rows : Array (Array BF64.Word)) (point : Array Scalar)
    (size : rows.size = 2 ^ point.size) :
    formRowCube form rows (equalityTable point) =
      Protocol.mle point.size (fun i => (eval form (fun c => base (rows[i]!)[c]!)).toField)
        (point.toList.map BF64.WordExt3.toField) := by
  rw [formRowCube, size, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range, Finset.sum_range]
  unfold Protocol.mle
  apply Finset.sum_congr rfl
  intro i _
  rw [equalityTable_refines point i.val i.isLt]
  simp only [scalarPoint_getD]
  exact mul_comm _ _

/-- Native private table shares are exactly the retained bus-form MLEs on the fixed logical witness. -/
theorem prove_sigmas_protocol (prog : Semantics.Program) (input : Input prog) (w : Witness prog)
    (refines : input.Refines w) (writer finalWriter : Writer) (bus : Result)
    (success : prove prog input writer = .ok (bus, finalWriter)) (side : Fin 3) (t : Fin 6) :
    (bus.sigmas[side])[t].toField =
      Protocol.mle (input.layout.height t)
        (fun i => Protocol.Bus.tableForm prog input.layout
          (fun k => (fingerprintAlpha writer).1.toArray[k.val]!.toField)
          (fingerprintAlpha writer).2.sample.1.toField
          (bus.gkr.point.toList.map BF64.WordExt3.toField) side t
          (fun c => ofK ((((Prover.logicalStack w).rows t)[i]?.getD #[])[c]?.getD 0)))
        ((bus.gkr.point.toList.map BF64.WordExt3.toField).take (input.layout.height t)) := by
  have height : input.layout.height t ≤ bus.gkr.point.size := by
    rw [prove_point_size prog input writer bus finalWriter success]
    exact le_trans (input.layout.height_le_maxHeight t) (Protocol.Bus.maxHeight_le_depth input.layout prog)
  have dimension : (bus.gkr.point.extract 0 (input.layout.height t)).size = input.layout.height t := by
    rw [Array.size_extract, Nat.min_eq_left height, Nat.sub_zero]
  rw [prove_sigmas prog input writer bus finalWriter success side t,
    formSigma_refines _ _ _ (by rw [equalityTable_size, dimension, refines.rowCount input w t]),
    formRowCube_mle _ _ _ (by rw [dimension, refines.rowCount input w t]), dimension,
    scalarPoint_extract]
  apply congrArg (fun f : Nat → E => Protocol.mle (input.layout.height t) f
    ((bus.gkr.point.toList.map BF64.WordExt3.toField).take (input.layout.height t)))
  funext i
  rw [prove_forms_refines prog input writer bus finalWriter success side t]
  simp only [base_toField, refines.rowColumn input w t i]

/-- The actual native initial table claim is the retained verifier's xi-batched target. -/
theorem prove_table_target (prog : Semantics.Program) (input : Input prog)
    (w : Witness prog) (refines : input.Refines w) (caps : Caps w) (valid : w.TableConstraints)
    (writer finalWriter : Writer) (bus : Result)
    (success : prove prog input writer = .ok (bus, finalWriter)) (xi : Scalar) :
    (sum (tableSigmas bus xi).toArray).toField =
      Protocol.TableSumcheck.target (retainedBusOutput prog input w writer bus) xi.toField := by
  have terminal := prove_retained_bus_terminal prog input w refines caps valid writer finalWriter bus success
  have total : (sum (tableSigmas bus xi).toArray).toField =
      ∑ t : Fin 6, (tableSigmas bus xi)[t].toField := by
    rw [sum_toField]
    have lists := congrArg (fun v : Vector Scalar 6 => v.toArray.toList)
      (Vector.ofFn_getElem (xs := tableSigmas bus xi))
    simp only [Vector.toArray_ofFn, Array.toList_ofFn] at lists
    rw [← lists, List.map_ofFn, List.sum_ofFn]
    rfl
  have power (side : Fin 3) :
      (powers xi (constraintCountExec + 3))[constraintCountExec + side.val]!.toField =
        xi.toField ^ (constraintCountExec + side.val) :=
    powers_refines xi _ _ (by have := side.isLt; omega)
  rw [total]
  simp only [tableSigmas_refines, power, ← List.ofFn_eq_map, List.sum_ofFn]
  rw [Finset.sum_comm]
  unfold Protocol.TableSumcheck.target
  rw [constraintCount_code]
  apply Finset.sum_congr rfl
  intro side _
  rw [← Finset.mul_sum, terminal.2.2.2.2.2 side]
  apply congrArg (fun value : E => xi.toField ^ (constraintCountExec + side.val) * value)
  apply Finset.sum_congr rfl
  intro t _
  exact prove_sigmas_protocol prog input w refines writer finalWriter bus success side t

/-- Fixed-width terminal values preserve every native table array. -/
theorem tableValueScalars_native (values : Vector (Array Scalar) 6)
    (shape : ∀ t : Fin 6, values[t].size = tableValueWidth t) :
    tableValueScalars (fun t c => (values[t][c.val]!).toField) = values := by
  apply Vector.ext
  intro t bound
  have ht : t < 6 := by simpa only [Vector.size] using bound
  change (tableValueScalars (fun t c => (values[t][c.val]!).toField))[(⟨t, ht⟩ : Fin 6)] = values[(⟨t, ht⟩ : Fin 6)]
  simp only [tableValueScalars, Fin.getElem_fin, Vector.getElem_ofFn]
  apply Array.ext
  · simpa only [Array.size_ofFn, Fin.getElem_fin] using (shape ⟨t, ht⟩).symm
  · intro c hc hd
    simp only [Array.getElem_ofFn, BF64.WordExt3.ofField_toField]
    exact getElem!_pos (values[t]) c hd

/-- Successful native proving retains the actual round state and all following terminal writer effects. -/
theorem proveTables_transcript_state (prog : Semantics.Program) (input : Input prog) (bus : Result)
    (writer finalWriter : Writer) (result : TableResult)
    (success : proveTables prog input bus writer = .ok (result, finalWriter)) :
    ∃ state : TableRoundState, result.point = state.point ∧ result.xi = writer.sample.1 ∧
      tableRounds input bus ((tableForms bus result.xi).map Grouped.ofForm) (tableSigmas bus result.xi)
        input.layout.maxHeight
        ⟨Vector.replicate 6 none, Vector.replicate 6 one, Array.replicate input.layout.maxHeight zero,
          sum (tableSigmas bus result.xi).toArray, one, writer.sample.2⟩ = .ok state ∧
      finalWriter = result.values.toArray.foldl Writer.writeAll state.writer := by
  simp only [proveTables, Vector.forIn_pure_yield_eq_foldl, bind, Except.bind] at success
  split at success
  · cases success
  · rename_i state rounds
    split at success
    · cases success
    · simp only [pure, Except.pure] at success
      cases success
      exact ⟨state, rfl, rfl, by simpa only [Layout.maxHeight] using rounds, rfl⟩

/-- The complete actual table transcript parses from the retained bus-debt target to an accepting endpoint. -/
theorem proveTables_protocol_path (prog : Semantics.Program) (input : Input prog)
    (w : Witness prog) (refines : input.Refines w) (caps : Caps w) (valid : w.TableConstraints)
    (busWriter busFinalWriter : Writer) (bus : Result)
    (busSuccess : prove prog input busWriter = .ok (bus, busFinalWriter))
    (writer finalWriter : Writer) (result : TableResult)
    (success : proveTables prog input bus writer = .ok (result, finalWriter)) :
    let output := retainedBusOutput prog input w busWriter bus
    ∃ path : (Protocol.TableSumcheck.protocol input.layout).tree.ExecutionPath,
      path.1 = writer.sample.1.toField ∧
      TablePathFollows input.layout.maxHeight writer.sample.2 path.2 finalWriter ∧
      Protocol.TableSumcheck.outputClaim prog input.layout output path = some
        ⟨output, Protocol.TableSumcheck.finalClaims input.layout
          (result.point.toList.map BF64.WordExt3.toField)
          (fun t c => (result.values[t][c.val]!).toField), true⟩ ∧
      Protocol.TableSumcheck.Terminal input.layout
        ⟨output, Protocol.TableSumcheck.finalClaims input.layout
          (result.point.toList.map BF64.WordExt3.toField)
          (fun t c => (result.values[t][c.val]!).toField), true⟩ (Prover.logicalStack w) := by
  dsimp only
  obtain ⟨state, point, xi, rounds, final⟩ := proveTables_transcript_state prog input bus writer finalWriter result success
  obtain ⟨checked, checkedPoint, checkedRounds, check, claims⟩ := proveTables_terminal_check prog input w
    refines valid busWriter busFinalWriter bus busSuccess
    (retainedBusOutput prog input w busWriter bus) rfl rfl rfl writer finalWriter result success
  have same : checked = state := Except.ok.inj (checkedRounds.symm.trans rounds)
  cases same
  let values : Protocol.TableSumcheck.Values := fun t c => (result.values[t][c.val]!).toField
  obtain ⟨path, follows, parsed⟩ := tableRounds_transcript input bus _ _ input.layout.maxHeight
    _ state (by simp only [Array.size_replicate, Nat.le_refl])
    (retainedBusOutput prog input w busWriter bus) result.xi values rounds
  have written : finalWriter = writeTableValues state.writer values := by
    rw [writeTableValues, tableValueScalars_native result.values
      (fun t => ((proveTables_openings prog input bus writer finalWriter result success).2 t).1)]
    exact final
  have initial : (((Array.replicate input.layout.maxHeight zero).extract input.layout.maxHeight
      (Array.replicate input.layout.maxHeight zero).size).toList.map BF64.WordExt3.toField).reverse = [] := by
    have empty : (Array.replicate input.layout.maxHeight zero).extract input.layout.maxHeight
        (Array.replicate input.layout.maxHeight zero).size = #[] :=
      Array.extract_eq_empty_of_le (by simp only [Array.size_replicate]; omega)
    rw [empty]
    rfl
  have target := prove_table_target prog input w refines caps valid busWriter busFinalWriter bus busSuccess result.xi
  change Protocol.TableSumcheck.roundsOutput prog input.layout
    (retainedBusOutput prog input w busWriter bus) result.xi.toField input.layout.maxHeight
    _ (sum (tableSigmas bus result.xi).toArray).toField true path = _ at parsed
  rw [initial, target, ← point] at parsed
  have checkedFormula : Protocol.TableSumcheck.formula prog input.layout
      (retainedBusOutput prog input w busWriter bus) result.xi.toField
      (result.point.toList.map BF64.WordExt3.toField) values = state.claim.toField := check
  rw [decide_eq_true checkedFormula] at parsed
  refine ⟨⟨result.xi.toField, path⟩, congrArg BF64.WordExt3.toField xi, ?_, ?_, ?_⟩
  · rw [written]
    exact follows
  · exact parsed
  · have busTerminal := prove_retained_bus_terminal prog input w refines caps valid busWriter busFinalWriter bus busSuccess
    exact ⟨rfl, busTerminal.2.1, busTerminal.2.2.1, busTerminal.2.2.2.2.1, claims⟩

/-- Successful capped execution and native proving produce an accepting retained table-protocol path. -/
theorem execute_bus_table_protocol_path (code : Prover.Executable) (publicInput : Semantics.PublicInput)
    (memoryLog fuel : Nat) (fits : 24 * 2 ^ memoryLog < USize.size)
    (machine : Prover.Fast.Native.Machine (2 ^ memoryLog))
    (executed : Prover.Fast.Native.execute code publicInput memoryLog fuel = .ok machine)
    (heights : ∀ op, (((machine.view memoryLog).witness code.program).rows op).length ≤ 2 ^ Semantics.maxLogRows)
    (busWriter busFinalWriter : Writer) (bus : Result)
    (busSuccess : prove code.program (inputOfMachine code.program memoryLog machine) busWriter = .ok (bus, busFinalWriter))
    (finalWriter : Writer) (result : TableResult)
    (success : proveTables code.program (inputOfMachine code.program memoryLog machine) bus busFinalWriter = .ok (result, finalWriter)) :
    let input := inputOfMachine code.program memoryLog machine
    let w := (machine.view memoryLog).witness code.program
    let output := retainedBusOutput code.program input w busWriter bus
    ∃ path : (Protocol.TableSumcheck.protocol input.layout).tree.ExecutionPath,
      path.1 = busFinalWriter.sample.1.toField ∧
      TablePathFollows input.layout.maxHeight busFinalWriter.sample.2 path.2 finalWriter ∧
      Protocol.TableSumcheck.outputClaim code.program input.layout output path = some
        ⟨output, Protocol.TableSumcheck.finalClaims input.layout
          (result.point.toList.map BF64.WordExt3.toField)
          (fun t c => (result.values[t][c.val]!).toField), true⟩ ∧
      Protocol.TableSumcheck.Terminal input.layout
        ⟨output, Protocol.TableSumcheck.finalClaims input.layout
          (result.point.toList.map BF64.WordExt3.toField)
          (fun t c => (result.values[t][c.val]!).toField), true⟩ (Prover.logicalStack w) := by
  obtain ⟨refines, satisfied, _⟩ := execute_input_complete code publicInput memoryLog fuel fits machine executed heights
  exact proveTables_protocol_path code.program _ _ refines satisfied.caps satisfied.constraints
    busWriter busFinalWriter bus busSuccess busFinalWriter finalWriter result success

end
end LeanVmSecurity.Prover.Bus
