/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.TableClaimRefinement
public import LeanVmSecurity.Prover.Bus.SourceRefinement

/-! Original-row Boolean cubes and the constraint-and-bus batching debts. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Arithmetization
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- The equality-weighted value of a sparse form on its original base rows. -/
def formRowCube (form : Form) (rows : Array (Array BF64.Word)) (equality : Array Scalar) : E :=
  ((List.range rows.size).map fun i => equality[i]!.toField *
    (eval form (fun c => base (rows[i]!)[c]!)).toField).sum

/-- Ordered executable scalar accumulation agrees with its field-valued sum. -/
theorem scalarSumFold_toField {ι : Type} (indices : List ι) (term : ι → Scalar) :
    (indices.foldl (fun acc i => add acc (term i)) zero).toField =
      (indices.map fun i => (term i).toField).sum := by
  have hom := List.foldl_hom BF64.WordExt3.toField (l := indices) (init := zero)
    (g₁ := fun acc i => add acc (term i)) (g₂ := fun acc i => acc + (term i).toField)
    (fun acc i => (add_toField acc (term i)).symm)
  simpa only [zero_toField, List.sum_eq_foldl, List.foldl_map] using hom.symm

/-- The actual private sigma loop is the sparse form's complete original-row cube. -/
theorem formSigma_refines (form : Form) (rows : Array (Array BF64.Word)) (equality : Array Scalar)
    (size : equality.size = rows.size) :
    (formSigma form rows equality).toField = formRowCube form rows equality := by
  simp only [formSigma, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.forIn_pure_yield_eq_foldl,
    pure_bind, Id.run_pure, ← List.range_eq_range', scalarSumFold_toField,
    evalPreparedBase_eq, mul_toField, evalBase_refines, size, formRowCube]

/-- Executable xi batching uses exactly the three specified field-valued bus powers. -/
theorem tableSigmas_refines (bus : Result) (xi : Scalar) (t : Fin 6) :
    (tableSigmas bus xi)[t].toField =
      ((List.finRange 3).map fun side =>
        (powers xi (constraintCountExec + 3))[constraintCountExec + side.val]!.toField *
          (bus.sigmas[side])[t].toField).sum := by
  simp only [tableSigmas, Fin.getElem_fin, Vector.getElem_ofFn, scalarSumFold_toField, mul_toField]

/-- Every successful native bus result retains the actual original-row private sigma accumulators. -/
theorem prove_sigmas (prog : Semantics.Program) (input : Input prog) (writer : Writer)
    (bus : Result) (finalWriter : Writer) (success : prove prog input writer = .ok (bus, finalWriter)) :
    ∀ side : Fin 3, ∀ t : Fin 6, (bus.sigmas[side])[t] =
      formSigma (bus.forms[side])[t] input.rows[t]
        (equalityTable (bus.gkr.point.extract 0 (input.layout.height t))) := by
  simp only [prove, bind, Except.bind] at success
  split at success
  · cases success
  · split at success
    · cases success
    · split at success
      · cases success
      · simp only [pure, Except.pure] at success
        cases success
        intro side t
        simp only [Fin.getElem_fin, Vector.getElem_map, Vector.getElem_ofFn]

/-- Grouping and preparing source rows preserves their entire Boolean-cube claim. -/
theorem tableRowCube_ofForm (form : Form) (rows : Array (Array BF64.Word)) (equality : Array Scalar) :
    tableRowCube (Grouped.ofForm form) ((Grouped.ofForm form).join rows) equality =
      formRowCube form rows equality := by
  rw [Grouped.join_refines]
  simp only [tableRowCube, Array.size_map, formRowCube]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i member
  have bound := List.mem_range.mp member
  rw [getElem!_pos (rows.map (fun row => (Grouped.ofForm form).expand (fun c => base row[c]!))) i
      (by simpa only [Array.size_map] using bound), Array.getElem_map,
    ← getElem!_pos rows i bound, Grouped.compactValue_refines]

/-- A concatenated sparse form adds its two original-row cube claims. -/
theorem formRowCube_append (a b : Form) (rows : Array (Array BF64.Word)) (equality : Array Scalar) :
    formRowCube (a ++ b) rows equality = formRowCube a rows equality + formRowCube b rows equality := by
  simp only [formRowCube, eval_append, mul_add, List.sum_map_add]

/-- A shared coefficient scales the complete original-row cube claim. -/
theorem formRowCube_scale (weight : Scalar) (form : Form)
    (rows : Array (Array BF64.Word)) (equality : Array Scalar) :
    formRowCube (scale weight form) rows equality = weight.toField * formRowCube form rows equality := by
  simp only [formRowCube, eval_scale]
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  ring

/-- Sparse coefficient normalization leaves the complete cube claim unchanged. -/
theorem formRowCube_normalize (form : Form) (rows : Array (Array BF64.Word)) (equality : Array Scalar) :
    formRowCube (normalize form) rows equality = formRowCube form rows equality := by
  simp only [formRowCube, normalize_refines]

/-- Disjoint batching distributes through the original-row cube sum. -/
theorem formRowCube_scaled_flatMap {ι : Type} (indices : List ι) (weights : ι → Scalar)
    (forms : ι → Form) (rows : Array (Array BF64.Word)) (equality : Array Scalar) :
    formRowCube (indices.flatMap fun i => scale (weights i) (forms i)) rows equality =
      (indices.map fun i => (weights i).toField * formRowCube (forms i) rows equality).sum := by
  induction indices with
  | nil => simp only [List.flatMap_nil, List.map_nil, List.sum_nil, formRowCube, eval,
      zero_toField, mul_zero, List.sum_replicate, List.map_const', nsmul_zero]
  | cons i rest ih =>
    rw [List.flatMap_cons, formRowCube_append, formRowCube_scale, ih, List.map_cons, List.sum_cons]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- Every honest padding row satisfies the table's actual local AIR residuals. -/
theorem paddingRow_constraints (op : Semantics.Opcode) (data : ProverData K) :
    (opcodeOperations op).ConstraintsHold
      (Environment.fromArray (Prover.paddingRow op) data) := by
  cases op <;>
    simp only [opcodeOperations, operationsOf, xorTable, mulTable, setTable, derefTable,
      jumpTable, keccakTable, instructionStep, memRead, bytecodeRead,
      Operations.ConstraintsHold, circuit_norm, and_true]
  intro e he
  rcases he with rfl | rfl
  all_goals simp only [Prover.paddingRow,
    show Semantics.Opcode.jump ≠ Semantics.Opcode.keccak by decide, ↓reduceIte,
    circuit_norm, opcodeWidth, Array.getElem?_replicate, Nat.reduceLT, Option.getD_some,
    zero_mul, zero_add, add_zero]

/-- Every padded logical witness row retains its executed or padding AIR constraints. -/
theorem paddedRows_constraints {prog : Semantics.Program} (w : Witness prog)
    (valid : w.TableConstraints) (t : Fin 6) (row : Array K) (member : row ∈ Prover.paddedRows w t) :
    (opcodeOperations (tableOpcode t)).ConstraintsHold (w.environment (tableOpcode t) row) := by
  rw [Prover.paddedRows, Array.mem_append] at member
  rcases member with executed | padding
  · exact (valid _ row (by simpa only [List.mem_toArray] using executed)).2
  · have same := (Array.mem_replicate.mp padding).2
    subst row
    exact paddingRow_constraints _ _

/-- Actual padded logical witnesses have zero residual riders throughout the retained bus protocol. -/
theorem logicalStack_ridersZero {prog : Semantics.Program} (w : Witness prog) (valid : w.TableConstraints) :
    GrandProduct.RidersZero (Prover.witnessLayout w) (Prover.logicalStack w) := by
  intro t polynomial member i
  obtain ⟨e, constraint, rfl⟩ := List.mem_map.mp member
  have rows : (Prover.logicalStack w).rows t = (Prover.paddedRows w t).toList := by
    simp only [Stack.rows, Prover.logicalStack, Prover.paddedRows, Array.toList_append,
      Array.toList_replicate, List.size_toArray]
  have bound : i.val < (Prover.paddedRows w t).size := by rw [Prover.paddedRows_size]; exact i.isLt
  rw [rows, List.getElem?_eq_getElem (by simpa only [Array.length_toList] using bound), Option.getD_some]
  have rowConstraint := (paddedRows_constraints w valid t _ (Array.getElem_mem bound)).1 e constraint
  rw [Array.getElem_toList, rowPolynomial_eval (Prover.logicalStack w)]
  exact (congrArg ofK rowConstraint).trans (map_zero (algebraMap K E))

/-- Mapping a native row preserves every base-field column, including default zeros. -/
theorem wordRow_getD (row : Array BF64.Word) (c : Nat) :
    (row.map BF64.Word.toField)[c]?.getD 0 = row[c]!.toField := by
  rw [Array.getElem?_map, getElem!_def]
  cases row[c]? <;> rfl

/-- Satisfied logical witness rows discharge every compiled native AIR residual. -/
theorem Input.Refines.constraints {prog : Semantics.Program} (input : Input prog)
    (w : Witness prog) (refines : input.Refines w) (valid : w.TableConstraints)
    (t : Fin 6) (e : Expression K) (constraint : e ∈ (opcodeOperations (tableOpcode t)).constraints)
    (i : Nat) (bound : i < input.rows[t].size) :
    rowEval t (fun c => (base (input.rows[t][i]!)[c]!).toField) e = 0 := by
  let row := input.rows[t][i]!
  have member : row.map BF64.Word.toField ∈ Prover.paddedRows w t := by
    rw [← refines.rows t]
    exact Array.mem_map.mpr ⟨row, by rw [show row = input.rows[t][i] by
      exact getElem!_pos _ i bound]; exact Array.getElem_mem bound, rfl⟩
  have satisfied := (paddedRows_constraints w valid t _ member).1 e constraint
  have evaluates := rowPolynomial_eval (Prover.logicalStack w) t (row.map BF64.Word.toField) e
  simp only [wordRow_getD] at evaluates
  rw [rowEval_eq]
  change MvPolynomial.eval (fun c => ofK (row[c]!.toField)) (rowPolynomial t e) = 0
  rw [evaluates]
  exact (congrArg ofK satisfied).trans (map_zero (algebraMap K E))

/-- Honest base rows make every compiled AIR residual cube vanish. -/
theorem formRowCube_constraint (t : Fin 6) (e : Expression K)
    (rows : Array (Array BF64.Word)) (equality : Array Scalar)
    (vanishes : ∀ i < rows.size, rowEval t (fun c => (base (rows[i]!)[c]!).toField) e = 0) :
    formRowCube (compile e) rows equality = 0 := by
  unfold formRowCube
  apply List.sum_eq_zero
  intro value member
  obtain ⟨i, present, rfl⟩ := List.mem_map.mp member
  rw [compile_refines t, vanishes i (List.mem_range.mp present), mul_zero]

/-- On honest rows, the batched table cube consists exactly of the three private bus cubes. -/
theorem tableForms_cube {prog : Semantics.Program} (input : Input prog) (bus : Result) (xi : Scalar)
    (t : Fin 6) (equality : Array Scalar)
    (honest : ∀ e ∈ (opcodeOperations (tableOpcode t)).constraints,
      ∀ i < input.rows[t].size, rowEval t (fun c => (base (input.rows[t][i]!)[c]!).toField) e = 0) :
    formRowCube (tableForms bus xi)[t] input.rows[t] equality =
      ((List.finRange 3).map fun side =>
        (powers xi (constraintCountExec + 3))[constraintCountExec + side.val]!.toField *
          formRowCube (bus.forms[side])[t] input.rows[t] equality).sum := by
  simp only [tableForms, Fin.getElem_fin, Vector.getElem_ofFn, formRowCube_normalize, formRowCube_append,
    formRowCube_scaled_flatMap]
  have air : (((opcodeOperations (tableOpcode t)).constraints.zipIdx).map fun entry =>
      (powers xi (constraintCountExec + 3))[constraintOffsetExec t + entry.2]!.toField *
        formRowCube (compile entry.1) input.rows[t] equality).sum = 0 := by
    apply List.sum_eq_zero
    intro value member
    obtain ⟨entry, present, rfl⟩ := List.mem_map.mp member
    rw [formRowCube_constraint t entry.1 _ equality
      (honest entry.1 (List.fst_mem_of_mem_zipIdx present)), mul_zero]
  simp only [Fin.getElem_fin] at air
  rw [air, zero_add]

/-- Correct original bus debts and honest AIR rows discharge the batched late-join sigma premise. -/
theorem tableSigmas_correct {prog : Semantics.Program} (input : Input prog) (bus : Result) (xi : Scalar)
    (sigmas : Vector Scalar 6)
    (honest : ∀ t : Fin 6, ∀ e ∈ (opcodeOperations (tableOpcode t)).constraints,
      ∀ i < input.rows[t].size, rowEval t (fun c => (base (input.rows[t][i]!)[c]!).toField) e = 0)
    (debts : ∀ side : Fin 3, ∀ t : Fin 6, (bus.sigmas[side])[t].toField =
      formRowCube (bus.forms[side])[t] input.rows[t]
        (equalityTable (bus.gkr.point.extract 0 (input.layout.height t))))
    (batched : ∀ t : Fin 6, sigmas[t].toField =
      ((List.finRange 3).map fun side =>
        (powers xi (constraintCountExec + 3))[constraintCountExec + side.val]!.toField *
          (bus.sigmas[side])[t].toField).sum) :
    TableSigmasCorrect input bus ((tableForms bus xi).map Grouped.ofForm) sigmas := by
  intro t
  simp only [Fin.getElem_fin, Vector.getElem_map]
  rw [tableRowCube_ofForm]
  have cube := tableForms_cube input bus xi t
    (equalityTable (bus.gkr.point.extract 0 (input.layout.height t))) (honest t)
  simp only [Fin.getElem_fin] at cube debts batched
  rw [cube, batched t]
  apply congrArg List.sum
  apply List.map_congr_left
  intro side _
  rw [debts side t]

/-- Honest successful bus proofs supply the exact initial debts required by the actual table loop. -/
theorem prove_tableSigmas_correct (prog : Semantics.Program) (input : Input prog)
    (w : Witness prog) (refines : input.Refines w) (valid : w.TableConstraints)
    (writer finalWriter : Writer) (bus : Result) (success : prove prog input writer = .ok (bus, finalWriter))
    (xi : Scalar) :
    TableSigmasCorrect input bus ((tableForms bus xi).map Grouped.ofForm) (tableSigmas bus xi) := by
  apply tableSigmas_correct input bus xi (tableSigmas bus xi)
  · intro t e constraint i bound
    exact refines.constraints input w valid t e constraint i bound
  · intro side t
    have native := prove_sigmas prog input writer bus finalWriter success side t
    apply (congrArg BF64.WordExt3.toField native).trans
    apply formSigma_refines
    have pointBound : input.layout.height t ≤ bus.gkr.point.size := by
      rw [prove_point_size prog input writer bus finalWriter success]
      exact le_trans (input.layout.height_le_maxHeight t) (Protocol.Bus.maxHeight_le_depth input.layout prog)
    rw [equalityTable_size, Array.size_extract, Nat.min_eq_left pointBound, Nat.sub_zero]
    have size := congrArg Array.size (refines.rows t)
    simp only [Array.size_map, Prover.paddedRows_size] at size
    rw [refines.layout]
    exact size.symm
  · exact tableSigmas_refines bus xi

/-- The complete executable late-join loop preserves its scalar claim on actual honest bus inputs. -/
theorem tableRounds_honest_claim (prog : Semantics.Program) (input : Input prog)
    (w : Witness prog) (refines : input.Refines w) (valid : w.TableConstraints)
    (busWriter busFinalWriter : Writer) (bus : Result)
    (busSuccess : prove prog input busWriter = .ok (bus, busFinalWriter))
    (xi : Scalar) (writer : Writer) (result : TableRoundState)
    (success : tableRounds input bus ((tableForms bus xi).map Grouped.ofForm) (tableSigmas bus xi) input.layout.maxHeight
      ⟨Vector.replicate 6 none, Vector.replicate 6 one, Array.replicate input.layout.maxHeight zero,
        sum (tableSigmas bus xi).toArray, one, writer⟩ = .ok result) :
    result.ClaimCorrect input bus ((tableForms bus xi).map Grouped.ofForm) (tableSigmas bus xi) 0 := by
  apply tableRounds_complete_claim input bus _ _ input.layout.maxHeight writer result ?_
    input.layout.height_le_maxHeight ?_ ?_ success
  · intro t
    have size := congrArg Array.size (refines.rows t)
    simp only [Array.size_map, Prover.paddedRows_size] at size
    rw [refines.layout]
    exact size
  · rw [prove_point_size prog input busWriter bus busFinalWriter busSuccess]
    exact Protocol.Bus.maxHeight_le_depth input.layout prog
  · exact prove_tableSigmas_correct prog input w refines valid busWriter busFinalWriter bus busSuccess xi

/-- Successful capped native execution and bus proving give the complete actual table-loop scalar invariant. -/
theorem execute_tableRounds_honest_claim (code : Prover.Executable) (publicInput : Semantics.PublicInput)
    (memoryLog fuel : Nat) (fits : 24 * 2 ^ memoryLog < USize.size)
    (machine : Prover.Fast.Native.Machine (2 ^ memoryLog))
    (executed : Prover.Fast.Native.execute code publicInput memoryLog fuel = .ok machine)
    (heights : ∀ op, (((machine.view memoryLog).witness code.program).rows op).length ≤ 2 ^ Semantics.maxLogRows)
    (busWriter busFinalWriter : Writer) (bus : Result)
    (busSuccess : prove code.program (inputOfMachine code.program memoryLog machine) busWriter = .ok (bus, busFinalWriter))
    (xi : Scalar) (writer : Writer) (result : TableRoundState)
    (success : let input := inputOfMachine code.program memoryLog machine
      tableRounds input bus ((tableForms bus xi).map Grouped.ofForm) (tableSigmas bus xi) input.layout.maxHeight
        ⟨Vector.replicate 6 none, Vector.replicate 6 one, Array.replicate input.layout.maxHeight zero,
          sum (tableSigmas bus xi).toArray, one, writer⟩ = .ok result) :
    result.ClaimCorrect (inputOfMachine code.program memoryLog machine) bus
      ((tableForms bus xi).map Grouped.ofForm) (tableSigmas bus xi) 0 := by
  obtain ⟨refines, valid, _⟩ := execute_input_complete code publicInput memoryLog fuel fits machine executed heights
  exact tableRounds_honest_claim code.program _ _ refines valid.constraints
    busWriter busFinalWriter bus busSuccess xi writer result success

end
end LeanVmSecurity.Prover.Bus
