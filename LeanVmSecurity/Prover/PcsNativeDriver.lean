/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.PcsNativeComposition

/-! Exact production entry points and their complete native phase traces. -/
set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
@[expose] public section
namespace LeanVmSecurity.Prover.PcsNative
open LeanVmSecurity.Field BF64 Bus Interaction Interaction.Oracle CompStark.Pcs
attribute [local irreducible] setup buildWeight laneRounds openWhirM CompStark.Keccak.f1600

/-- The production boundary state after the initial six lane folds and residual introduction. -/
def openingState (logN : Nat) (initial : Commitment.Initial) (table weight : Array Scalar)
    (writer : Keccak.Writer) : PhaseState :=
  ⟨logN-6, initial.rate, table, weight, writer, #[],
    #[("lane rounds", writer.stream.size)], initial.tree, 64-initial.live⟩

/-- Every successful native WHIR entry point retains an exact trace of its complete checked production ladder. -/
theorem openWhir_trace (logN : Nat) (initial : Commitment.Initial) (table weight : Array Scalar)
    (writer : Keccak.Writer) (output : WhirResult)
    (result : openWhir logN initial table weight writer = .ok output) :
    ∃ bounds : 15 ≤ logN ∧ logN ≤ 28, ∃ rates : 1 ≤ initial.rate ∧ initial.rate ≤ 4,
      ∃ final, PhaseTrace 0 (productionBoundarySchedule logN initial.rate bounds rates).counts
        (openingState logN initial table weight writer) final ∧
        output = ⟨final.writer, final.openings, final.boundaries⟩ := by
  unfold openWhir openWhirM at result
  split at result
  · rename_i bounds
    split at result
    · rename_i rates
      let counts := Instance.productionQueries ⟨initial.rate-1, by omega⟩ ⟨logN-15, by omega⟩
      let start := openingState logN initial table weight writer
      change (phaseLoop 0 counts start >>= fun final =>
        Except.ok (⟨final.writer, final.openings, final.boundaries⟩ : WhirResult)) = .ok output at result
      cases walked : phaseLoop 0 counts start with
      | error e => simp only [walked, bind, Except.bind, reduceCtorEq] at result
      | ok final =>
        simp only [walked, bind, Except.bind, Except.ok.injEq] at result
        refine ⟨bounds, rates, final, ?_, result.symm⟩
        rw [productionBoundarySchedule_counts]
        exact phaseLoop_trace 0 counts start final walked
    · change (Except.error "initial inverse rate outside the production query table" : Except String WhirResult) = .ok output at result
      cases result
  · change (Except.error "opening dimension outside the production query table" : Except String WhirResult) = .ok output at result
    cases result

/-- Every complete native combined opening enters the traced WHIR driver with its actual setup and lane folds. -/
theorem openM_trace (logN : Nat) (initial : Commitment.Initial) (stack : ByteArray)
    (points : Array PointClaim) (ringPoint : Array Scalar) (offset : Nat)
    (writer : Keccak.Writer) (output : WhirResult)
    (result : (openM (M := Id) (fun _ _ => pure ()) 1 logN initial stack points ringPoint offset writer).run =
      .ok output) :
    let prepared := setup points.size writer
    let weight := buildWeight logN points ringPoint offset prepared.1
    let lanes := laneRounds logN stack weight prepared.2
    ∃ bounds : 15 ≤ logN ∧ logN ≤ 28, ∃ rates : 1 ≤ initial.rate ∧ initial.rate ≤ 4,
      ∃ final, PhaseTrace 0 (productionBoundarySchedule logN initial.rate bounds rates).counts
        (openingState logN initial lanes.1 lanes.2.1 lanes.2.2) final ∧
        output = ⟨final.writer, final.openings, final.boundaries⟩ := by
  dsimp only
  let prepared := setup points.size writer
  let weight := buildWeight logN points ringPoint offset prepared.1
  let lanes := laneRounds logN stack weight prepared.2
  apply openWhir_trace
  unfold openM at result
  split at result
  · simp only [measuredThen, ExceptT.run_bind, ExceptT.run_liftM,
      pure_bind, map_pure] at result
    cases ready : prepareOpeningBasis logN stack points ringPoint offset prepared.1 with
    | error e =>
      dsimp only [prepared] at ready
      simp only [ready] at result
      cases result
    | ok basis =>
      dsimp only [prepared] at ready
      simp only [ready] at result
      change (openWhir logN initial lanes.1 lanes.2.1 lanes.2.2 >>= pure) = .ok output at result
      simpa only [bind_pure] using result
  · cases result

/-- Every complete blocked native fold retains both complete remaining array shapes. -/
theorem advance_blocked_sizes (vars count : Nat)
    (boundary : Array Scalar → Array Scalar → Array Scalar) (state : FoldState)
    (tableSize : state.table.size = 2^(count+vars)) (weightSize : state.weight.size = 2^(count+vars)) :
    (advance (2^vars) boundary count state).table.size = 2^vars ∧
      (advance (2^vars) boundary count state).weight.size = 2^vars := by
  induction count generalizing state with
  | zero => simpa only [advance_zero, Nat.zero_add] using And.intro tableSize weightSize
  | succ count ih =>
    rw [advance_succ]
    have shape := nextFold_size count vars boundary count state tableSize
    have same : (nextFold (2^vars) boundary count state).weight.size =
        (nextFold (2^vars) boundary count state).table.size := by
      simp only [nextFold, fold, Vector.size_toArray]
    exact ih _ shape (same.trans shape)

/-- The six native lane rounds retain the exact remaining complete Boolean tensors. -/
theorem laneRounds_sizes (vars : Nat) (stack : ByteArray) (weight : Array Scalar)
    (writer : Keccak.Writer) (weightSize : weight.size = 2^(6+vars)) :
    (laneRounds (6+vars) stack weight writer).1.size = 2^vars ∧
      (laneRounds (6+vars) stack weight writer).2.1.size = 2^vars := by
  simpa only [laneRounds, Nat.add_sub_cancel_left] using
    advance_blocked_sizes vars 6 (fun t w => round t w 1)
    (laneState (6+vars) stack weight writer) (by simp only [laneState, Array.size_ofFn]) weightSize

/-- Every successful native WHIR opening reconstructs the complete honest boundary path at its actual coins. -/
theorem openWhir_refines (logN : Nat) (initial : Commitment.Initial) (table weight : Array Scalar)
    (writer : Keccak.Writer) (output : WhirResult)
    (tableSize : table.size = 2^(logN-6)) (weightSize : weight.size = 2^(logN-6))
    (result : openWhir logN initial table weight writer = .ok output) :
    ∃ bounds : 15 ≤ logN ∧ logN ≤ 28, ∃ rates : 1 ≤ initial.rate ∧ initial.rate ≤ 4,
      ∃ final path coins,
        output = ⟨final.writer, final.openings, final.boundaries⟩ ∧
        BoundaryRun (productionBoundarySchedule logN initial.rate bounds rates) 6 0
          (openingState logN initial table weight writer) final path ∧
        path = boundaryPath (productionBoundarySchedule logN initial.rate bounds rates) 6
          (arrayTable (logN-6) weight) (arrayTable (logN-6) table) coins := by
  obtain ⟨bounds, rates, final, trace, returned⟩ := openWhir_trace logN initial table weight writer output result
  obtain ⟨path, run⟩ := trace.boundaryRun (productionBoundarySchedule logN initial.rate bounds rates)
    6 0 (openingState logN initial table weight writer) final rfl rfl tableSize weightSize
  obtain ⟨coins, same⟩ := run.refines tableSize weightSize
  exact ⟨bounds, rates, final, path, coins, returned, run, same⟩

/-- The actual initial lane block with its reconstructed complete native boundary continuation. -/
def openingPath {vars rate : Nat} (schedule : BoundarySchedule vars rate)
    (stack : ByteArray) (weight : Array Scalar) (writer : Keccak.Writer) (lambda : E)
    (next : (Compiled.whirWireTransition (schedule.full 6)).tree.ExecutionPath) :
    (Compiled.whirWireProtocol (schedule.full 6)).tree.ExecutionPath :=
  let start := laneState (6+vars) stack weight writer
  schedule.assemble 6 lambda
    (advancePath (.public .sender (Whir.Quadratic E) fun _ => Compiled.whirWireTransition (schedule.full 6))
      (2^vars) (fun t w => round t w 1) 6 (quadratic start.table start.weight (2^vars)) start
      (fun folded => ⟨quadratic folded.table folded.weight 1, next⟩))

/-- The complete native lane block and boundary continuation are the honest strategy for the supplied true initial batch. -/
theorem openingPath_refines {vars rate : Nat} (schedule : BoundarySchedule vars rate)
    (stack : ByteArray) (weight : Array Scalar) (writer : Keccak.Writer) (lambda : E)
    (claims : List (Whir.Claim E (6+vars)))
    (next : (Compiled.whirWireTransition (schedule.full 6)).tree.ExecutionPath)
    (coins : BoundaryCoins schedule) (weightSize : weight.size = 2^(6+vars))
    (batch : (Whir.batch claims lambda).weight = blockedTable 6 vars weight)
    (boundary : next = boundaryPath schedule 6
      (arrayTable vars (laneRounds (6+vars) stack weight writer).2.1)
      (arrayTable vars (laneRounds (6+vars) stack weight writer).1) coins) :
    openingPath schedule stack weight writer lambda next =
      Pcs.honestWire (schedule.full 6) (blockedTable 6 vars (laneState (6+vars) stack weight writer).table)
        claims (BoundaryCoins.prepend schedule 6 lambda
          (advanceCoins (2^vars) (fun t w => round t w 1) 6 (laneState (6+vars) stack weight writer)) coins) := by
  let start := laneState (6+vars) stack weight writer
  have size : start.table.size = 2^(6+vars) := by simp only [start, laneState, Array.size_ofFn]
  have shapes := laneRounds_sizes vars stack weight writer weightSize
  have arrays := laneRounds_tables vars stack weight writer
  have weights : arrayTable vars (laneRounds (6+vars) stack weight writer).2.1 =
      Whir.restrict (blockedTable 6 vars weight)
        (advanceCoins (2^vars) (fun t w => round t w 1) 6 start) := arrays.2
  have head := schedule.native_head (laneRounds (6+vars) stack weight writer).1
    (laneRounds (6+vars) stack weight writer).2.1 shapes.1
  have first : quadratic start.table start.weight (2^vars) =
      Pcs.blockHead 6 (blockedTable 6 vars weight) (blockedTable 6 vars start.table) :=
    blocked_round 5 vars start.table start.weight size
  unfold openingPath Pcs.honestWire
  dsimp only
  rw [advancePath_separated _ vars 6 _ _ _ size, first, honestWireAux_boundary, batch]
  rw [separatedRounds_continuation]
  conv_rhs => rw [separatedRounds_continuation]
  rw [← arrays.1, ← weights, ← head, ← boundary]
  simp only [laneRounds, Nat.add_sub_cancel_left]
  rfl

/-- Complete native lane and boundary paths inherit the unchanged ArkLib completeness predicate. -/
theorem openingPath_accepts {vars rate : Nat} (schedule : BoundarySchedule vars rate)
    (stack : ByteArray) (weight : Array Scalar) (writer : Keccak.Writer) (lambda : E)
    (claims : List (Whir.Claim E (6+vars)))
    (next : (Compiled.whirWireTransition (schedule.full 6)).tree.ExecutionPath)
    (coins : BoundaryCoins schedule) (weightSize : weight.size = 2^(6+vars))
    (batch : (Whir.batch claims lambda).weight = blockedTable 6 vars weight)
    (boundary : next = boundaryPath schedule 6
      (arrayTable vars (laneRounds (6+vars) stack weight writer).2.1)
      (arrayTable vars (laneRounds (6+vars) stack weight writer).1) coins)
    (holds : ∀ claim ∈ claims, claim.Holds (blockedTable 6 vars (laneState (6+vars) stack weight writer).table)) :
    Whir.accepts (algebraMap K E) (schedule.full 6)
      (encodeLevel (algebraMap K E) (schedule.full 6)
        (blockedTable 6 vars (laneState (6+vars) stack weight writer).table)) claims
      ((Compiled.whirProjection (schedule.full 6) (fun _ => id)).path
        (openingPath schedule stack weight writer lambda next)) = true := by
  rw [openingPath_refines schedule stack weight writer lambda claims next coins weightSize batch boundary]
  exact Pcs.honestWire_accepts _ _ _ _ holds

end LeanVmSecurity.Prover.PcsNative
