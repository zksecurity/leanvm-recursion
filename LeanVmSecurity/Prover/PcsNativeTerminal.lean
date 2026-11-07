/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.PcsNativePath

/-! The complete actual native plaintext boundary and its honest WHIR closing path. -/
set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
set_option maxRecDepth 2048
@[expose] public section
namespace LeanVmSecurity.Prover.PcsNative
open LeanVmSecurity.Field BF64 Bus Interaction Interaction.Oracle

/-- Read each native query at its original position in the actual batch. -/
def queryCoins (vars rate count : Nat) (draw : PhaseDraw) : Fin count → Fin (2^(vars+rate)) :=
  fun q => ⟨draw.positions[q.val]! % 2^(vars+rate), Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- The actual query batch has precisely the mathematical encoding weight at its native count. -/
theorem phaseDraw_batch (count : Nat) (state : PhaseState) (boundary : PhaseBoundary)
    (draw : PhaseDraw) (result : phaseDraw count state boundary = .ok draw)
    (hd : state.vars+state.rate < 64) :
    arrayTable state.vars draw.induced =
      (Whir.batch (Pcs.encodingClaims (LeanVmSecurity.Pcs.encoding state.vars state.rate hd.le)
        (arrayTable state.vars state.table) (queryCoins state.vars state.rate count draw))
        draw.lambda.toField).weight := by
  have weight := (phaseDraw_induced count state boundary draw result hd).2
  have size := phaseDraw_size count state boundary draw result
  subst count
  exact weight

/-- Every nonempty native adjacent first message is the exact complete mathematical block head. -/
theorem adjacent_blockHead (vars : Nat) (positive : 0 < vars) (table weight : Array Scalar)
    (size : table.size = 2^vars) :
    quadratic table weight 1 = Pcs.blockHead (vars := 0) vars
      (arrayTable (vars+0) weight) (arrayTable (vars+0) table) := by
  obtain ⟨n, equation⟩ : ∃ n, vars = n+1 := ⟨vars-1, by omega⟩
  subst vars
  exact adjacent_round n 0 table weight size

/-- The actual native closing state after its separately transmitted query introduction. -/
def closingState (state : PhaseState) (draw : PhaseDraw) : FoldState :=
  ⟨state.table, accumulate state.weight draw.induced draw.lambda,
    draw.writer.writeAll (round state.table draw.induced 1)⟩

/-- Reconstruct the complete terminal protocol path from the actual native plaintext, query batch and closing block. -/
def nativeLastPath (state : PhaseState) (draw : PhaseDraw) (lanes count : Nat)
    (bounds : 2 ≤ state.vars ∧ state.vars ≤ 5) (hd : state.vars+state.rate < 64) :
    (Compiled.whirWireTransition
      ((BoundarySchedule.last state.vars state.rate count bounds hd).full lanes)).tree.ExecutionPath :=
  ⟨arrayTable state.vars state.table, queryCoins state.vars state.rate count draw, draw.lambda.toField,
    advancePath .done 1 (fun _ _ => #[]) state.vars (quadratic state.table draw.induced 1)
      (closingState state draw) (fun _ => PUnit.unit)⟩

/-- Every actual terminal boundary is the entire honest wire closing strategy at its actual sampled coins. -/
theorem nativeLastPath_refines (state : PhaseState) (boundary : PhaseBoundary) (draw : PhaseDraw)
    (lanes count : Nat) (bounds : 2 ≤ state.vars ∧ state.vars ≤ 5) (hd : state.vars+state.rate < 64)
    (result : phaseDraw count state boundary = .ok draw)
    (tableSize : state.table.size = 2^state.vars) (weightSize : state.weight.size = 2^state.vars) :
    nativeLastPath state draw lanes count bounds hd =
      boundaryPath (.last state.vars state.rate count bounds hd) lanes
        (arrayTable state.vars state.weight) (arrayTable state.vars state.table)
        (queryCoins state.vars state.rate count draw, draw.lambda.toField,
          advanceCoins 1 (fun _ _ => #[]) state.vars (closingState state draw)) := by
  have batch := phaseDraw_batch count state boundary draw result hd
  have first := adjacent_blockHead state.vars (by omega) state.table draw.induced tableSize
  have full : arrayTable state.vars (closingState state draw).weight =
      (Whir.batch (CompStark.Pcs.finalClaims (LeanVmSecurity.Pcs.encoding state.vars state.rate hd.le)
        (algebraMap K E) (arrayTable state.vars state.weight) (arrayTable state.vars state.table)
        (queryCoins state.vars state.rate count draw)) draw.lambda.toField).weight := by
    rw [Pcs.finalClaims_batch_weight, ← batch]
    exact arrayTable_accumulate state.vars state.weight draw.induced draw.lambda weightSize
  simp only [nativeLastPath, boundaryPath]
  rw [advancePath_adjacent_separated .done 0 state.vars _ _ _ tableSize]
  rw [first]
  simp only [Nat.add_zero]
  rw [batch, full]
  rfl

/-- The actual native closing writer contains exactly every scalar of its reconstructed terminal path. -/
theorem closingState_serializes (state : PhaseState) (draw : PhaseDraw) (positive : 0 < state.vars) :
    fieldStream (advance 1 (fun _ _ => #[]) state.vars (closingState state draw)).writer =
      fieldStream draw.writer ++ pathScalars .done state.vars
        (advancePath .done 1 (fun _ _ => #[]) state.vars (quadratic state.table draw.induced 1)
          (closingState state draw) (fun _ => PUnit.unit)) := by
  have start : fieldStream (closingState state draw).writer = fieldStream draw.writer ++
      quadraticScalars (quadratic state.table draw.induced 1) := by
    simp only [closingState, fieldStream_writeAll, round_scalars]
  generalize dimension : state.vars = vars at *
  cases vars with
  | zero => omega
  | succ count =>
    have result := advance_serializes .done 1 (fun _ _ => #[]) count
      (quadratic state.table draw.induced 1) (closingState state draw) (fun _ => PUnit.unit)
      (fieldStream draw.writer) start
    simpa only [List.map_nil, List.append_nil] using result

/-- The complete actual terminal phase writes its reconstructed closing path in exact scalar order. -/
theorem phaseFinish_last_serializes (level : Nat) (state : PhaseState) (boundary : PhaseBoundary)
    (draw : PhaseDraw) (terminal : state.vars ≤ 5) (positive : 0 < state.vars) :
    fieldStream (phaseFinish level state boundary draw).writer =
      fieldStream draw.writer ++ pathScalars .done state.vars
        (advancePath .done 1 (fun _ _ => #[]) state.vars (quadratic state.table draw.induced 1)
          (closingState state draw) (fun _ => PUnit.unit)) := by
  simp only [phaseFinish, terminal, ↓reduceIte]
  exact closingState_serializes state draw positive

/-- The actual query and batching squeezes preserve the authored scalar stream after grinding. -/
theorem phaseDraw_stream (count : Nat) (state : PhaseState) (boundary : PhaseBoundary)
    (draw : PhaseDraw) (result : phaseDraw count state boundary = .ok draw) :
    fieldStream draw.writer = fieldStream draw.grinded := by
  rw [(phaseDraw_success count state boundary draw result).2.2.2.1]
  simp only [fieldStream_sample, queries, fieldStream_sampleMany]

/-- A successful native grind appends precisely its chosen nonce to the authored scalar stream. -/
theorem grind_stream (writer next : Keccak.Writer) (result : grind writer = .ok next) :
    ∃ nonce : Nat, fieldStream next = fieldStream writer ++ [(base ⟨nonce.toUInt64⟩).toField] := by
  unfold grind at result
  cases hg : PcsTransport.grind 17 writer.state with
  | none => simp only [hg, reduceCtorEq] at result
  | some hit =>
    rcases hit with ⟨nonce, squeezed⟩
    simp only [hg, pure, Except.pure, Except.ok.injEq] at result
    subst next
    refine ⟨nonce, ?_⟩
    simp only [fieldStream, Array.toList_push, List.map_append, List.map_cons, List.map_nil]

end LeanVmSecurity.Prover.PcsNative
