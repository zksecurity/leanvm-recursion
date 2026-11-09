/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.PcsNativeSuccessor

/-! Complete native boundary runs and their honest protocol interpretations. -/
set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
set_option maxRecDepth 4096
@[expose] public section
namespace LeanVmSecurity.Prover.PcsNative
open LeanVmSecurity.Field BF64 Bus Interaction Interaction.Oracle CompStark.Pcs

/-- Interpret a retained successor codeword in the exact protocol oracle type. -/
def successorWord {vars rate : Nat} (schedule : BoundarySchedule vars rate)
    (encoded : BF64.Packed.Buffer (2^(vars+rate)*(3*16))) :
    Whir.oracleMessage E (schedule.full 4) := by
  cases schedule <;> exact Whir.fullWord (fun x u =>
    AdditiveNTT.Packed.extensionLaneView encoded (LeanVmSecurity.Pcs.cubeIndex 4 u) x)

/-- Every successful native successor commitment carries the complete protocol oracle. -/
theorem successorWord_refines {vars rate : Nat} (schedule : BoundarySchedule vars rate)
    (table : Array Scalar) (level : ExtensionLevel)
    (result : commitExtension vars rate table = .ok level) :
    ∃ encoded : BF64.Packed.Buffer (2^(vars+rate)*(3*16)),
      level = ⟨vars, rate, encoded, level.tree⟩ ∧
      successorWord schedule encoded = encodeLevel (algebraMap K E) (schedule.full 4)
        (arrayTable (4+vars) table) := by
  obtain ⟨hd, encoded, tree, same, _, word, _⟩ := commitExtension_refines vars rate table level result
  refine ⟨encoded, ?_, ?_⟩
  · rw [same]
  · cases schedule <;> exact congrArg Whir.fullWord word

/-- Reconstruct the actual terminal plaintext and closing rounds at an indexed boundary. -/
def terminalPath (vars rate count lanes : Nat) (bounds : 2 ≤ vars ∧ vars ≤ 5)
    (hd : vars+rate < 64) (state : PhaseState) (draw : PhaseDraw) :
    (Compiled.whirWireTransition ((BoundarySchedule.last vars rate count bounds hd).full lanes)).tree.ExecutionPath :=
  ⟨arrayTable vars state.table, queryCoins vars rate count draw, draw.lambda.toField,
    advancePath .done 1 (fun _ _ => #[]) vars (quadratic state.table draw.induced 1)
      (closingState state draw) (fun _ => PUnit.unit)⟩

/-- Native terminal reconstruction agrees with its complete honest boundary path. -/
theorem terminalPath_refines (vars rate count lanes : Nat) (bounds : 2 ≤ vars ∧ vars ≤ 5)
    (hd : vars+rate < 64) (state : PhaseState) (boundary : PhaseBoundary) (draw : PhaseDraw)
    (dimension : state.vars = vars) (rates : state.rate = rate)
    (result : phaseDraw count state boundary = .ok draw)
    (tableSize : state.table.size = 2^vars) (weightSize : state.weight.size = 2^vars) :
    terminalPath vars rate count lanes bounds hd state draw =
      boundaryPath (.last vars rate count bounds hd) lanes (arrayTable vars state.weight)
        (arrayTable vars state.table) (queryCoins vars rate count draw, draw.lambda.toField,
          advanceCoins 1 (fun _ _ => #[]) vars (closingState state draw)) := by
  subst vars
  subst rate
  exact nativeLastPath_refines state boundary draw lanes count bounds hd result tableSize weightSize

/-- The complete typed path retained from actual native phase data and complete successor codewords. -/
inductive BoundaryRun : {vars rate : Nat} → (schedule : BoundarySchedule vars rate) →
    (lanes level : Nat) → PhaseState → PhaseState →
    (Compiled.whirWireTransition (schedule.full lanes)).tree.ExecutionPath → Prop
  /-- A terminal run transmits its actual plaintext, sampled queries and closing block. -/
  | last (vars rate count lanes level : Nat) (bounds : 2 ≤ vars ∧ vars ≤ 5) (hd : vars+rate < 64)
      (state : PhaseState) (boundary : PhaseBoundary) (draw : PhaseDraw)
      (dimension : state.vars = vars) (rates : state.rate = rate)
      (boundary_ok : phaseBoundary level state = .ok boundary)
      (draw_ok : phaseDraw count state boundary = .ok draw) :
      BoundaryRun (.last vars rate count bounds hd) lanes level state (phaseFinish level state boundary draw)
        (terminalPath vars rate count lanes bounds hd state draw)
  /-- A nonterminal run retains the committed oracle and recurses after its actual four folds. -/
  | more (vars rate count lanes level : Nat) (lower : 2 ≤ vars) (nonterminal : 5 < 4+vars)
      (hd : 4+vars+rate < 64) (schedule : BoundarySchedule vars (rate+3))
      (state final : PhaseState) (boundary : PhaseBoundary) (draw : PhaseDraw)
      (encoded : BF64.Packed.Buffer (2^(vars+(rate+3))*(3*16)))
      (next : (Compiled.whirWireTransition (schedule.full 4)).tree.ExecutionPath)
      (dimension : state.vars = 4+vars) (rates : state.rate = rate)
      (boundary_ok : phaseBoundary level state = .ok boundary)
      (draw_ok : phaseDraw count state boundary = .ok draw)
      (committed : commitExtension vars (rate+3) state.table =
        .ok ⟨vars, rate+3, encoded, boundary.nextTree⟩)
      (rest : BoundaryRun schedule 4 (level+1) (phaseFinish level state boundary draw) final next) :
      BoundaryRun (.more vars rate count lower nonterminal hd schedule) lanes level state final
        (nativeMorePath vars rate count lanes lower nonterminal hd schedule state boundary draw
          (successorWord schedule encoded) next)

/-- Every indexed native phase trace reconstructs its full typed path from its actual data. -/
theorem PhaseTrace.boundaryRun {vars rate : Nat} (schedule : BoundarySchedule vars rate)
    (lanes level : Nat) (state final : PhaseState)
    (dimension : state.vars = vars) (rates : state.rate = rate)
    (tableSize : state.table.size = 2^vars) (weightSize : state.weight.size = 2^vars)
    (trace : PhaseTrace level schedule.counts state final) :
    ∃ path, BoundaryRun schedule lanes level state final path := by
  induction schedule generalizing lanes level state final with
  | last vars rate count bounds hd =>
    cases trace with
    | cons _ _ _ _ boundary draw _ hb hdraw rest =>
      cases rest
      exact ⟨_, .last vars rate count lanes level bounds hd state boundary draw dimension rates hb hdraw⟩
  | more vars rate count lower nonterminal hd schedule ih =>
    cases trace with
    | cons _ _ _ _ boundary draw _ hb hdraw rest =>
      have notLast : ¬ state.vars ≤ 5 := by omega
      have sizes := phaseFinish_more_tables vars level state boundary draw dimension notLast tableSize weightSize
      obtain ⟨next, run⟩ := ih 4 (level+1) (phaseFinish level state boundary draw) final
        sizes.1 (sizes.2.1.trans (by rw [rates])) sizes.2.2.1 sizes.2.2.2.1 rest
      obtain ⟨committed, hc, boundary_eq⟩ := phaseBoundary_more level state boundary notLast hb
      have commit : commitExtension vars (rate+3) state.table = .ok committed := by
        simpa only [dimension, rates, Nat.add_sub_cancel_left] using hc
      obtain ⟨encoded, same, _⟩ := successorWord_refines schedule state.table committed commit
      have tree_eq : boundary.nextTree = committed.tree := by rw [boundary_eq]
      have exactCommit : commitExtension vars (rate+3) state.table =
          .ok ⟨vars, rate+3, encoded, boundary.nextTree⟩ := by
        rw [commit, tree_eq, ← same]
      exact ⟨_, .more vars rate count lanes level lower nonterminal hd schedule state final boundary draw
        encoded next dimension rates hb hdraw exactCommit run⟩

/-- A native codeword retained by an exact successful commitment is its mathematical successor oracle. -/
theorem successorWord_exact {vars rate : Nat} (schedule : BoundarySchedule vars rate)
    (table : Array Scalar) (encoded : BF64.Packed.Buffer (2^(vars+rate)*(3*16)))
    (tree : CompStark.Keccak.Merkle.Subtree)
    (result : commitExtension vars rate table = .ok ⟨vars, rate, encoded, tree⟩) :
    successorWord schedule encoded = encodeLevel (algebraMap K E) (schedule.full 4)
      (arrayTable (4+vars) table) := by
  obtain ⟨hd, encoded', tree', same, _, word, _⟩ := commitExtension_refines vars rate table _ result
  cases same
  cases schedule <;> exact congrArg Whir.fullWord word

/-- Every complete native boundary run is the honest production strategy at its own actual verifier coins. -/
theorem BoundaryRun.refines {vars rate : Nat} {schedule : BoundarySchedule vars rate}
    {lanes level : Nat} {state final : PhaseState}
    {path : (Compiled.whirWireTransition (schedule.full lanes)).tree.ExecutionPath}
    (run : BoundaryRun schedule lanes level state final path)
    (tableSize : state.table.size = 2^vars) (weightSize : state.weight.size = 2^vars) :
    ∃ coins, path = boundaryPath schedule lanes (arrayTable vars state.weight)
      (arrayTable vars state.table) coins := by
  induction run with
  | last vars rate count lanes level bounds hd state boundary draw dimension rates hb hdraw =>
    exact ⟨(queryCoins vars rate count draw, draw.lambda.toField,
      advanceCoins 1 (fun _ _ => #[]) vars (closingState state draw)),
      terminalPath_refines vars rate count lanes bounds hd state boundary draw dimension rates
        hdraw tableSize weightSize⟩
  | more vars rate count lanes level lower nonterminal hd schedule state final boundary draw
      encoded next dimension rates hb hdraw hc rest ih =>
    have notLast : ¬ state.vars ≤ 5 := by omega
    have sizes := phaseFinish_more_tables vars level state boundary draw dimension notLast tableSize weightSize
    obtain ⟨coins, next_eq⟩ := ih sizes.2.2.1 sizes.2.2.2.1
    have finish_table : (phaseFinish level state boundary draw).table =
        (advance 1 (fun t w => round t w 1) 4 (successorState state boundary draw)).table := by
      simp only [phaseFinish, notLast, ↓reduceIte]
      rfl
    have finish_weight : (phaseFinish level state boundary draw).weight =
        (advance 1 (fun t w => round t w 1) 4 (successorState state boundary draw)).weight := by
      simp only [phaseFinish, notLast, ↓reduceIte]
      rfl
    rw [finish_table, finish_weight] at next_eq
    rw [next_eq]
    exact ⟨_, nativeMorePath_refines vars rate count lanes level lower nonterminal hd schedule
      state boundary draw dimension rates hb hdraw tableSize weightSize
      (successorWord schedule encoded) (successorWord_exact schedule state.table encoded boundary.nextTree hc) coins⟩

end LeanVmSecurity.Prover.PcsNative
