/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compose.MaskedMle
public import LeanVmSecurity.Compose.Protocol
public import LeanVmSecurity.Protocol.TableBatchBadEvents
public import LeanVmSecurity.Protocol.GrandProductDecision

/-! Candidate events for cubic table rounds with their shared-coordinate Keccak rider. -/

@[expose] public section
namespace LeanVmSecurity.Compose
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp
open scoped ENNReal

/-- The table's static side conditions are finite shape and column-evaluation checks. -/
instance {prog : Program} (l : Layout) (bus : Bus.Output) (q : Stack prog) :
    Decidable (TableSumcheck.sideRelation l bus q) := by
  unfold TableSumcheck.sideRelation ColumnClaim.Holds
  infer_instance

/-- A cubic residual is an executable Boolean-suffix sum. -/
instance {prog : Program} (l : Layout) (bus : Bus.Output) (xi : E) (draws : List E)
    (current : E) (q : Stack prog) : Decidable (TableSumcheck.reduced l bus xi draws current q) := by
  unfold TableSumcheck.reduced
  infer_instance

/-- The scalar table relation has a finite decision. -/
instance {prog : Program} (l : Layout) (bus : Bus.Output) (xi : E) (draws : List E)
    (current : E) (active : Bool) (q : Stack prog) :
    Decidable (TableSumcheck.roundRelation l bus xi draws current active q) := by
  unfold TableSumcheck.roundRelation
  infer_instance

/-- One fixed candidate repairs a cubic residual or its shared Keccak rider at the sampled coordinate. -/
def BadTableCandidate {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (bus : Bus.Output) (xi : E) (draws : List E)
    (current : E) (active : Bool) (message : TableSumcheck.Message)
    (fixed : Whir.Table K M) (r : E) : Prop :=
  ¬ (TableSumcheck.roundRelation layout bus xi draws current active (stack.interpret fixed) ∧
    keccakRider stack draws fixed) ∧
  TableSumcheck.roundRelation layout bus xi (draws ++ [r])
    (TableSumcheck.messageOps.evaluate current message r)
    (active && TableSumcheck.messageOps.accept current message) (stack.interpret fixed) ∧
  keccakRider stack (draws ++ [r]) fixed

/-- Both parts of the shared-coordinate event are computable finite checks. -/
instance {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (bus : Bus.Output) (xi : E) (draws : List E)
    (current : E) (active : Bool) (message : TableSumcheck.Message) (fixed : Whir.Table K M) (r : E) :
    Decidable (BadTableCandidate stack bus xi draws current active message fixed r) := by
  unfold BadTableCandidate
  infer_instance

/-- Simultaneously repairing the scalar and rider obligations costs the maximum of their degree bounds. -/
theorem prob_badTableCandidate_le {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (bus : Bus.Output) (xi : E) (draws : List E)
    (current : E) (active : Bool) (message : TableSumcheck.Message) (fixed : Whir.Table K M)
    (remaining : draws.length < layout.maxHeight) :
    Pr{let r ←$ᵗ E}[BadTableCandidate stack bus xi draws current active message fixed r] ≤ overE 3 := by
  classical
  by_cases source : TableSumcheck.roundRelation layout bus xi draws current active (stack.interpret fixed)
  · refine (prEvent_mono _ _ (fun r => ¬ keccakRider stack draws fixed ∧
        keccakRider stack (draws ++ [r]) fixed)
        (fun r bad => ⟨fun old => bad.1 ⟨source, old⟩, bad.2.2⟩)).trans ?_
    exact (keccakRider_local_le stack draws fixed remaining).trans
      (by unfold overE; exact ENNReal.div_le_div_right (by norm_num) _)
  · let count := layout.maxHeight - draws.length - 1
    have length : draws.length + (count + 1) = layout.maxHeight := by omega
    have bound := TableSumcheck.round_local_le layout bus (stack.interpret fixed) xi count
      draws current active message length
    simp only [Sumcheck.Interaction.Knowledge.nextChallenge,
      show TableSumcheck.messageOps.accept current message = true from rfl,
      ↓reduceIte, prEvent_map] at bound
    rw [SampleableType.prEvent_uniformSample_inst_irrel
      LeanVmSecurity.Protocol.instSampleableTypeE RingSwitch.sampleableE] at bound
    refine (prEvent_mono _ _ _ ?_).trans bound
    intro r bad
    exact ⟨stack.interpret fixed, (fun good => source good.2), rfl,
      (congrFun (TableSumcheck.roundsLabels_input_eq layout bus xi count
        (draws ++ [r]) (TableSumcheck.messageOps.evaluate current message r)
        (active && TableSumcheck.messageOps.accept current message)) _).mpr bad.2.1⟩

/-- A physical table escape yields the fixed candidate event, including the shared rider. -/
theorem table_round_escape_subset {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (bus : Bus.Output) (xi : E)
    (fixed : Whir.Table K M) (count : ℕ) (draws : List E) (current : E) (active : Bool)
    (message : TableSumcheck.Message) (r : E)
    (escape : RoundExtractor.badChallenge
      ((ListLift.boundExtractor fixed
        (tableRoundsLabels stack input bus xi (count + 1) draws current active) message).2.2) (some r)) :
    BadTableCandidate stack bus xi draws current active message fixed r := by
  obtain ⟨q, wrong, good⟩ := escape
  change Whir.Table K M at q
  change ListLift.input (ListLift.map (fun predicate q => q = fixed ∧ predicate q)
    (tableRoundsLabels stack input bus xi count (draws ++ [r])
      (TableSumcheck.messageOps.evaluate current message r)
      (active && TableSumcheck.messageOps.accept current message))) q at good
  rw [ListLift.input_map, input_tableRoundsLabels] at good
  obtain ⟨rfl, core, boundary, rider⟩ := good
  refine ⟨?_, core, rider⟩
  intro old
  exact wrong ⟨rfl, old.1, boundary, old.2⟩

end LeanVmSecurity.Compose
