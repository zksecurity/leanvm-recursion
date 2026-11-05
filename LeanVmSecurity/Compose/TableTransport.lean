/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compose.TableEndpoint

/-! The cubic certificate transport with its shared-coordinate Keccak rider. -/

set_option Elab.async false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

@[expose] public section
namespace LeanVmSecurity.Compose

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp

attribute [local instance 2000] LeanVmSecurity.Protocol.instSampleableTypeE

noncomputable section

/-- The obligations framed through the bus while its own certificate reduces balance and AIR riders. -/
def busFrame {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (q : Whir.Table K M) : Prop :=
  (stack.interpret q).execution.PublicBoundary input ∧
    Keccak.Gkr.InputRelation (ofK g) (stack.outputs q) (stack.bits q)

/-- Cubic round labels carry the extra multilinear Keccak rider on their actual shared coordinates. -/
def tableRoundsLabels {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (bus : Bus.Output) (xi : E) :
    (count : ℕ) → List E → E → Bool →
      ListLift.Labels (Whir.Table K M) (TableSumcheck.roundsProtocol count).tree
  | 0, draws, current, active =>
      ⟨fun q => TableSumcheck.roundRelation layout bus xi draws current active (stack.interpret q) ∧
        (stack.interpret q).execution.PublicBoundary input ∧ keccakRider stack draws q,
        fun values => tableEndpoint stack input (some
          ⟨bus, TableSumcheck.finalClaims layout draws.reverse values,
            active && decide (TableSumcheck.formula prog layout bus xi draws.reverse values = current)⟩)⟩
  | count + 1, draws, current, active =>
      ⟨fun q => TableSumcheck.roundRelation layout bus xi draws current active (stack.interpret q) ∧
        (stack.interpret q).execution.PublicBoundary input ∧ keccakRider stack draws q,
        fun message =>
          ⟨fun q => TableSumcheck.roundRelation layout bus xi draws current active (stack.interpret q) ∧
            (stack.interpret q).execution.PublicBoundary input ∧ keccakRider stack draws q,
            fun
            | none => fun _ => False
            | some r => tableRoundsLabels stack input bus xi count (draws ++ [r])
                (TableSumcheck.messageOps.evaluate current message r)
                (active && TableSumcheck.messageOps.accept current message)⟩⟩

/-- Table samplers following a rejected bus prefix terminate at the first round challenge. -/
def rejectedTableRounds : (count : ℕ) → RoundExtractor.ChallengeSchedule
    (TableSumcheck.roundsProtocol count).tree (TableSumcheck.roundsProtocol count).roles
  | 0 => ⟨PUnit.unit, fun _ => PUnit.unit⟩
  | count + 1 => fun _ => ⟨⟨pure none, overE 3⟩, fun
      | none => PUnit.unit
      | some _ => rejectedTableRounds count⟩

/-- The current table-round label is the scalar relation with both framed obligations. -/
theorem input_tableRoundsLabels {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (bus : Bus.Output) (xi : E)
    (count : ℕ) (draws : List E) (current : E) (active : Bool) :
    ListLift.input (tableRoundsLabels stack input bus xi count draws current active) =
      fun q => TableSumcheck.roundRelation layout bus xi draws current active (stack.interpret q) ∧
        (stack.interpret q).execution.PublicBoundary input ∧ keccakRider stack draws q := by
  cases count <;> rfl

/-- The final column message preserves the source scalar relation and both framed obligations. -/
theorem tableRounds_retained_preserving {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (bus : Bus.Output) (xi : E)
    (fixed : Whir.Table K M) (count : ℕ) (draws : List E) (current : E) (active : Bool)
    (length : draws.length + count = layout.maxHeight) :
    (ListLift.retained (ListLift.map (fun predicate q => q = fixed ∧ predicate q)
      (tableRoundsLabels stack input bus xi count draws current active))).IsProverPreserving
        (TableSumcheck.roundsProtocol count).roles := by
  induction count generalizing draws current active with
  | zero =>
      refine ⟨?_, fun _ => trivial⟩
      intro values _ q good
      change Whir.Table K M at q
      change q = fixed ∧ tableEndpoint stack input (some
        ⟨bus, TableSumcheck.finalClaims layout draws.reverse values,
          active && decide (TableSumcheck.formula prog layout bus xi draws.reverse values = current)⟩) q at good
      obtain ⟨source, boundary, rider⟩ := (table_final_iff stack input bus draws (by omega)
        values _ q).mp good.2
      have known := (TableSumcheck.rounds_prover_preserving layout bus xi (stack.interpret fixed)
        0 draws current active length).1 values rfl (stack.interpret q) ⟨congrArg stack.interpret good.1, source⟩
      exact ⟨good.1, known.2, boundary, rider⟩
  | succ count ih =>
      refine ⟨fun _ _ good => good, fun message => ⟨?_, ?_⟩⟩
      · intro _ impossible
        cases impossible
      · intro choice
        cases choice with
        | none => trivial
        | some r =>
            apply ih
            simp only [List.length_append, List.length_singleton]
            omega

/-- Rejection leaves no rider event; an accepted compressed message samples one actual shared coordinate. -/
theorem tableRider_option_le {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (draws : List E) (q : Whir.Table K M)
    (current : E) (message : TableSumcheck.Message) (remaining : draws.length < layout.maxHeight) :
    Pr{let choice ← Sumcheck.Interaction.Knowledge.nextChallenge TableSumcheck.messageOps current message}[
      ∃ r, choice = some r ∧ ¬ keccakRider stack draws q ∧ keccakRider stack (draws ++ [r]) q] ≤ overE 1 := by
  classical
  by_cases accepted : TableSumcheck.messageOps.accept current message = true
  · rw [Sumcheck.Interaction.Knowledge.nextChallenge, accepted, ite_eq_left rfl, prEvent_map]
    have bound := keccakRider_local_le stack draws q remaining
    rw [SampleableType.prEvent_uniformSample_inst_irrel RingSwitch.sampleableE
      LeanVmSecurity.Protocol.instSampleableTypeE] at bound
    simpa only [Option.some.injEq, exists_eq_left'] using bound
  · rw [Sumcheck.Interaction.Knowledge.nextChallenge, ite_eq_right accepted, prEvent_pure]
    simp only [reduceCtorEq, false_and, exists_false, ↓reduceIte, zero_le]

/-- At a fixed candidate a false cubic relation dominates; otherwise only the false affine rider can escape. -/
theorem tableRounds_local_le {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (bus : Bus.Output) (xi : E)
    (fixed : Whir.Table K M) (count : ℕ) (draws : List E) (current : E) (active : Bool)
    (message : TableSumcheck.Message) (length : draws.length + (count + 1) = layout.maxHeight) :
    Pr{let choice ← Sumcheck.Interaction.Knowledge.nextChallenge TableSumcheck.messageOps current message}[
      RoundExtractor.badChallenge
        ((ListLift.retained (ListLift.map (fun predicate q => q = fixed ∧ predicate q)
          (tableRoundsLabels stack input bus xi (count + 1) draws current active)) message).2.2) choice] ≤ overE 3 := by
  classical
  let event := fun choice => RoundExtractor.badChallenge
    ((ListLift.retained (ListLift.map (fun predicate q => q = fixed ∧ predicate q)
      (tableRoundsLabels stack input bus xi (count + 1) draws current active)) message).2.2) choice
  have unpack (choice : Option E) (bad : event choice) :
      ∃ r, choice = some r ∧ ¬ (TableSumcheck.roundRelation layout bus xi draws current active
        (stack.interpret fixed) ∧ (stack.interpret fixed).execution.PublicBoundary input ∧ keccakRider stack draws fixed) ∧
        TableSumcheck.roundRelation layout bus xi (draws ++ [r])
          (TableSumcheck.messageOps.evaluate current message r)
          (active && TableSumcheck.messageOps.accept current message) (stack.interpret fixed) ∧
        (stack.interpret fixed).execution.PublicBoundary input ∧ keccakRider stack (draws ++ [r]) fixed := by
    obtain ⟨q, absent, good⟩ := bad
    change Whir.Table K M at q
    cases choice with
    | none => exact False.elim good.2
    | some r =>
        change ListLift.input (ListLift.map (fun predicate q => q = fixed ∧ predicate q) (tableRoundsLabels stack input bus xi count (draws ++ [r])
          (TableSumcheck.messageOps.evaluate current message r)
          (active && TableSumcheck.messageOps.accept current message))) q at good
        rw [ListLift.input_map, input_tableRoundsLabels] at good
        obtain ⟨rfl, known⟩ := good
        exact ⟨r, rfl, fun known => absent ⟨rfl, known⟩, known⟩
  by_cases source : TableSumcheck.roundRelation layout bus xi draws current active (stack.interpret fixed)
  · apply le_trans (prEvent_mono _ _ (fun choice => ∃ r, choice = some r ∧
        ¬ keccakRider stack draws fixed ∧ keccakRider stack (draws ++ [r]) fixed) ?_)
    · have degree : overE 1 ≤ overE 3 := by
        unfold overE
        exact ENNReal.div_le_div_right (by norm_num) _
      exact (tableRider_option_le stack draws fixed current message (by omega)).trans degree
    · intro choice bad
      obtain ⟨r, equal, absent, _, boundary, rider⟩ := unpack choice bad
      exact ⟨r, equal, fun old => absent ⟨source, boundary, old⟩, rider⟩
  · apply le_trans (prEvent_mono _ _ _ ?_) (TableSumcheck.round_local_le layout bus (stack.interpret fixed)
      xi count draws current active message length)
    intro choice bad
    obtain ⟨r, rfl, _, known, _, _⟩ := unpack choice bad
    refine ⟨stack.interpret fixed, fun old => source old.2, rfl, ?_⟩
    change Retained.input (TableSumcheck.roundsLabels layout bus xi count (draws ++ [r])
      (TableSumcheck.messageOps.evaluate current message r)
      (active && TableSumcheck.messageOps.accept current message)) (stack.interpret fixed)
    rw [TableSumcheck.roundsLabels_input_eq]
    exact known

/-- All remaining cubic rounds inherit the degree-three maximum bound, including the shared rider. -/
theorem tableRounds_retained_bounded {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (bus : Bus.Output) (xi : E)
    (fixed : Whir.Table K M) (count : ℕ) (draws : List E) (current : E) (active : Bool)
    (length : draws.length + count = layout.maxHeight) :
    (ListLift.retained (ListLift.map (fun predicate q => q = fixed ∧ predicate q)
      (tableRoundsLabels stack input bus xi count draws current active))).IsLocallyBounded
        (TableSumcheck.roundsProtocol count).roles (TableSumcheck.roundsChallenges count current) := by
  induction count generalizing draws current active with
  | zero => intro values; trivial
  | succ count ih =>
      intro message
      refine ⟨?_, ?_⟩
      · rw [_root_.RoundByRound.GameFamily.isBounded_iff]
        intro _ _
        exact tableRounds_local_le stack input bus xi fixed count draws current active message length
      · intro choice
        cases choice with
        | none => trivial
        | some r =>
            apply ih
            simp only [List.length_append, List.length_singleton]
            omega

/-- The table adapter starts from the bus endpoint, public boundary and fixed Keccak input relation. -/
def tableLabels {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (bus : Bus.Output) :
    ListLift.Labels (Whir.Table K M) (TableSumcheck.protocol layout).tree :=
  ⟨fun q => Bus.Terminal layout bus (stack.interpret q) ∧ busFrame stack input q,
    fun xi => tableRoundsLabels stack input bus xi layout.maxHeight [] (TableSumcheck.target bus xi) bus.active⟩

/-- The xi move is a receiver move and the remaining table messages preserve the physical candidate. -/
theorem table_retained_preserving {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (bus : Bus.Output) (fixed : Whir.Table K M) :
    (ListLift.retained (ListLift.map (fun predicate q => q = fixed ∧ predicate q)
      (tableLabels stack input bus))).IsProverPreserving (TableSumcheck.protocol layout).roles := by
  refine ⟨?_, fun xi => tableRounds_retained_preserving stack input bus xi fixed _ [] _ _ (by simp only [List.length_nil, Nat.zero_add])⟩
  intro _ impossible
  cases impossible

/-- A xi escape of the physical adapter is an escape of the component's bus-debt batch. -/
theorem table_xi_bad_subset {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (bus : Bus.Output)
    (fixed : Whir.Table K M) (xi : E) :
    RoundExtractor.badChallenge (ListLift.retained (ListLift.map (fun predicate q => q = fixed ∧ predicate q)
      (tableLabels stack input bus))) xi →
      RoundExtractor.badChallenge (TableSumcheck.extractor layout bus (stack.interpret fixed)) xi := by
  rintro ⟨q, absent, good⟩
  change Whir.Table K M at q
  change ListLift.input (ListLift.map (fun predicate q => q = fixed ∧ predicate q)
    (tableRoundsLabels stack input bus xi layout.maxHeight [] (TableSumcheck.target bus xi) bus.active)) q at good
  rw [ListLift.input_map, input_tableRoundsLabels] at good
  refine ⟨stack.interpret q, ?_, congrArg stack.interpret good.1, ?_⟩
  · rintro ⟨_, source⟩
    exact absent ⟨good.1, source, good.2.2.1, (keccakRider_nil_iff stack q).mp good.2.2.2⟩
  · change Retained.input (TableSumcheck.roundsLabels layout bus xi layout.maxHeight []
      (TableSumcheck.target bus xi) bus.active) (stack.interpret q)
    rw [TableSumcheck.roundsLabels_input_eq]
    exact good.2.1

/-- Xi keeps its component bound; each later table challenge pays the maximum degree three. -/
theorem table_retained_bounded {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (bus : Bus.Output) (fixed : Whir.Table K M) :
    (ListLift.retained (ListLift.map (fun predicate q => q = fixed ∧ predicate q)
      (tableLabels stack input bus))).IsLocallyBounded
        (TableSumcheck.protocol layout).roles (TableSumcheck.challenges layout bus) := by
  refine ⟨?_, fun xi => tableRounds_retained_bounded stack input bus xi fixed _ [] _ _ (by simp only [List.length_nil, Nat.zero_add])⟩
  rw [_root_.RoundByRound.GameFamily.isBounded_iff]
  intro _ _
  exact (prEvent_mono _ _ _ (table_xi_bad_subset stack input bus fixed)).trans
    (TableSumcheck.xi_local_le layout bus (stack.interpret fixed))

/-- Equality binding at the authored root preserves the table adapter's prover laws. -/
theorem table_preserving {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (bus : Bus.Output) (fixed : Whir.Table K M) :
    (ListLift.boundExtractor fixed (tableLabels stack input bus)).IsProverPreserving
      (TableSumcheck.protocol layout).roles :=
  RoundExtractor.isProverPreserving_changeInputState
    (ListLift.retained (ListLift.map (fun predicate q => q = fixed ∧ predicate q) (tableLabels stack input bus)))
    (ListLift.bound fixed (ListLift.input (tableLabels stack input bus))) (Equiv.refl _)
    (fun q => by rw [ListLift.input_map]; exact Iff.rfl) _
    (table_retained_preserving stack input bus fixed)

/-- Equality binding preserves the authored table challenge schedule and degree bounds. -/
theorem table_bounded {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (bus : Bus.Output) (fixed : Whir.Table K M) :
    (ListLift.boundExtractor fixed (tableLabels stack input bus)).IsLocallyBounded
      (TableSumcheck.protocol layout).roles (TableSumcheck.challenges layout bus) :=
  RoundExtractor.isLocallyBounded_changeInputState
    (ListLift.retained (ListLift.map (fun predicate q => q = fixed ∧ predicate q) (tableLabels stack input bus)))
    (ListLift.bound fixed (ListLift.input (tableLabels stack input bus))) (Equiv.refl _)
    (fun q => by rw [ListLift.input_map]; exact Iff.rfl) _ _
    (table_retained_bounded stack input bus fixed)

/-- The table round parser and authored terminal labels identify the same endpoint, including rejection. -/
theorem tableRounds_endpoint {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (bus : Bus.Output) (xi : E)
    (count : ℕ) (draws : List E) (current : E) (active : Bool)
    (path : (TableSumcheck.roundsProtocol count).tree.ExecutionPath) (q : Whir.Table K M) :
    ListLift.terminalPredicate (tableRoundsLabels stack input bus xi count draws current active) path q ↔
      tableEndpoint stack input (TableSumcheck.roundsOutput prog layout bus xi count draws current active path) q := by
  induction count generalizing draws current active with
  | zero => exact Iff.rfl
  | succ count ih =>
      rcases path with ⟨message, choice, path⟩
      cases choice with
      | none => exact ⟨False.elim, fun known => known.1⟩
      | some r => exact ih _ _ _ path

end
end LeanVmSecurity.Compose
