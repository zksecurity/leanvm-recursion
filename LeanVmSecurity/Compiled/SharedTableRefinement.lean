/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.TableRefinement
public import LeanVmSecurity.Compose.TableBadEvents

/-! Table annotations retaining the Keccak rider on the actual sumcheck coordinates. -/

@[expose] public section
namespace LeanVmSecurity.Compiled
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Protocol LeanVmSecurity.Arithmetization
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs OracleComp
open scoped ENNReal

/-- Prefix-fixed physical candidate and all data of one shared table draw. -/
structure SharedTableInput {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : Compose.StackLayout prog layout M p) where
  /-- Entering bus claim. -/
  bus : Bus.Output
  /-- Debt batching scalar. -/
  xi : E
  /-- Already sampled descending coordinates. -/
  draws : List E
  /-- Running scalar claim. -/
  current : E
  /-- Public activity flag. -/
  active : Bool
  /-- Transmitted cubic coefficients. -/
  message : TableSumcheck.Message
  /-- Prefix-fixed decoded physical stack. -/
  candidate : Whir.Table K M
  /-- A coordinate remains to be sampled. -/
  remaining : draws.length < layout.maxHeight

/-- Simultaneous scalar and rider checks retain the single degree-three error. -/
def sharedTableSchema {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : Compose.StackLayout prog layout M p) : BadSchema E where
  Input := SharedTableInput stack
  equality := inferInstance
  isQuery := false
  MaskLE small large := small = large
  Bad data := Compose.BadTableCandidate stack data.bus data.xi data.draws data.current
    data.active data.message data.candidate
  check data r := decide (Compose.BadTableCandidate stack data.bus data.xi data.draws data.current
    data.active data.message data.candidate r)
  check_iff _ _ := decide_eq_true_iff
  monotone _ _ same _ bad := same ▸ bad
  error := Erased.mk (overE 3)
  bad_bound data _ := by
    simpa only [Erased.out_mk] using Compose.prob_badTableCandidate_le stack data.bus data.xi
      data.draws data.current data.active data.message data.candidate data.remaining

/-- All cubic rounds use the joint scalar-and-rider relation. -/
def sharedTableRoundSchemas {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : Compose.StackLayout prog layout M p) : (count : ℕ) → BadSchemas (tableRounds count).coin
  | 0 => fun _ => PUnit.unit
  | count + 1 => fun _ => ⟨sharedTableSchema stack, sharedTableRoundSchemas stack count⟩

/-- Xi keeps the complete debt polynomial while subsequent draws also retain the Keccak rider. -/
def sharedTableSchemas {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : Compose.StackLayout prog layout M p) : BadSchemas (tablePresentation layout).coin :=
  ⟨summandSchema (constraintCount + 2), sharedTableRoundSchemas stack layout.maxHeight⟩

/-- Physical table annotations retain the same decoded candidate through every shared draw. -/
def sharedTableRoundAnnotation {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : Compose.StackLayout prog layout M p) (input : PublicInput) (bus : Bus.Output)
    (fixed : Whir.Table K M) (xi : E) : (count : ℕ) → (draws : List E) → (current : E) →
    (active : Bool) → draws.length + count = layout.maxHeight →
    BadAnnotation (tableRounds count).coin (sharedTableRoundSchemas stack count)
      ((tableRounds count).extractor (ListLift.retained (ListLift.map (fun predicate q => q = fixed ∧ predicate q)
        (Compose.tableRoundsLabels stack input bus xi count draws current active))))
  | 0, _, _, _, _ => fun _ => PUnit.unit
  | count + 1, draws, current, active, length => fun message =>
      ⟨⟨bus, xi, draws, current, active, message, fixed, by omega⟩,
        (fun r _ escape => Compose.table_round_escape_subset stack input bus xi fixed count
          draws current active message r escape),
        fun r => sharedTableRoundAnnotation stack input bus fixed xi count (draws ++ [r])
          (TableSumcheck.messageOps.evaluate current message r)
          (active && TableSumcheck.messageOps.accept current message)
          (by simp only [List.length_append, List.length_singleton]; omega)⟩

/-- The physical xi escape is contained in the same concrete debt root as the logical component. -/
def sharedTableAnnotation {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : Compose.StackLayout prog layout M p) (input : PublicInput) (bus : Bus.Output)
    (fixed : Whir.Table K M) :
    BadAnnotation (tablePresentation layout).coin (sharedTableSchemas stack)
      ((tablePresentation layout).extractor
        (ListLift.retained (ListLift.map (fun predicate q => q = fixed ∧ predicate q)
          (Compose.tableLabels stack input bus)))) :=
  ⟨⟨TableSumcheck.xiCoefficients layout bus (stack.interpret fixed), 0⟩,
    (fun xi _ escape => by
      change Sumcheck.Interaction.Knowledge.BadSummand
        [TableSumcheck.xiCoefficients layout bus (stack.interpret fixed)] 0 xi
      have source := Compose.table_xi_bad_subset stack input bus fixed xi escape
      simpa only [TableSumcheck.BadTableXi, List.map_singleton] using
        TableSumcheck.xi_escape_subset_badTableXi layout bus (stack.interpret fixed)
          [stack.interpret fixed] (List.mem_singleton_self _) xi source),
    fun xi => sharedTableRoundAnnotation stack input bus fixed xi layout.maxHeight []
      (TableSumcheck.target bus xi) bus.active (by simp only [List.length_nil, Nat.zero_add])⟩

end LeanVmSecurity.Compiled
