/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.Presentation
public import LeanVmSecurity.Protocol.TableBatchBadEvents
public import ArkLib.Interaction.Oracle.Security.WitnessRefinement

/-! Executable candidate-root refinements of the normalized table presentation. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace LeanVmSecurity.Compiled
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs OracleComp
open Sumcheck.Interaction.Knowledge Sumcheck.Interaction.MultivariateRound
open scoped ENNReal

/-- One fixed candidate contributes a nonzero discrepancy root at the public degree bound. -/
def summandSchema (degree : ℕ) : BadSchema E where
  Input := Coefficients E degree × Coefficients E degree
  equality := inferInstance
  isQuery := false
  MaskLE small large := small = large
  Bad input := BadSummand [input.1] input.2
  check input := checkBadSummand [input.1] input.2
  check_iff input := checkBadSummand_iff [input.1] input.2
  monotone _ _ same _ bad := same ▸ bad
  error := Erased.mk ((degree : ENNReal) / Fintype.card E)
  bad_bound input _ := by
    simpa only [Erased.out_mk] using prob_badSummand_singleton_le input.1 input.2

/-- Every normalized cubic table draw is algebraic and reads its preceding compressed message. -/
def tableRoundSchemas : (count : ℕ) → BadSchemas (tableRounds count).coin
  | 0 => fun _ => PUnit.unit
  | count + 1 => fun _ => ⟨summandSchema 3, tableRoundSchemas count⟩

/-- The table classifier consists of the debt-polynomial draw followed by cubic rounds. -/
def tableSchemas (layout : Layout) : BadSchemas (tablePresentation layout).coin :=
  ⟨summandSchema (constraintCount + 2), tableRoundSchemas layout.maxHeight⟩

/-- The cubic annotation uses true coefficients computed from exactly the retained stack. -/
def tableRoundAnnotation {prog : Program} (layout : Layout) (bus : Bus.Output)
    (fixed : Stack prog) (ξ : E) : (count : ℕ) → (history : List E) → (current : E) →
    (active : Bool) → history.length + count = layout.maxHeight →
    BadAnnotation (tableRounds count).coin (tableRoundSchemas count)
      ((tableRounds count).extractor
        (Retained.extractor fixed (TableSumcheck.roundsLabels layout bus ξ count history current active)))
  | 0, _, _, _, _ => fun _ => PUnit.unit
  | count + 1, history, current, active, length => fun message =>
      ⟨⟨TableSumcheck.trueRoundCoefficients layout bus ξ fixed history,
          compressedCoefficients current message⟩,
        (fun r _ escape => by
          change BadSummand [TableSumcheck.trueRoundCoefficients layout bus ξ fixed history]
            (compressedCoefficients current message) r
          simpa only [TableSumcheck.BadTableRound, List.map_singleton] using
            TableSumcheck.round_escape_subset_badTableRound layout bus fixed ξ count history
              current active message length [fixed] (List.mem_singleton_self _) r escape),
        fun r => tableRoundAnnotation layout bus fixed ξ count (history ++ [r])
          (TableSumcheck.messageOps.evaluate current message r)
          (active && TableSumcheck.messageOps.accept current message)
          (by simp only [List.length_append, List.length_singleton]; omega)⟩

/-- The xi annotation discharges the debt coefficient and escape premises at the concrete instance. -/
def tableAnnotation {prog : Program} (layout : Layout) (bus : Bus.Output) (fixed : Stack prog) :
    BadAnnotation (tablePresentation layout).coin (tableSchemas layout)
      ((tablePresentation layout).extractor (TableSumcheck.extractor layout bus fixed)) :=
  ⟨⟨TableSumcheck.xiCoefficients layout bus fixed, 0⟩,
    (fun ξ _ escape => by
      change BadSummand [TableSumcheck.xiCoefficients layout bus fixed] 0 ξ
      simpa only [TableSumcheck.BadTableXi, List.map_singleton] using
        TableSumcheck.xi_escape_subset_badTableXi layout bus fixed [fixed]
          (List.mem_singleton_self _) ξ escape),
    fun ξ => tableRoundAnnotation layout bus fixed ξ layout.maxHeight []
      (TableSumcheck.target bus ξ) bus.active (by simp only [List.length_nil, Nat.zero_add])⟩

end LeanVmSecurity.Compiled
