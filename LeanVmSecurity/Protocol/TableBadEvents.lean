/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Protocol.TableSumcheck
public import LeanVmSecurity.Protocol.Algebra.ExecutableCoefficients
public import ArkLib.ProofSystem.Sumcheck.Interaction.CompressedBadEvents

/-! Executable candidate-list cubic root events for the table sumcheck. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

@[expose] public section
namespace LeanVmSecurity.Protocol.TableSumcheck
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp
open Sumcheck.Interaction Sumcheck.Interaction.Knowledge Sumcheck.Interaction.MultivariateRound
open scoped ENNReal

/-- Public interpolation nodes use generator addresses rather than characteristic-two natural casts. -/
def coefficientNodes (degree : ℕ) (j : Fin (degree + 1)) : E := ofK (gpow j.val)

/-- The public nodes are distinct below the multiplicative order of the base-field generator. -/
theorem coefficientNodes_injective (degree : ℕ) (bound : degree < 2 ^ 64 - 1) :
    Function.Injective (coefficientNodes degree) := by
  intro a b same
  apply Fin.ext
  exact gpow_injOn (by have := a.isLt; change a.val < 2 ^ 64 - 1; omega)
    (by have := b.isLt; change b.val < 2 ^ 64 - 1; omega) (ofK_injective same)

/-- Evaluate the true cubic round by summing the unassigned Boolean suffix of the fixed candidate. -/
def trueRoundValue {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E)
    (q : Stack prog) (χ : List E) (r : E) : E :=
  ∑ i : Fin (2 ^ (l.maxHeight - (χ ++ [r]).length)),
    summandValue l o ξ q
      ((χ ++ [r] ++ List.ofFn (fun k : Fin (l.maxHeight - (χ ++ [r]).length) => bit i.val k.val)).reverse)

/-- The executable suffix sum evaluates the projected polynomial used by the Sumcheck certificate. -/
theorem trueRoundValue_eq_projected {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E)
    (q : Stack prog) (χ : List E) (bounded : χ.length < l.maxHeight) (r : E) :
    trueRoundValue l o ξ q χ r =
      (Sumcheck.Spec.SingleRound.projectedRoundPolynomial E l.maxHeight 3 booleanDomain
        ⟨χ.length, bounded⟩ (fun j => χ.getD j.val 0) (summand l o ξ q)).val.eval r := by
  let i : Fin l.maxHeight := ⟨χ.length, bounded⟩
  let stmt : Sumcheck.Spec.StatementRound E l.maxHeight i.castSucc :=
    ⟨0, fun j => χ.getD j.val 0⟩
  let projected := Sumcheck.Spec.SingleRound.projectedRoundPolynomial E l.maxHeight 3
    booleanDomain i stmt.challenges (summand l o ξ q)
  have known : closedRelation E l.maxHeight 3 booleanDomain i.succ
      ⟨⟨projected.val.eval r, Fin.snoc stmt.challenges r⟩,
        (polynomialFamily E l.maxHeight 3).behaviorOfRealizations (fun _ => summand l o ξ q)⟩ :=
    Sumcheck.Spec.SingleRound.relationRound_projected_output E l.maxHeight 3 booleanDomain i stmt
      (summand l o ξ q) r
  have reduced := (reduced_core_ofFn_iff l o ξ q i.succ
    ⟨projected.val.eval r, Fin.snoc stmt.challenges r⟩).mpr known
  have hprefix : List.ofFn (Fin.snoc stmt.challenges r) = χ ++ [r] := by
    change List.ofFn (Fin.snoc (fun j : Fin χ.length => χ.getD j.val 0) r) = _
    rw [List.ofFn_succ_last]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [ofFn_getD]
  change TableSumcheck.reduced l o ξ (List.ofFn (Fin.snoc stmt.challenges r))
    (projected.val.eval r) q at reduced
  rw [hprefix] at reduced
  exact reduced.symm

/-- Four public evaluations recover the true cubic coefficients without computing a symbolic polynomial. -/
def trueRoundCoefficients {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E)
    (q : Stack prog) (χ : List E) : Coefficients E 3 :=
  roundCoefficients (coefficientNodes 3) (trueRoundValue l o ξ q χ)

/-- The concrete table instance discharges the true-round coefficient premise by interpolation. -/
theorem trueRoundCoefficients_coeff {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E)
    (q : Stack prog) (χ : List E) (bounded : χ.length < l.maxHeight) (j : Fin 4) :
    trueRoundCoefficients l o ξ q χ j =
      (Sumcheck.Spec.SingleRound.projectedRoundPolynomial E l.maxHeight 3 booleanDomain
        ⟨χ.length, bounded⟩ (fun k => χ.getD k.val 0) (summand l o ξ q)).val.coeff j.val :=
  roundCoefficients_coeff (coefficientNodes 3) (coefficientNodes_injective 3 (by decide)) _ _
    (trueRoundValue_eq_projected l o ξ q χ bounded) j

/-- A candidate's true cubic differs from the transmitted cubic but agrees at the sampled coefficient. -/
def BadTableRound {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E)
    (candidates : List (Stack prog)) (χ : List E) (current : E) (message : Message) (r : E) : Prop :=
  BadSummand (candidates.map (fun q => trueRoundCoefficients l o ξ q χ))
    (compressedCoefficients current message) r

/-- The table root checker uses executable true coefficients on the prefix-fixed candidate list. -/
def checkBadTableRound {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E)
    (candidates : List (Stack prog)) (χ : List E) (current : E) (message : Message) (r : E) : Bool :=
  checkBadSummand (candidates.map (fun q => trueRoundCoefficients l o ξ q χ))
    (compressedCoefficients current message) r

/-- The concrete table checker decides the exact candidate-list Sumcheck root event. -/
theorem checkBadTableRound_iff {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E)
    (candidates : List (Stack prog)) (χ : List E) (current : E) (message : Message) (r : E) :
    checkBadTableRound l o ξ candidates χ current message r = true ↔
      BadTableRound l o ξ candidates χ current message r := checkBadSummand_iff _ _ r

/-- Hiding columns preserves the table event through inclusion of decoded candidates. -/
theorem BadTableRound.mono {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E)
    {small large : List (Stack prog)} (subset : small ⊆ large)
    {χ : List E} {current : E} {message : Message} {r : E}
    (bad : BadTableRound l o ξ small χ current message r) : BadTableRound l o ξ large χ current message r :=
  BadSummand.mono (List.map_subset _ subset) bad

/-- The zero-filled list bounds the masked cubic event at the original degree-three error. -/
theorem prob_badTableRound_le {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E)
    (masked completed : List (Stack prog)) (subset : masked ⊆ completed)
    (χ : List E) (current : E) (message : Message) :
    Pr{let r ←$ᵗ E}[BadTableRound l o ξ masked χ current message r] ≤
      (completed.length : ENNReal) * overE 3 := by
  change Pr{let r ←$ᵗ E}[BadSummand _ _ r] ≤ _
  simpa only [List.length_map, overE] using
    prob_badSummand_le (masked.map fun q => trueRoundCoefficients l o ξ q χ)
      (completed.map fun q => trueRoundCoefficients l o ξ q χ) (List.map_subset _ subset)
      (compressedCoefficients current message)

/-- Every retained table escape is a generic Sumcheck escape on the same candidate and message. -/
theorem round_escape_generic {prog : Program} (l : Layout) (o : Bus.Output) (q₀ : Stack prog)
    (ξ : E) (n : ℕ) (χ : List E) (current : E) (active : Bool) (message : Message)
    (hlen : χ.length + (n + 1) = l.maxHeight) (r : E)
    (bad : RoundExtractor.badChallenge
      ((Retained.extractor q₀ (roundsLabels l o ξ (n + 1) χ current active) message).2.2) (some r)) :
    RoundExtractor.badChallenge
      ((roundExtractor messageOps (claimPredicate booleanDomain
        (fun q : Stack prog => q = q₀ ∧ sideRelation l o q) (summand l o ξ))
        (n + 1) χ.length hlen ⟨current, fun k => χ.getD k.val 0⟩ active message).2.2) (some r) := by
  let stmt : Sumcheck.Spec.StatementRound E l.maxHeight ⟨χ.length, by omega⟩ :=
    ⟨current, fun k => χ.getD k.val 0⟩
  change ∃ q : Stack prog, ¬ (q = q₀ ∧ roundRelation l o ξ χ current active q) ∧
    q = q₀ ∧ Retained.input (roundsLabels l o ξ n (χ ++ [r])
      (messageOps.evaluate current message r) (active && messageOps.accept current message)) q at bad
  obtain ⟨q, bad, same, good⟩ := bad
  have hg : Retained.input (roundsLabels (prog := prog) l o ξ n (χ ++ [r])
      (messageOps.evaluate current message r) (active && messageOps.accept current message)) =
      roundRelation l o ξ (χ ++ [r]) (messageOps.evaluate current message r)
        (active && messageOps.accept current message) := by cases n <;> rfl
  rw [hg] at good
  obtain ⟨ha, side, reducedNext⟩ := good
  change ∃ q : Stack prog,
    ¬ (claimState booleanDomain (fun q : Stack prog => q = q₀ ∧ sideRelation l o q)
      (summand l o ξ) ⟨χ.length, by omega⟩ stmt active).holds q ∧
    (claimState booleanDomain (fun q : Stack prog => q = q₀ ∧ sideRelation l o q)
      (summand l o ξ) ⟨χ.length + 1, by omega⟩
      ⟨messageOps.evaluate current message r, Fin.snoc stmt.challenges r⟩
      (active && messageOps.accept current message)).holds q
  refine ⟨q, ?_, ha, ⟨same, side⟩, ?_⟩
  · rintro ⟨active, valid, related⟩
    exact bad ⟨valid.1, active, valid.2, (reduced_core_iff l o ξ q χ (by omega) current).mpr related⟩
  · have h := reduced_core_ofFn_iff l o ξ q ⟨χ.length + 1, by omega⟩
      ⟨messageOps.evaluate current message r, Fin.snoc stmt.challenges r⟩
    have hp : List.ofFn (Fin.snoc stmt.challenges r) = χ ++ [r] := by
      rw [List.ofFn_succ_last]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, stmt, ofFn_getD]
    rw [hp] at h
    exact h.mp reducedNext

/-- The concrete cubic instance discharges both coefficient premises and contains every retained escape. -/
theorem round_escape_subset_badTableRound {prog : Program} (l : Layout) (o : Bus.Output) (q₀ : Stack prog)
    (ξ : E) (n : ℕ) (χ : List E) (current : E) (active : Bool) (message : Message)
    (hlen : χ.length + (n + 1) = l.maxHeight) (candidates : List (Stack prog))
    (member : q₀ ∈ candidates) (r : E)
    (bad : RoundExtractor.badChallenge
      ((Retained.extractor q₀ (roundsLabels l o ξ (n + 1) χ current active) message).2.2) (some r)) :
    BadTableRound l o ξ candidates χ current message r := by
  have generic := round_escape_generic l o q₀ ξ n χ current active message hlen r bad
  have root := badChallenge_subset_badSummand messageOps booleanDomain messageModel
    (fun q : Stack prog => q = q₀ ∧ sideRelation l o q) (summand l o ξ) (summand l o ξ q₀)
    (fun q known => congrArg (summand l o ξ) known.1) n χ.length hlen
    ⟨current, fun k => χ.getD k.val 0⟩ active message
    (compressedCoefficients current message) (trueRoundCoefficients l o ξ q₀ χ)
    (compressedCoefficients_coeff current message)
    (trueRoundCoefficients_coeff l o ξ q₀ χ (by omega)) r generic
  apply BadSummand.mono (small := [trueRoundCoefficients l o ξ q₀ χ]) _ root
  intro polynomial singleton
  cases List.mem_singleton.mp singleton
  exact List.mem_map.mpr ⟨q₀, member, rfl⟩

end LeanVmSecurity.Protocol.TableSumcheck
