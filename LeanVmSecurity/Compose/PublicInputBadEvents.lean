/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compose.Protocol
public import LeanVmSecurity.Protocol.Algebra.RootFamily

/-! Executable candidate-list discrepancy families for the public-input affine line. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace LeanVmSecurity.Compose
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp
open Sumcheck.Interaction.Knowledge
open scoped ENNReal

/-- The two coefficients of one public memory limb's affine discrepancy. -/
def publicLimbCoefficients {prog : Program} (q : Stack prog) (input : PublicInput)
    (limb : Fin 3) : Coefficients E 1 :=
  let a := ofK ((publicMemoryWord q 0).limb limb) - ofK (input.word0.limb limb)
  let b := ofK ((publicMemoryWord q 1).limb limb) - ofK (input.word1.limb limb)
  ![a, b - a]

/-- Runtime coefficients evaluate to the verifier's exact public-line discrepancy. -/
theorem publicLimbCoefficients_eval {prog : Program} (q : Stack prog) (input : PublicInput)
    (limb : Fin 3) (r : E) :
    evalCoefficients (publicLimbCoefficients q input limb) r = publicLineError q input limb r := by
  unfold evalCoefficients
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [publicLimbCoefficients, Fin.val_zero, Fin.val_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, pow_zero, mul_one,
    add_zero, publicLineError]
  ring

/-- Each candidate contributes all three simultaneous affine limb obligations. -/
def publicInputFamilies {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (candidates : List (Whir.Table K M)) :
    List (List (Coefficients E 1)) :=
  candidates.map fun q => List.ofFn (publicLimbCoefficients (stack.interpret q) input)

/-- Some decoded candidate has a false public boundary whose three affine discrepancies vanish. -/
def BadPublicInput {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (candidates : List (Whir.Table K M)) (r : E) : Prop :=
  BadRootCandidates (publicInputFamilies stack input candidates) r

/-- Decide the candidate-list public boundary event using only the two revealed memory words. -/
def checkBadPublicInput {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (candidates : List (Whir.Table K M)) (r : E) : Bool :=
  checkBadRootCandidates (publicInputFamilies stack input candidates) r

/-- The executable public-input event exactly decides its mathematical relation. -/
theorem checkBadPublicInput_iff {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (candidates : List (Whir.Table K M)) (r : E) :
    checkBadPublicInput stack input candidates r = true ↔ BadPublicInput stack input candidates r :=
  checkBadRootCandidates_iff _ r

/-- Hiding committed columns can only remove public-input candidate families. -/
theorem BadPublicInput.mono {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput)
    {small large : List (Whir.Table K M)} (subset : small ⊆ large) {r : E}
    (bad : BadPublicInput stack input small r) : BadPublicInput stack input large r :=
  BadRootCandidates.mono (List.map_subset _ subset) bad

/-- Zero fill bounds the masked public-input list with the existing one-over-field local error. -/
theorem prob_badPublicInput_le {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput)
    (masked completed : List (Whir.Table K M)) (subset : masked ⊆ completed) :
    Pr{let r ←$ᵗ E}[BadPublicInput stack input masked r] ≤
      (completed.length : ENNReal) * overE 1 := by
  change Pr{let r ←$ᵗ E}[BadRootCandidates (publicInputFamilies stack input masked) r] ≤ _
  simpa only [publicInputFamilies, List.length_map, overE, Nat.cast_one] using
    prob_badRootCandidates_le (publicInputFamilies stack input masked)
      (publicInputFamilies stack input completed) (List.map_subset _ subset)

/-- A retained public-input escape lies in the explicit candidate-list affine root event. -/
theorem public_escape_subset_badPublicInput {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (out : TableOutput)
    (fixed : Whir.Table K M) (candidates : List (Whir.Table K M)) (member : fixed ∈ candidates) (r : E)
    (escape : RoundExtractor.badChallenge
      (ListLift.boundExtractor fixed (tree := publicInputProtocol.tree)
        (⟨tableEndpoint stack input out, fun r => publicEndpoint stack input out r⟩ :
          ListLift.Labels (Whir.Table K M) publicInputProtocol.tree)) r) :
    BadPublicInput stack input candidates r := by
  obtain ⟨wrong, good⟩ := public_bad_subset stack input out fixed r escape
  refine ⟨List.ofFn (publicLimbCoefficients (stack.interpret fixed) input),
    List.mem_map.mpr ⟨fixed, member, rfl⟩, ?_, ?_⟩
  · by_contra allZero
    apply wrong
    apply (publicBoundary_iff_lines _ layout (stack.fits fixed) input).mpr
    intro x limb
    have zero : publicLimbCoefficients (stack.interpret fixed) input limb = 0 := by
      by_contra different
      exact allZero ⟨_, List.mem_ofFn.mpr ⟨limb, rfl⟩, different⟩
    rw [← publicLimbCoefficients_eval, zero]
    simp only [evalCoefficients, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  · intro polynomial member
    obtain ⟨limb, rfl⟩ := List.mem_ofFn.mp member
    rw [publicLimbCoefficients_eval]
    exact (publicInputClaims_hold_iff _ layout (stack.fits fixed) input r).mp good limb

end LeanVmSecurity.Compose
