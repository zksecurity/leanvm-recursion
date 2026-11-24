/-
  Recursion.Salted.Chain.Good

  The run without preset edges of the simulation of the list ends in good edges for the list and
  the seed, except with probability within `presetBadBound`.
-/

import Recursion.Salted.Chain.Runs

/-!
# The simulation ends in good edges

The run without preset edges of the simulation without records (`goodProg`): the seed's hash, the
second stage through the simulation of the list (`presetLazy`), then the check. Its final edges
are good for the list, the salt and the seed (`Good`) except with probability at most
`|E₀| · 2^-256 + (Q + w) · stepBound P₀ (Q + w) + |E₀| · 2^-256 · fresh (Q + w)`
(`prEvent_goodRun_not_good_le`), with the same three phases as lemma S1's bad event
(`prEvent_simulatedRun_meets_le`, which bounds meeting the list through the same good edges):
the salt's and the seed's root sets, the second stage, and the check, rooted at both.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.KeccakHash LeanVM.Node
open LeanVM.Rpm Recursion.Rpm Recursion.Rom
open Recursion.Split (cap8 zero8)
open Common (PermutationEdges RandomPermutationOracles queryPermutation
  lazyRandomPermutationOracles)
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

attribute [local irreducible] instFintypeDigest instFintypeKState

/-- **The run without preset edges of the simulation without records**: a uniform salt, then the
seed's hash, the second stage through the simulation of the list, and the check, from no edge. -/
noncomputable def goodRun (G : SaltedGuest) (E₀ : PermutationEdges KeccakState)
    (B : Salt × Digest → OracleComp RandomPermutationOracles Records) (w : ℕ)
    (chk : Salt → Records → OracleComp KeccakCalls Unit) :
    ProbComp (Salt × (Digest × Records × Unit × Log) × PermutationEdges KeccakState) := do
  let salt ← $ᵗ Salt
  let z ← (simulateQ lazyRandomPermutationOracles (goodProg G E₀ B w chk salt)).run []
  pure (salt, z)

/-- **The simulation ends in good edges for the list and the seed**, except with probability at
most `|E₀| · 2^-256 + (Q + w) · stepBound P₀ (Q + w) + |E₀| · 2^-256 · fresh (Q + w)`. -/
theorem prEvent_goodRun_not_good_le (G : SaltedGuest) (E₀ : PermutationEdges KeccakState)
    (P₀ : ℕ) (hE : E₀.length ≤ P₀)
    (B : Salt × Digest → OracleComp RandomPermutationOracles Records) (Q : ℕ)
    (hB : ∀ x, Common.QueryCostAtMost (B x) Common.permutationCallCost Q) (w : ℕ)
    (hw : seedBlocks G ≤ w) {chk : Salt → Records → OracleComp KeccakCalls Unit}
    (hshape : CheckShape G chk) :
    Pr{let z ← goodRun G E₀ B w chk}[¬ Good z.1 (some z.2.1.1) E₀ z.2.2] ≤
      P₀ * (2 ^ 256 : ℝ≥0∞)⁻¹ + ((Q + w : ℕ) : ℝ≥0∞) * stepBound P₀ (Q + w) +
        P₀ * (2 ^ 256 : ℝ≥0∞)⁻¹ * fresh (Q + w) := by
  set e := Q + w with he
  set k := seedBlocks G with hkdef
  set δ := stepBound P₀ e
  set E3 := (P₀ : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ * fresh e
  unfold goodRun
  rw [add_assoc]
  refine prEvent_bind_le_of_step ($ᵗ Salt) _ _ (fun salt ↦ ∃ e₀ ∈ E₀, InRoot salt e₀.1)
    ((prEvent_rootHit_le E₀).trans (mul_le_mul' (by exact_mod_cast hE) le_rfl))
    fun salt _ ↦ ?_
  by_cases hρ : ∃ e₀ ∈ E₀, InRoot salt e₀.1
  · rw [ind_of hρ]
    exact (prEvent_le_one ..).trans le_self_add
  rw [ind_of_not hρ, zero_add, bind_pure_comp, prEvent_map]
  set str := digestBytes salt ++ ivInput G.program
  have e2 : (simulateQ lazyRandomPermutationOracles (goodProg G E₀ B w chk salt)).run [] =
      ((simulateQ lazyRandomPermutationOracles (keccak256With queryPermutation str)).run [] >>=
        fun z₁ ↦ (simulateQ (presetLazy E₀) (B (salt, z₁.1))).run z₁.2 >>= fun z₂ ↦
          (simulateQ lazyRandomPermutationOracles ((fun v ↦ (z₁.1, z₂.1, v)) <$>
            checkOver G w chk salt z₂.1)).run z₂.2) := by
    simp only [goodProg, seedHash, presetLazy, simulateQ_bind, QueryImpl.simulateQ_compose,
      StateT.run_bind]
    rfl
  rw [e2]
  have hk : (k : ℝ≥0∞) + Q + (w - 2 * k : ℕ) ≤ e := by
    have : k + Q + (w - 2 * k) ≤ e := by omega
    exact_mod_cast this
  calc _ ≤ ((k : ℝ≥0∞) * δ + E3) + ((Q : ℝ≥0∞) * δ + ((w - 2 * k : ℕ) : ℝ≥0∞) * δ) := ?_
    _ ≤ ((e : ℕ) : ℝ≥0∞) * δ + E3 := by
        calc ((k : ℝ≥0∞) * δ + E3) + ((Q : ℝ≥0∞) * δ + ((w - 2 * k : ℕ) : ℝ≥0∞) * δ)
            = ((k : ℝ≥0∞) + Q + (w - 2 * k : ℕ)) * δ + E3 := by ring
          _ ≤ _ := add_le_add (mul_le_mul' hk le_rfl) le_rfl
  refine prEvent_bind_le_of_step _ _ _
    (fun z₁ : Digest × PermutationEdges KeccakState ↦
      ¬ (Good salt none E₀ z₁.2 ∧ AllReach salt none z₁.2 ∧ ∀ e₀ ∈ E₀, ¬ InRoot z₁.1 e₀.1))
    ?_ fun z₁ hz₁ ↦ ?_
  · -- the seed's hash
    simp only [keccak256With, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]
    rw [bind_pure_comp, prEvent_map]
    have hn' : str.length / 136 + 1 = k := seedBlocks_eq G salt
    have h := prEvent_chain_le (ρ := salt) P₀ e hE (str.length / rate) (Vector.replicate 25 0)
      str []
      (Or.inl ⟨rfl, rfl, by rw [length_seedString]; omega, fun j hj ↦ by
        simp only [str, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (show j < (digestBytes salt).length by
            rw [digestBytes_length]; omega)]⟩)
      (good_nil hρ) (fun e he ↦ by simp at he)
      (by simp only [rate, List.length_nil]; omega)
    have hn : ((str.length / rate : ℕ) : ℝ≥0∞) + 1 = k := by
      simp only [rate]
      exact_mod_cast hn'
    rw [hn] at h
    exact h
  · -- the second stage, then the check
    by_cases hb₁ : Good salt none E₀ z₁.2 ∧ AllReach salt none z₁.2 ∧ ∀ e₀ ∈ E₀, ¬ InRoot z₁.1 e₀.1
    swap
    · rw [ind_of hb₁]
      exact (prEvent_le_one ..).trans le_self_add
    rw [ind_of_not (not_not.mpr hb₁), zero_add]
    have hg₁ := good_some_of_chainEnd hρ hb₁
    have hlen₁ : z₁.2.length ≤ k := by
      have := length_lazy_run_le _ _ (Common.keccak256With_cost str) hz₁
      rw [seedBlocks_eq] at this
      simpa using this
    have hpp₁ : Common.IsPartialPerm z₁.2 :=
      simulateQ_run_preservesInv _ _ preservesInv_isPartialPerm_lazy _ [] Common.isPartialPerm_nil
        z₁ hz₁
    refine prEvent_bind_le_of_step _ _ _
      (fun z₂ : Records × PermutationEdges KeccakState ↦ ¬ Good salt (some z₁.1) E₀ z₂.2)
      ?_ fun z₂ hz₂ ↦ ?_
    · have h := prEvent_presetLazy_not_good_le (ρ := salt) (σo := some z₁.1) P₀ e hE
        (B (salt, z₁.1)) Q (hB _) z₁.2 (by omega)
      simpa [hg₁] using h
    · by_cases hb₂ : Good salt (some z₁.1) E₀ z₂.2
      swap
      · rw [ind_of hb₂]
        exact (prEvent_le_one ..).trans le_self_add
      rw [ind_of_not (not_not.mpr hb₂), zero_add]
      have hlen₂ := length_preset_run_le E₀ _ Q (hB _) hz₂
      have h := prEvent_check_not_good_le hshape P₀ e hE w salt z₂.1 (w - 2 * seedBlocks G)
        (fun _ ↦ by omega) (L₁ := z₁.2) hz₁
        (suffix_of_mem_support_preset E₀ _ hz₂)
        (simulateQ_run_preservesInv _ _ (preservesInv_isPartialPerm_preset E₀) _ _ hpp₁ z₂ hz₂)
        hb₂ (by omega)
      simp only [simulateQ_map, StateT.run_map, prEvent_map] at h ⊢
      exact h

end Recursion.Salted
