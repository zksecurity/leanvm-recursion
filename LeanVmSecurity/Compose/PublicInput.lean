/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compose.Layout

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

/-! The verifier-derived memory line claims and the two public words. -/

@[expose] public section

namespace LeanVmSecurity.Compose

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp

noncomputable section

/-- The standalone Keccak sampler and any authored uniform sampler have the same event probabilities. -/
theorem uniformField_prEvent {F : Type} [Fintype F] [Nonempty F] [SampleableType F]
    (event : F → Prop) :
    Pr{let r ← Keccak.Gkr.uniformField F}[event r] = Pr{let r ← ($ᵗ F)}[event r] :=
  SampleableType.prEvent_uniformSample_inst_irrel (SampleableType.ofFintype F) inferInstance event

/-- Logical column evaluation is the same little-endian multilinear evaluation as GKR. -/
theorem logical_mle_eq (n : ℕ) (values : ℕ → E) (point : List E) :
    Protocol.mle n values point =
      Keccak.Gkr.mle (fun i : Fin (2 ^ n) => values i.val) (fun i => point.getD i.val 0) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  dsimp only [eqFactor, bit]
  split <;> simp only [mul_one, mul_zero, sub_self, sub_zero, zero_add, add_zero]

/-- A zero multilinear point reads the first Boolean entry. -/
theorem gkr_mle_zero {F : Type} [CommRing F] {n : ℕ} (values : Fin (2 ^ n) → F) :
    Keccak.Gkr.mle values (fun _ => 0) = values 0 := by
  have point : (fun _ : Fin n => (0 : F)) = Keccak.Gkr.cubePoint (0 : Fin (2 ^ n)) := by
    funext i
    change 0 = if (0 : ℕ).testBit i.val then 1 else 0
    rw [Nat.zero_testBit]
    rfl
  rw [point, Keccak.Gkr.mle_cubePoint]

/-- A multilinear line with zero high coordinates interpolates its first two entries. -/
theorem gkr_mle_line {F : Type} [CommRing F] (n : ℕ) (values : ℕ → F) (r : F) :
    Keccak.Gkr.mle (fun w : Fin (2 ^ (n + 1)) => values w.val)
      (Fin.cons r (fun _ => 0)) = (1 - r) * values 0 + r * values 1 := by
  let point : Fin (n + 1) → F := Fin.cons r (fun _ => 0)
  have split := Keccak.Gkr.mle_blocks (n := n + 1) (a := 1) (b := n) (by omega)
    (fun low high => values (low.val + 2 * high.val)) point
  have high : (fun i : Fin n => point ⟨1 + i.val, by omega⟩) = fun _ => 0 := by
    funext i
    have index : (⟨1 + i.val, by omega⟩ : Fin (n + 1)) = i.succ := Fin.ext (Nat.add_comm 1 i.val)
    rw [index]
    simp only [point, Fin.cons_succ]
  have low : (fun i : Fin 1 => point ⟨i.val, by omega⟩) = fun _ => r := by
    funext i
    have equal : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  rw [high, low] at split
  have recompose : (fun w : Fin (2 ^ (n + 1)) =>
      values ((w.val % 2 ^ 1) + 2 * (w.val / 2 ^ 1))) = fun w => values w.val := by
    funext w
    congr 1
    exact Nat.mod_add_div w.val 2
  rw [recompose] at split
  refine split.trans ?_
  change Keccak.Gkr.mle (n := n)
    (fun high : Fin (2 ^ n) => Keccak.Gkr.mle (n := 1)
      (fun low : Fin 2 => values (low.val + 2 * high.val)) (fun _ => r)) (fun _ => 0) = _
  rw [gkr_mle_zero, Keccak.Gkr.mle_one]
  rfl

/-- The line through the first two memory entries has exactly their affine values. -/
theorem logical_mle_line (n : ℕ) (values : ℕ → E) (r : E) :
    Protocol.mle (n + 1) values (r :: List.replicate n 0) =
      (1 - r) * values 0 + r * values 1 := by
  rw [logical_mle_eq]
  have point_eq : (fun i : Fin (n + 1) => (r :: List.replicate n (0 : E)).getD i.val 0) =
      Fin.cons r (fun _ => 0) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp only [List.getD, Fin.val_succ, List.getElem?_cons_succ, List.getElem?_replicate,
        j.isLt, ite_true, Option.getD_some, Fin.cons_succ]
  rw [point_eq]
  exact gkr_mle_line n values r

/-- The two memory words addressed by the public-input line. -/
def publicMemoryWord {prog : Program} (q : Stack prog) (index : Fin 2) : E :=
  (imageOf q.execution.data).2
    ⟨index.val % 2 ^ (imageOf q.execution.data).1,
      Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- The memory line is affine in exactly the two public addresses. -/
theorem boundaryValue_line {prog : Program} (q : Stack prog) (layout : Layout)
    (fits : q.Fits layout) (limb : Fin 3) (r : E) :
    boundaryValue q layout (r :: List.replicate (layout.memoryLog - 1) 0) (.memory limb) =
      (1 - r) * ofK ((publicMemoryWord q 0).limb limb) +
        r * ofK ((publicMemoryWord q 1).limb limb) := by
  have positive : 0 < layout.memoryLog := lt_of_lt_of_le (by decide : 0 < minLogMem) fits.1.2.1
  have size : layout.memoryLog - 1 + 1 = layout.memoryLog := by omega
  exact (congrArg (fun n => Protocol.mle n
    (fun i => ofK (((imageOf q.execution.data).2
      ⟨i % 2 ^ (imageOf q.execution.data).1, Nat.mod_lt _ (Nat.two_pow_pos _)⟩).limb limb))
      (r :: List.replicate (layout.memoryLog - 1) 0)) size.symm).trans
        (logical_mle_line _ _ r)

/-- Both public addresses lie in any stack with a valid announced memory size. -/
theorem publicMemoryWord_read {prog : Program} (q : Stack prog) (layout : Layout)
    (fits : q.Fits layout) (index : Fin 2) :
    (imageOf q.execution.data).2.read (gpow index.val) = some (publicMemoryWord q index) := by
  have lower : 1 ≤ (imageOf q.execution.data).1 := by
    rw [fits.2.2.1]
    exact (by decide : 1 ≤ minLogMem).trans fits.1.2.1
  have upper : (imageOf q.execution.data).1 < 64 := by
    rw [fits.2.2.1]
    exact lt_of_le_of_lt fits.1.2.2 (by decide : maxLogMem < 64)
  have two_le : 2 ≤ 2 ^ (imageOf q.execution.data).1 :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) lower
  have bounded := index.isLt.trans_le two_le
  have read := MemImage.read_gpow upper (imageOf q.execution.data).2 ⟨index.val, bounded⟩
  simpa only [publicMemoryWord, Nat.mod_eq_of_lt bounded] using read

/-- Public-boundary semantics are exactly the two memory-word equalities under the fixed layout. -/
theorem publicBoundary_iff_words {prog : Program} (q : Stack prog) (layout : Layout)
    (fits : q.Fits layout) (input : PublicInput) :
    q.execution.PublicBoundary input ↔
      publicMemoryWord q 0 = input.word0 ∧ publicMemoryWord q 1 = input.word1 := by
  have lower : minLogMem ≤ (imageOf q.execution.data).1 := by
    rw [fits.2.2.1]
    exact fits.1.2.1
  have upper : (imageOf q.execution.data).1 ≤ maxLogMem := by
    rw [fits.2.2.1]
    exact fits.1.2.2
  have read0 := publicMemoryWord_read q layout fits 0
  have read1 := publicMemoryWord_read q layout fits 1
  change (imageOf q.execution.data).2.read (gpow 0) = some (publicMemoryWord q 0) at read0
  change (imageOf q.execution.data).2.read (gpow 1) = some (publicMemoryWord q 1) at read1
  simp only [Witness.PublicBoundary, lower, upper, true_and, read0, read1, Option.some.injEq]

/-- One public limb discrepancy along the verifier's affine line. -/
def publicLineError {prog : Program} (q : Stack prog) (input : PublicInput) (limb : Fin 3) (r : E) : E :=
  (1 - r) * (ofK ((publicMemoryWord q 0).limb limb) - ofK (input.word0.limb limb)) +
    r * (ofK ((publicMemoryWord q 1).limb limb) - ofK (input.word1.limb limb))

/-- The three derived claims are precisely the three affine limb discrepancies. -/
theorem publicInputClaims_hold_iff {prog : Program} (q : Stack prog) (layout : Layout)
    (fits : q.Fits layout) (input : PublicInput) (r : E) :
    (∀ claim ∈ publicInputClaims layout input r, claim.Holds q layout) ↔
      ∀ limb, publicLineError q input limb r = 0 := by
  have each (limb : Fin 3) :
      (⟨.boundary (.memory limb), r :: List.replicate (layout.memoryLog - 1) 0,
        if limb.val = 0 then (1 - r) * ofK (input.lanes 0) + r * ofK (input.lanes 2)
        else if limb.val = 1 then (1 - r) * ofK (input.lanes 1) + r * ofK (input.lanes 3)
        else 0⟩ : ColumnClaim).Holds q layout ↔ publicLineError q input limb r = 0 := by
    change _ = boundaryValue q layout _ (.memory limb) ↔ _
    rw [boundaryValue_line q layout fits]
    have value : (if limb.val = 0 then (1 - r) * ofK (input.lanes 0) + r * ofK (input.lanes 2)
        else if limb.val = 1 then (1 - r) * ofK (input.lanes 1) + r * ofK (input.lanes 3)
        else 0) = (1 - r) * ofK (input.word0.limb limb) + r * ofK (input.word1.limb limb) := by
      fin_cases limb
      · rfl
      · rfl
      · change 0 = (1 - r) * ofK 0 + r * ofK 0
        rw [show ofK 0 = 0 from map_zero (algebraMap K E), mul_zero, mul_zero, add_zero]
    rw [value]
    dsimp only [publicLineError]
    constructor <;> intro equal <;> linear_combination -equal
  simp only [publicInputClaims, List.forall_mem_map, List.mem_finRange, forall_true_left]
  exact forall_congr' each

/-- A correct public boundary makes the derived line claims true at every challenge. -/
theorem publicBoundary_line {prog : Program} (q : Stack prog) (layout : Layout)
    (fits : q.Fits layout) (input : PublicInput) (known : q.execution.PublicBoundary input) (r : E) :
    ∀ claim ∈ publicInputClaims layout input r, claim.Holds q layout := by
  apply (publicInputClaims_hold_iff q layout fits input r).mpr
  obtain ⟨zero, one⟩ := (publicBoundary_iff_words q layout fits input).mp known
  intro limb
  simp only [publicLineError, zero, one, sub_self, mul_zero, add_zero]

/-- Truth of the public line at all challenges forces both canonical public words. -/
theorem publicBoundary_iff_lines {prog : Program} (q : Stack prog) (layout : Layout)
    (fits : q.Fits layout) (input : PublicInput) :
    q.execution.PublicBoundary input ↔ ∀ r limb, publicLineError q input limb r = 0 := by
  constructor
  · intro known r
    exact (publicInputClaims_hold_iff q layout fits input r).mp
      (publicBoundary_line q layout fits input known r)
  · intro known
    apply (publicBoundary_iff_words q layout fits input).mpr
    constructor
    · apply E.ext
      intro limb
      apply ofK_injective
      have zero := known 0 limb
      simpa only [publicLineError, sub_zero, one_mul, zero_mul, add_zero, sub_eq_zero] using zero
    · apply E.ext
      intro limb
      apply ofK_injective
      have one := known 1 limb
      simpa only [publicLineError, sub_self, zero_mul, one_mul, zero_add, sub_eq_zero] using one

/-- A false public boundary survives the single shared line point only at one affine root. -/
theorem publicInput_local_le {prog : Program} (q : Stack prog) (layout : Layout)
    (fits : q.Fits layout) (input : PublicInput) :
    Pr{let r ← ($ᵗ E)}[¬ q.execution.PublicBoundary input ∧
      ∀ claim ∈ publicInputClaims layout input r, claim.Holds q layout] ≤ overE 1 := by
  classical
  by_cases known : q.execution.PublicBoundary input
  · exact (prEvent_mono _ _ (fun _ => False) (fun _ bad => bad.1 known)).trans
      (by simp only [prEvent_false, zero_le])
  obtain ⟨point, limb, nonzero⟩ : ∃ point limb, publicLineError q input limb point ≠ 0 := by
    by_contra absent
    apply known
    apply (publicBoundary_iff_lines q layout fits input).mpr
    intro point limb
    by_contra nonzero
    exact absent ⟨point, limb, nonzero⟩
  let a := ofK ((publicMemoryWord q 0).limb limb) - ofK (input.word0.limb limb)
  let b := ofK ((publicMemoryWord q 1).limb limb) - ofK (input.word1.limb limb)
  let polynomial : Polynomial E := Polynomial.C a * (1 - Polynomial.X) + Polynomial.C b * Polynomial.X
  have evaluate (r : E) : polynomial.eval r = publicLineError q input limb r := by
    simp only [polynomial, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, publicLineError, a, b]
    ring
  have different : polynomial ≠ 0 := by
    intro zero
    apply nonzero
    rw [← evaluate, zero, Polynomial.eval_zero]
  have degree : polynomial.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      exact (Polynomial.natDegree_sub_le _ _).trans (by
        simpa only [Polynomial.natDegree_one, Polynomial.natDegree_X] using
          (by decide : max (0 : ℕ) 1 ≤ 1))
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X])
  refine (prEvent_mono _ _ (fun r => polynomial.eval r = (0 : Polynomial E).eval r) ?_).trans ?_
  · intro r event
    rw [evaluate, Polynomial.eval_zero]
    exact (publicInputClaims_hold_iff q layout fits input r).mp event.2 limb
  · have bound := Keccak.Gkr.polynomial_collision_bound polynomial 0 different
        (Polynomial.natDegree_le_iff_degree_le.mp degree) (by simp)
    rw [uniformField_prEvent] at bound
    simpa only [overE, Nat.cast_one] using bound

end
end LeanVmSecurity.Compose
