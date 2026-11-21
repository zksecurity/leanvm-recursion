/-
  Recursion.Salted.Proof.Step

  leanVM's step inequality of the random-oracle potential, for a doom predicate whose groups escape
  rarely from the boundaries where it holds; and the doom of a proof's challenge groups for every
  statement.
-/

module

public import Recursion.Salted.Proof.Win
public import Recursion.SecondDigest.Split
public import Recursion.SecondDigest.Statements

/-!
# The step inequality at any rarely escaped doom

leanVM's potential (`pot`) is defined for any predicate `D` on histories; its step inequality for a
fresh permutation answer (`step_ineqF`) uses of a certificate only that the escape of a group from
a reachable boundary where `D` holds, discounted by the proof of work before the group, is at most
`εmax`. `step_ineqF_of_group` is that inequality with this as its hypothesis (`GroupBound`), and
its proof is leanVM's (`term_step_new`, `step_ineqF`).

**The doom for every statement** (`anyProofDoom`): past a statement's root, the doom of a proof's
challenge groups for that statement (`ProofDoom`). `anyProofDoom_group`: its groups escape rarely,
with `εmax = 2^-128`, from `proofDoom_group`, as leanVM's `anyCert` carries its certificates.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom
open LeanVM.Protocol.EndToEnd.Sound
open scoped ENNReal

@[expose] public section

/- The enumerations of `Digest` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## The step inequality -/

/-- **The groups of `P` escape `D` rarely**: from every reachable boundary of `P` at which `D`
holds, the group's escape from `D`, discounted by the proof of work before it, is at most
`εmax`. -/
def GroupBound (P : VerifierProgram Bool) (D : List Ev → Prop) (εmax : ℝ≥0∞) : Prop :=
  ∀ {h : List Ev} {p : VerifierProgram Bool}, P.Reachable h → Boundary h → P.after h = some p →
    D h → (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * esc D h p ≤ εmax

section Step

variable {X : Type} {σ : Seeds X} {P : VerifierProgram Bool} {D : List Ev → Prop} {εmax : ℝ≥0∞}

theorem ind_mul_esc_le_of_group (hg : GroupBound P D εmax) {h : List Ev}
    {p : VerifierProgram Bool} (hr : P.Reachable h) (hb : Boundary h) (ha : P.after h = some p) :
    ind (D h) * (2⁻¹ ^ min (grindBits h) 64 * esc D h p) ≤ εmax := by
  by_cases hD : D h
  · rw [ind_of hD, one_mul]
    exact hg hr hb ha hD
  · rw [ind_of_not hD, zero_mul]; exact bot_le

/-- **The new record averages to at most `εmax`** (leanVM's `term_step_new`). -/
theorem term_step_new_of_group (hg : GroupBound P D εmax) (ℓ : Log) (t : KeccakState) :
    (∑ u, ind (Fresh (ℓ ++ [.inr (t, u)]) u) *
        term D (ℓ ++ [.inr (t, u)]) ((stepF σ P ℓ (decode σ P ℓ) t).1, u)) /
          Fintype.card KeccakState ≤ εmax := by
  have hok := stepF_shapeOk (σ := σ) (P := P) ℓ t
  generalize (stepF σ P ℓ (decode σ P ℓ) t).1 = s at hok ⊢
  cases s with
  | none =>
    simp only [term, mul_zero, Finset.sum_const_zero, ENNReal.zero_div]
    exact bot_le
  | st h p pw =>
    obtain ⟨hr, hb, ha, hgb⟩ := hok
    have hcert := ind_mul_esc_le_of_group hg hr hb ha
    rw [hgb] at hcert
    have h1 : (∑ u, ind (Fresh (ℓ ++ [.inr (t, u)]) u) *
        term D (ℓ ++ [.inr (t, u)]) (Shape.st h p pw, u)) / Fintype.card KeccakState ≤
          (∑ u, powF pw u * (ind (D h) * esc D h p)) / Fintype.card KeccakState := by
      refine ENNReal.div_le_div_right (Finset.sum_le_sum fun u _ ↦ ?_) _
      simp only [term]
      by_cases hf : Fresh (ℓ ++ [.inr (t, u)]) u
      · rw [ind_of hf, one_mul, gv_fresh D hf]
        exact le_of_eq (by ring)
      · rw [ind_of_not hf, zero_mul]; exact bot_le
    have h2 : (∑ u, powF pw u * (ind (D h) * esc D h p)) / Fintype.card KeccakState =
        ((∑ u, powF pw u) / Fintype.card KeccakState) * (ind (D h) * esc D h p) := by
      rw [← Finset.sum_mul, ENNReal.mul_div_right_comm]
    rw [h2] at h1
    refine h1.trans ((mul_le_mul_left (powF_avg pw) _).trans ?_)
    rw [mul_left_comm]
    exact hcert
  | sq h p =>
    obtain ⟨hr, hb, ha, hgb⟩ := hok
    have hcert := ind_mul_esc_le_of_group hg hr hb ha
    rw [hgb, min_eq_left (Nat.zero_le _), pow_zero, one_mul] at hcert
    have heq : (∑ u, ind (Fresh (ℓ ++ [.inr (t, u)]) u) *
        term D (ℓ ++ [.inr (t, u)]) (Shape.sq h p, u)) / Fintype.card KeccakState =
          ind (D h) * ((∑ u, ind (Fresh (ℓ ++ [.inr (t, u)]) u) *
            gv1 D (ℓ ++ [.inr (t, u)]) u h p) / Fintype.card KeccakState) := by
      simp only [term]
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun u _ ↦ by ring
    rw [heq]
    exact (mul_le_mul_right (gv1_new D h p) _).trans hcert

/-- **The step inequality for the permutation, at a rarely escaped doom** (leanVM's
`step_ineqF`). -/
theorem step_ineqF_of_group (hg : GroupBound P D εmax) (ℓ : Log) (t : KeccakState)
    (ht : lookF ℓ t = none) :
    (∑ u, pot D σ P (ℓ ++ [.inr (t, u)])) / Fintype.card KeccakState ≤
      pot D σ P ℓ + (εmax + ((5 + σ.offs.length) * (ℓ.length + 1) : ℕ) / 2 ^ 256) := by
  by_cases hf : Fail σ ℓ
  · have h1 : pot D σ P ℓ = 1 := by simp only [pot, hf, ↓reduceIte]
    rw [h1]
    exact (avg_le_of_le fun u ↦ pot_le_one D σ P _).trans le_self_add
  have hpot : pot D σ P ℓ = min 1 (termSum D σ P ℓ) := by simp only [pot, hf, ↓reduceIte]
  set ℓ' := fun u : KeccakState ↦ ℓ ++ [.inr (t, u)] with hℓ'
  set s := (stepF σ P ℓ (decode σ P ℓ) t).1
  have hpt : ∀ u, pot D σ P (ℓ' u) ≤
      ind (BadF ℓ t u) + ind (Fresh (ℓ' u) u) * min 1 (termSum D σ P (ℓ' u)) := by
    intro u
    by_cases hb : BadF ℓ t u
    · rw [ind_of hb]; exact (pot_le_one D σ P _).trans le_self_add
    · have hnf : ¬ Fail σ (ℓ' u) := by
        rw [hℓ', fail_append]; exact fun h ↦ h.elim hf hb
      rw [ind_of_not hb, zero_add, ind_of (fresh_of_not_badF hb), one_mul]
      simp only [pot, hnf, ↓reduceIte, le_refl]
  have hsum : (∑ u, ind (Fresh (ℓ' u) u) * termSum D σ P (ℓ' u)) / Fintype.card KeccakState ≤
      termSum D σ P ℓ + εmax := by
    have hsplit : ∀ u, ind (Fresh (ℓ' u) u) * termSum D σ P (ℓ' u) =
        ((decode σ P ℓ).kinds.map fun κ ↦ ind (Fresh (ℓ' u) u) * term D (ℓ' u) κ).sum +
          ind (Fresh (ℓ' u) u) * term D (ℓ' u) (s, u) := by
      intro u
      simp only [termSum, hℓ', kinds_decode_append_inr, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, mul_add, List.sum_map_mul_left]
      rfl
    simp only [hsplit, Finset.sum_add_distrib]
    rw [ENNReal.add_div, sum_list_sum_comm, list_sum_div]
    refine add_le_add ?_ (term_step_new_of_group hg ℓ t)
    exact List.sum_le_sum fun κ _ ↦ term_step_old D ht κ
  have hfresh : (∑ u, ind (Fresh (ℓ' u) u) * min 1 (termSum D σ P (ℓ' u))) /
      Fintype.card KeccakState ≤ min 1 (termSum D σ P ℓ) + εmax := by
    refine (le_min ?_ ?_).trans (min_one_add_le _ _)
    · exact avg_le_of_le fun u ↦
        (mul_le_mul_left (ind_le_one _) _).trans ((one_mul _).le.trans (min_le_left _ _))
    · refine le_trans (ENNReal.div_le_div_right (Finset.sum_le_sum fun u _ ↦ ?_) _) hsum
      exact mul_le_mul_right (min_le_right _ _) _
  have hbad := sum_badF_div_le' σ ℓ t
  have h1 : (∑ u, pot D σ P (ℓ ++ [.inr (t, u)])) / Fintype.card KeccakState ≤
      (∑ u, (ind (BadF ℓ t u) +
        ind (Fresh (ℓ' u) u) * min 1 (termSum D σ P (ℓ' u)))) / Fintype.card KeccakState :=
    ENNReal.div_le_div_right (Finset.sum_le_sum fun u _ ↦ hpt u) _
  rw [Finset.sum_add_distrib, ENNReal.add_div] at h1
  refine h1.trans ((add_le_add hbad hfresh).trans (le_of_eq ?_))
  rw [hpot]
  ring

end Step

/-! ## The doom for every statement -/

/-- **The doom of a proof's challenge groups for every statement**: past a statement's root, the
statement's doom on the rest. -/
def anyProofDoom (h : List Ev) : Prop :=
  ∃ x, SecondDigest.stmtHistory₂ x <+: h ∧ ProofDoom (SecondDigest.seededSecondDigest x.1 x.2) (h.drop (SecondDigest.stmtHistory₂ x).length)

theorem anyProofDoom_iff (x : SecondDigest.Statement₂) (h' : List Ev) :
    anyProofDoom (SecondDigest.stmtHistory₂ x ++ h') ↔ ProofDoom (SecondDigest.seededSecondDigest x.1 x.2) h' := by
  constructor
  · rintro ⟨x', hx', hD⟩
    obtain rfl := SecondDigest.stmt₂_eq_of_prefix hx' (List.prefix_append _ _)
    simpa using hD
  · intro hD
    exact ⟨x, List.prefix_append _ _, by simpa using hD⟩

/-- **The doom for every statement escapes rarely**: at most `2^-128` from every reachable
boundary of `SecondDigest.anyProgram₂` at which it holds. -/
theorem anyProofDoom_group : GroupBound SecondDigest.anyProgram₂ anyProofDoom ((2 : ℝ≥0∞)⁻¹ ^ 128) := by
  intro h p hr hb ha hD
  obtain ⟨x, ⟨h', rfl⟩, hDx⟩ := hD
  simp only [List.drop_left] at hDx
  have hax := SecondDigest.after_stmtHistory₂ x
  rw [esc_drop (h₀ := SecondDigest.stmtHistory₂ x) (SecondDigest.commits_stmtHistory₂ x) (anyProofDoom_iff x), SecondDigest.grindBits_stmt₂]
  exact proofDoom_group (SecondDigest.seededSecondDigest x.1 x.2) (SecondDigest.secondDigestBadChallengesRare x.1 x.2) (reachable_drop hax (SecondDigest.commits_stmtHistory₂ x) hr h' rfl)
    (boundary_drop hb) (by rwa [after_drop hax] at ha) hDx

end
end Recursion
