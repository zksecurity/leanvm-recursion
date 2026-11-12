/-
  Recursion.Rom.Hits

  A fresh hash answer of the verifier is rarely one of the digests the adversary's output fixed.
-/

module

public import LeanVM.Protocol.EndToEnd.Sound.Extractor

/-!
# Hitting fixed digests

leanVM's `Sound.prEvent_logged2_root_le` bounds the probability that a fresh hash answer of the
verifier, past the adversary's log, is the one root the adversary announced. `prEvent_logged2_hits_le`
is the same for a list of digests the adversary's output fixes, of at most `M` digests: each fresh
answer is one of them with probability at most `M / 2^256`.
-/

namespace Recursion.Rom

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom
open LeanVM.Protocol.EndToEnd.Sound
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/- The enumerations of `Digest` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-- A hash entry past the adversary's log answers one of the digests `T`. -/
def Hits (T : List Digest) (ℓ₀ ℓ : Log) : Prop :=
  ∃ y r, r ∈ T ∧ .inl (y, r) ∈ ℓ.drop ℓ₀.length

theorem sum_ind_mem_le (l : List Digest) : ∑ u : Digest, ind (u ∈ l) ≤ l.length := by
  classical
  calc ∑ u : Digest, ind (u ∈ l) = ((Finset.univ.filter (· ∈ l)).card : ℝ≥0∞) := by
        rw [Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        simp only [ind]
        split <;> simp_all
    _ ≤ (l.toFinset.card : ℝ≥0∞) := by
        exact_mod_cast Finset.card_le_card fun u hu ↦ by simpa using hu
    _ ≤ l.length := by exact_mod_cast List.toFinset_card_le l

/-- **The verifier rarely answers a fixed digest afresh**: the probability that a fresh hash
answer of the verifier, past the adversary's log, is one of at most `M` digests the adversary's
output fixes is at most `M / 2^256` per verifier query. -/
theorem prEvent_logged2_hits_le {α : Type} (A : OracleComp KeccakCalls α)
    (V : α → OracleComp KeccakCalls Bool) (QV : ℕ) (hV : ∀ a, IsTotalQueryBound (V a) QV)
    (T : α → List Digest) (M : ℕ) (hT : ∀ a, (T a).length ≤ M) :
    Pr{let w ← logged2 A V}[¬ w.1.2 <+: w.2.2 ∨ Hits (T w.1.1) w.1.2 w.2.2] ≤
      QV * ((M : ℝ≥0∞) / 2 ^ 256) := by
  unfold logged2
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun p _ ↦ ?_
  rw [prEvent_map]
  let Φ : Log → ℝ≥0∞ := fun ℓ ↦ ind (Hits (T p.1) p.2 ℓ)
  have hdrop : ∀ (ℓ : Log) (e : Entry), (ℓ ++ [e]).drop p.2.length ⊆ ℓ.drop p.2.length ++ [e] := by
    intro ℓ e x hx
    rw [List.drop_append] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (List.mem_of_mem_drop hx)
  have hΦ : LogFreshStepBound Φ ((M : ℝ≥0∞) / 2 ^ 256) := by
    rw [logFreshStepBound_iff]
    refine ⟨fun ℓ t _ ↦ ?_, fun ℓ t _ ↦ ?_⟩
    · have hstep : ∀ u, Φ (ℓ ++ [.inl (t, u)]) ≤ ind (u ∈ T p.1) + Φ ℓ := fun u ↦ by
        refine (ind_mono ?_).trans ((ind_or_le _ _).trans (le_of_eq (add_comm _ _)))
        rintro ⟨y, r, hr, hx⟩
        rcases List.mem_append.mp (hdrop ℓ _ hx) with hx | hx
        · exact Or.inl ⟨y, r, hr, hx⟩
        · rw [List.mem_singleton] at hx
          cases hx
          exact Or.inr hr
      have h1 : (∑ u, Φ (ℓ ++ [.inl (t, u)])) / Fintype.card Digest ≤
          (∑ u, (ind (u ∈ T p.1) + Φ ℓ)) / Fintype.card Digest :=
        ENNReal.div_le_div_right (Finset.sum_le_sum fun u _ ↦ hstep u) _
      rw [avg_add_const] at h1
      refine h1.trans ?_
      have h2 : (∑ u, ind (u ∈ T p.1)) / Fintype.card Digest ≤ (M : ℝ≥0∞) / 2 ^ 256 := by
        rw [card_digest, Nat.cast_pow, Nat.cast_ofNat]
        exact ENNReal.div_le_div_right ((sum_ind_mem_le _).trans (by exact_mod_cast hT p.1)) _
      rw [add_comm]
      exact add_le_add le_rfl h2
    · have hstep : ∀ u, Φ (ℓ ++ [.inr (t, u)]) ≤ Φ ℓ := fun u ↦ by
        refine ind_mono ?_
        rintro ⟨y, r, hr, hx⟩
        rcases List.mem_append.mp (hdrop ℓ _ hx) with hx | hx
        · exact ⟨y, r, hr, hx⟩
        · simp at hx
      exact (avg_le_of_le hstep).trans le_self_add
  dsimp only
  refine (prEvent_run_loggedRO_le_of_freshStepBound hΦ (V p.1) QV (hV p.1) p.2
    (fun _ ℓ ↦ ¬ p.2 <+: ℓ ∨ Hits (T p.1) p.2 ℓ) ?_).trans ?_
  · intro z hz hev
    have hpre := (simulateQ_look_of_mem_support _ p.2 z hz).1
    rcases hev with hn | hr
    · exact absurd hpre hn
    · exact (ind_of hr).ge
  · simp [Φ, Hits, ind]

end
end Recursion.Rom
