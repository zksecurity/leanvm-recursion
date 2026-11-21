/-
  Recursion.Rom.Hits

  A fresh hash answer of the verifier is rarely one of the digests the adversary's output fixed.
-/

module

public import LeanVM.Protocol.EndToEnd.Sound.Extractor

/-!
# Hitting fixed digests

leanVM's `Sound.prEvent_logged2_root_le` bounds the probability that a fresh hash answer of the
verifier, past the adversary's log, is the one root the adversary announced. For a list of at most
`M` digests the adversary's output fixes, a fresh answer hits one of them (`Hits`) with probability
at most `M / 2^256` (`sum_ind_mem_le`; the bound on a two-stage log is
`Recursion.Rpm.prEvent_logged2T_hits_le`).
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

end
end Recursion.Rom
