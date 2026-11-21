/-
  Recursion.Salted.Proof.Derived

  The log of two random functions read as the log of the hash under a seed: the salt's string
  answered at the guest's IV input, a keyed input answered at its payload, the permutation's
  entries kept; and leanVM's potential on that log.
-/

module

public import Recursion.Salted.Proof.Step
public import Recursion.Rom.Hits
public import Recursion.Salted.Records

/-!
# The log under the seed

Fix a guest program and a salt; `s₀` is the salt's string (the salt, then the IV input) and `iv`
the IV input. The salted verifier hashes with the answers under the seed `σ`: `σ` itself at `iv`,
and at another input `x` the hash of the keyed input `σ ‖ 0^240 ‖ x` (`keyedAnswersWith`). Its
compiled run is leanVM's on the **derived log** (`derive`): of a hash entry, the salt's string is
read as `iv` and a keyed input under `σ` as its payload; other hash entries are dropped and the
permutation's entries are kept. Without the salt's string in the log there is no seed and only the
permutation's entries are kept.

* `lookH_derive_iv`, `lookH_derive_keyed`: the derived log answers `iv` as the log answers `s₀`, and
  another input as the log answers its keyed input; `lookF_derive`: the permutation's answers are
  the log's.
* `derivedPot`: leanVM's potential of the doom of a proof's challenge groups (`anyProofDoom`) at the
  derived log of the log's own seed. `derivedPot_logStepBelow`: below `N` entries a fresh answer
  raises it by at most `2^-128 + 6N/2^256` in expectation: a permutation answer as leanVM's step
  inequality at that doom (`step_ineqF_of_group`), a keyed hash answer as leanVM's hash step, the
  salt's string by the hash step and the share of seeds under which an earlier hash input is a
  keyed input.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom
open LeanVM.Protocol.EndToEnd.Sound
open scoped ENNReal

@[expose] public section

/- The enumerations of `Digest` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## The derived log -/

/-- **The payload under `σ`** of a hash input: `x` for the keyed input `σ ‖ 0^240 ‖ x`, unless `x`
is `iv`. -/
def unkey (iv : Bytes) (σ : Digest) (y : Bytes) : Option Bytes :=
  if y.take 272 = digestBytes σ ++ List.replicate 240 0 ∧ y.drop 272 ≠ iv then some (y.drop 272)
  else none

theorem unkey_eq_some {iv : Bytes} {σ : Digest} {y x : Bytes} :
    unkey iv σ y = some x ↔ y = keyedInput σ x ∧ x ≠ iv := by
  have hl : (digestBytes σ ++ List.replicate 240 (0 : UInt8)).length = 272 := by
    rw [List.length_append, digestBytes_length, List.length_replicate]
  unfold unkey keyedInput
  split
  · rename_i h
    simp only [Option.some.injEq]
    constructor
    · rintro rfl
      refine ⟨?_, h.2⟩
      rw [← h.1, List.take_append_drop]
    · rintro ⟨rfl, -⟩
      rw [List.drop_left' hl]
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    rintro ⟨rfl, hx⟩
    exact h ⟨List.take_left' hl, by rwa [List.drop_left' hl]⟩

/-- **The input a hash entry is read at** under the seed `σ?`: `iv` for the salt's string `s₀`,
the payload of a keyed input under the seed. -/
def readInput (s₀ iv : Bytes) (σ? : Option Digest) (y : Bytes) : Option Bytes :=
  if y = s₀ then some iv else σ?.bind fun σ ↦ unkey iv σ y

/-- **An entry of the derived log.** -/
def deriveEntry (s₀ iv : Bytes) (σ? : Option Digest) : Entry → Option Entry
  | .inl (y, d) => (readInput s₀ iv σ? y).map fun x ↦ .inl (x, d)
  | .inr p => some (.inr p)

/-- **The derived log** under the seed `σ?`. -/
def derive (s₀ iv : Bytes) (σ? : Option Digest) (ℓ : Log) : Log :=
  ℓ.filterMap (deriveEntry s₀ iv σ?)

variable {s₀ iv : Bytes}

theorem derive_append (σ? : Option Digest) (ℓ : Log) (e : Entry) :
    derive s₀ iv σ? (ℓ ++ [e]) = derive s₀ iv σ? ℓ ++ (deriveEntry s₀ iv σ? e).toList := by
  simp only [derive, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  cases deriveEntry s₀ iv σ? e <;> rfl

theorem length_derive_le (σ? : Option Digest) (ℓ : Log) :
    (derive s₀ iv σ? ℓ).length ≤ ℓ.length :=
  List.length_filterMap_le _ _

theorem rightOf_cons_inl (p : Bytes × Digest) (ℓ : Log) : rightOf (.inl p :: ℓ) = rightOf ℓ := rfl

theorem rightOf_cons_inr (p : KeccakState × KeccakState) (ℓ : Log) :
    rightOf (.inr p :: ℓ) = p :: rightOf ℓ := rfl

theorem leftOf_cons_inl (p : Bytes × Digest) (ℓ : Log) : leftOf (.inl p :: ℓ) = p :: leftOf ℓ :=
  rfl

theorem leftOf_cons_inr (p : KeccakState × KeccakState) (ℓ : Log) :
    leftOf (.inr p :: ℓ) = leftOf ℓ := rfl

theorem rightOf_derive (σ? : Option Digest) : ∀ ℓ : Log,
    rightOf (derive s₀ iv σ? ℓ) = rightOf ℓ
  | [] => rfl
  | .inl (y, d) :: ℓ => by
    have ih := rightOf_derive σ? ℓ
    simp only [derive] at ih ⊢
    rcases h : readInput s₀ iv σ? y with _ | x <;>
      simp [deriveEntry, h, rightOf_cons_inl, ih]
  | .inr p :: ℓ => by
    have ih := rightOf_derive σ? ℓ
    simp only [derive] at ih ⊢
    simp [deriveEntry, rightOf_cons_inr, ih]

theorem lookF_derive (σ? : Option Digest) (ℓ : Log) : lookF (derive s₀ iv σ? ℓ) = lookF ℓ := by
  funext s
  simp only [lookF, lookR, rightOf_derive]

theorem leftOf_derive (σ? : Option Digest) : ∀ ℓ : Log,
    leftOf (derive s₀ iv σ? ℓ) =
      (leftOf ℓ).filterMap fun p ↦ (readInput s₀ iv σ? p.1).map fun x ↦ (x, p.2)
  | [] => rfl
  | .inl (y, d) :: ℓ => by
    have ih := leftOf_derive σ? ℓ
    simp only [derive] at ih ⊢
    rcases h : readInput s₀ iv σ? y with _ | x <;>
      simp [deriveEntry, h, leftOf_cons_inl, ih]
  | .inr p :: ℓ => by
    have ih := leftOf_derive σ? ℓ
    simp only [derive] at ih ⊢
    simp [deriveEntry, leftOf_cons_inr, ih]

/-- A lookup through a relabelling of the inputs that reads one input `y` at `x`. -/
theorem pairLookup_filterMap {R : Type} (F : Bytes → Option Bytes) {x y : Bytes}
    (hF : ∀ y', F y' = some x ↔ y' = y) :
    ∀ L : List (Bytes × R),
      pairLookup (L.filterMap fun p ↦ (F p.1).map fun x' ↦ (x', p.2)) x = pairLookup L y
  | [] => rfl
  | (y', d) :: L => by
    have ih := pairLookup_filterMap F hF L
    simp only [List.filterMap_cons, pairLookup]
    by_cases hy : y' = y
    · subst hy
      rw [(hF y').2 rfl]
      simp [pairLookup]
    · rcases hF' : F y' with _ | x'
      · simp [hy, ih]
      · have hx : x' ≠ x := fun h ↦ hy ((hF y').1 (h ▸ hF'))
        simp [pairLookup, hx, hy, ih]

theorem lookH_derive_of (σ? : Option Digest) (ℓ : Log) {x y : Bytes}
    (hF : ∀ y', readInput s₀ iv σ? y' = some x ↔ y' = y) :
    lookH (derive s₀ iv σ? ℓ) x = lookH ℓ y := by
  simp only [lookH, lookL, leftOf_derive]
  exact pairLookup_filterMap _ hF _

/-- **The derived log answers `iv` as the log answers the salt's string.** -/
theorem lookH_derive_iv (σ : Digest) (ℓ : Log) :
    lookH (derive s₀ iv (some σ) ℓ) iv = lookH ℓ s₀ := by
  refine lookH_derive_of _ ℓ fun y' ↦ ?_
  unfold readInput
  split
  · rename_i h
    simp [h]
  · rename_i h
    simp only [Option.bind_some, unkey_eq_some, ne_eq, not_true_eq_false, and_false, false_iff]
    exact h

/-- **The derived log answers another input as the log answers its keyed input.** -/
theorem lookH_derive_keyed (hs : ∀ σ x, s₀ ≠ keyedInput σ x) (σ : Digest) (ℓ : Log) {x : Bytes}
    (hx : x ≠ iv) : lookH (derive s₀ iv (some σ) ℓ) x = lookH ℓ (keyedInput σ x) := by
  refine lookH_derive_of _ ℓ fun y' ↦ ?_
  unfold readInput
  split
  · rename_i h
    subst h
    simp only [Option.some.injEq]
    constructor
    · intro h; exact absurd h.symm hx
    · intro h; exact absurd h (hs σ x)
  · simp only [Option.bind_some, unkey_eq_some]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩

/-! ## The potential on the derived log -/

variable (s₀ iv) in
/-- **The potential on the derived log**: leanVM's potential of the doom of a proof's challenge
groups for every statement, at the log derived under the log's own seed, its answer at the salt's
string. -/
noncomputable def derivedPot (ℓ : Log) : ℝ≥0∞ :=
  pot anyProofDoom SecondDigest.leanVmSeeds₂ SecondDigest.anyProgram₂ (derive s₀ iv (lookH ℓ s₀) ℓ)

theorem derivedPot_nil : derivedPot s₀ iv [] = 0 := pot_nil _ _ _

theorem lookH_append_inl (ℓ : Log) (x y : Bytes) (u : Digest) :
    lookH (ℓ ++ [.inl (x, u)]) y = (lookH ℓ y).or (if x = y then some u else none) := by
  simp only [lookH, lookL_append]
  congr 1

theorem lookH_append_inr (ℓ : Log) (p : KeccakState × KeccakState) (y : Bytes) :
    lookH (ℓ ++ [.inr p]) y = lookH ℓ y := by
  simp only [lookH, lookL_append]
  simp [lookL, leftOf]

theorem mem_hIns_iff' (ℓ : Log) (x : Bytes) : x ∈ hIns ℓ ↔ lookH ℓ x ≠ none := by
  rw [Ne, lookL_eq_none_iff, not_not]
  rfl

/-- **The seeds under which an earlier hash input is a keyed input**: the digests whose bytes start
one of the log's hash inputs. -/
noncomputable def keySeeds (ℓ : Log) : List Digest := by
  classical
  exact (hIns ℓ).map fun y ↦ if h : ∃ u : Digest, digestBytes u = y.take 32 then h.choose else 0

theorem mem_keySeeds {ℓ : Log} {u : Digest} {y x : Bytes} (hy : y ∈ hIns ℓ)
    (hu : unkey iv u y = some x) : u ∈ keySeeds ℓ := by
  classical
  obtain ⟨rfl, -⟩ := unkey_eq_some.1 hu
  have htake : (keyedInput u x).take 32 = digestBytes u := by
    rw [keyedInput, List.append_assoc, List.take_left' (digestBytes_length u)]
  have hex : ∃ u' : Digest, digestBytes u' = (keyedInput u x).take 32 := ⟨u, htake.symm⟩
  refine List.mem_map.2 ⟨_, hy, ?_⟩
  simp only [hex, ↓reduceDIte]
  exact digestBytes_injective (hex.choose_spec.trans htake)

theorem length_keySeeds (ℓ : Log) : (keySeeds ℓ).length ≤ ℓ.length := by
  simp only [keySeeds, List.length_map, hIns]
  exact List.length_filterMap_le _ _

/-- Without the salt's string in the log and under a seed that keys none of its hash inputs, the
derived log is the one without a seed. -/
theorem derive_eq_none_of {ℓ : Log} {u : Digest} (h₀ : lookH ℓ s₀ = none)
    (hu : u ∉ keySeeds ℓ) : derive s₀ iv (some u) ℓ = derive s₀ iv none ℓ := by
  unfold derive
  refine List.filterMap_congr fun e he ↦ ?_
  rcases e with ⟨y, d⟩ | p
  · have hy : y ∈ hIns ℓ := List.mem_map.2 ⟨(y, d), mem_leftOf.2 he, rfl⟩
    have hne : y ≠ s₀ := by
      rintro rfl
      exact (mem_hIns_iff' ℓ y).1 hy h₀
    have hk : unkey iv u y = none := by
      rcases hk : unkey iv u y with _ | x
      · rfl
      · exact absurd (mem_keySeeds hy hk) hu
    simp [deriveEntry, readInput, hne, hk]
  · rfl

/-- **The potential on the derived log rises slowly**: below `N` entries, a fresh answer raises it
by at most `2^-128 + 6N/2^256` in expectation. -/
theorem derivedPot_logStepBelow (hs : ∀ σ x, s₀ ≠ keyedInput σ x) (N : ℕ) :
    LogStepBelow N (derivedPot s₀ iv) ((2 : ℝ≥0∞)⁻¹ ^ 128 + ((6 * N : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have hoffs : SecondDigest.leanVmSeeds₂.offs.length = 0 := rfl
  have hfb : ∀ m : ℕ, m < N → (((5 + SecondDigest.leanVmSeeds₂.offs.length) * (m + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256 ≤
      ((6 * N : ℕ) : ℝ≥0∞) / 2 ^ 256 := fun m hm ↦
    ENNReal.div_le_div_right (by rw [hoffs]; exact_mod_cast (by omega)) _
  have hcard : (Fintype.card Digest : ℝ≥0∞) = 2 ^ 256 := by
    rw [card_digest, Nat.cast_pow, Nat.cast_ofNat]
  refine ⟨fun ℓ x hN hx ↦ ?_, fun ℓ t hN ht ↦ ?_⟩
  · have hx' : lookH ℓ x = none := (lookL_eq_none_iff ℓ x).2 hx
    have hm : (derive s₀ iv (lookH ℓ s₀) ℓ).length < N :=
      (length_derive_le _ ℓ).trans_lt hN
    rcases h₀ : lookH ℓ s₀ with _ | σ
    · rw [h₀] at hm
      by_cases hxs : x = s₀
      · subst hxs
        have hpt : ∀ u, derivedPot x iv (ℓ ++ [.inl (x, u)]) ≤ ind (u ∈ keySeeds ℓ) +
            ind (BadH SecondDigest.leanVmSeeds₂ (derive x iv none ℓ) iv u) + derivedPot x iv ℓ := by
          intro u
          have hseed : lookH (ℓ ++ [.inl (x, u)]) x = some u := by
            rw [lookH_append_inl, h₀]; simp
          have hder : derive x iv (some u) (ℓ ++ [.inl (x, u)]) =
              derive x iv (some u) ℓ ++ [.inl (iv, u)] := by
            rw [derive_append]; simp [deriveEntry, readInput]
          unfold derivedPot
          rw [hseed, hder, h₀]
          by_cases hu : u ∈ keySeeds ℓ
          · rw [ind_of hu]
            exact (pot_le_one _ _ _ _).trans (le_self_add.trans le_self_add)
          · rw [ind_of_not hu, zero_add, derive_eq_none_of h₀ hu]
            exact pot_append_inl_le _ _ _ _
        refine (ENNReal.div_le_div_right (Finset.sum_le_sum fun u _ ↦ hpt u) _).trans ?_
        rw [avg_add_const, Finset.sum_add_distrib, ENNReal.add_div, add_comm _ (derivedPot x iv ℓ)]
        have hA : (∑ u, ind (u ∈ keySeeds ℓ)) / (Fintype.card Digest : ℝ≥0∞) ≤
            ((keySeeds ℓ).length : ℝ≥0∞) / 2 ^ 256 := by
          rw [hcard]
          exact ENNReal.div_le_div_right (Recursion.Rom.sum_ind_mem_le _) _
        have hB := sum_badH_div_le SecondDigest.leanVmSeeds₂ (derive x iv none ℓ) iv
        refine add_le_add le_rfl ((add_le_add hA hB).trans ?_)
        rw [hoffs, ← ENNReal.add_div, ← Nat.cast_add]
        refine le_add_left (ENNReal.div_le_div_right ?_ _)
        have h1 := length_keySeeds ℓ
        have h2 := length_derive_le (s₀ := x) (iv := iv) none ℓ
        exact_mod_cast (by omega)
      · have heq : ∀ u, derivedPot s₀ iv (ℓ ++ [.inl (x, u)]) = derivedPot s₀ iv ℓ := by
          intro u
          unfold derivedPot
          have hseed : lookH (ℓ ++ [.inl (x, u)]) s₀ = none := by
            rw [lookH_append_inl, h₀]; simp [hxs]
          rw [hseed, h₀, derive_append]
          simp [deriveEntry, readInput, hxs]
        simp only [heq]
        exact (avg_le_of_le fun _ ↦ le_rfl).trans le_self_add
    · rw [h₀] at hm
      have hxs : x ≠ s₀ := by
        rintro rfl
        rw [hx'] at h₀
        cases h₀
      have hseed : ∀ u, lookH (ℓ ++ [.inl (x, u)]) s₀ = some σ := by
        intro u; rw [lookH_append_inl, h₀]; rfl
      rcases hr : readInput s₀ iv (some σ) x with _ | x'
      · have heq : ∀ u, derivedPot s₀ iv (ℓ ++ [.inl (x, u)]) = derivedPot s₀ iv ℓ := by
          intro u
          unfold derivedPot
          rw [hseed, h₀, derive_append]
          simp [deriveEntry, hr]
        simp only [heq]
        exact (avg_le_of_le fun _ ↦ le_rfl).trans le_self_add
      · have heq : ∀ u, derivedPot s₀ iv (ℓ ++ [.inl (x, u)]) =
            pot anyProofDoom SecondDigest.leanVmSeeds₂ SecondDigest.anyProgram₂ (derive s₀ iv (some σ) ℓ ++ [.inl (x', u)]) := by
          intro u
          unfold derivedPot
          rw [hseed, derive_append]
          simp [deriveEntry, hr]
        simp only [heq]
        refine (step_ineqH _ _ x').trans ?_
        unfold derivedPot
        rw [h₀]
        exact add_le_add le_rfl ((hfb _ hm).trans le_add_self)
  · have ht' : lookF ℓ t = none := (lookR_eq_none_iff ℓ t).2 ht
    have hm : (derive s₀ iv (lookH ℓ s₀) ℓ).length < N :=
      (length_derive_le _ ℓ).trans_lt hN
    have heq : ∀ u, derivedPot s₀ iv (ℓ ++ [.inr (t, u)]) =
        pot anyProofDoom SecondDigest.leanVmSeeds₂ SecondDigest.anyProgram₂ (derive s₀ iv (lookH ℓ s₀) ℓ ++ [.inr (t, u)]) := by
      intro u
      unfold derivedPot
      rw [show lookH (ℓ ++ [.inr (t, u)]) s₀ = lookH ℓ s₀ from lookH_append_inr _ _ _,
        derive_append]
      rfl
    simp only [heq]
    refine (step_ineqF_of_group anyProofDoom_group _ t (by rw [lookF_derive]; exact ht')).trans ?_
    exact add_le_add le_rfl (add_le_add le_rfl (hfb _ hm))

end
end Recursion.Salted
