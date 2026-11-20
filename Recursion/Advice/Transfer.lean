/-
  Recursion.Advice.Transfer

  The transfer from preset edges to advice: the decomposition of a set of permutations into pieces
  dense outside a few fixed edges, and the bound against advice.
-/

import Recursion.Advice.Eager

/-!
# From preset edges to advice

Fix a computation `D` of at most `q` calls of `π` and `π⁻¹`, an event `p`, and `β ≥ 1` with
`β^q ≤ 2`. Write `N` for the number of permutations and `P(π)` for the probability of `p` when `D`
runs against `π`.

**The pieces** (`exists_piece`). In a nonempty set `G` of permutations, call a set `L` of edges
*heavy* when the permutations of `G` containing `L` are more than `β^|L|` times their share among
all permutations: `|G ∩ containing L| · N > β^|L| · |containing L| · |G|`. Take `L` of largest size
among the empty set and the heavy sets. Then every set `τ` of edges is at most `β^|τ|` times as
heavy in `G ∩ containing L` as among all permutations containing `L`, because `L ∪ τ` is not heavy
when it is larger than `L`. This is the decomposition of Coretti, Dodis and Guo (Lemma 13 with
Claims 14 and 15). A uniform distribution on a set has min-entropy the logarithm of its size, so
their sources are sets here and their deficiencies ratios of sizes. Their density condition, a
min-entropy of at least `(1 - δ)` times the logarithm of a falling power of `N - |L|`, becomes a
probability of at most `β^|τ|` times the share of `τ` among the permutations containing `L`, so
that no comparison of a falling power with a power of `N` is needed (their `log(N/e)`, and the
condition `N ≥ 16`).

**A piece is bounded by its fixed edges** (`sum_piece_le`): with `sum_mul_prEvent_le_of_dense`
(their Claim 18, second part), the sum of `P` over the piece `G ∩ containing L` is at most
`β^q ≤ 2` times its size times the probability of `p` from the preset edges `L`.

**The size of the fixed edges.** A heavy `L` has `β^|L| · |G| < N` (`pow_mul_card_lt_of_heavy`).
As long as `|G|` exceeds a threshold `θ`, `β^|L| · θ < N`, which the parameters turn into
`|L| ≤ P`.

**The decomposition** (`sum_le_of_pieces`): taking off pieces until at most `θ` permutations are
left, the sum of `P` over a set `G` is at most `2ε'·|G| + θ`, when every list of at most `P` edges
bounds the event by `ε'`.

**With advice** (`prEvent_adviceRun_le_of`): the permutations with advice `a` form a set `G_a`;
with `θ = γ·N/2^S`, the sum over the `2^S` advices is at most `2ε'·N + γ·N`, so the event has
probability at most `2ε' + γ` when `β^n < 2^S/γ` only for `n ≤ P`. The threshold is absolute, not
relative to `|G_a|`, so no advice needs to be set aside for a large deficiency (their Claim 19).
For `q > 0`, `β = 2^(1/q)` gives the condition `P ≥ q(S + log₂ γ⁻¹)` (`prEvent_adviceRun_le`).
Coretti, Dodis and Guo's condition `P ≥ 6(S + 2 log₂ γ⁻¹)·q` and bound `2ε' + 2γ` follow
(`adviceTransfer`).
-/

namespace Recursion.Advice

open OracleComp OracleSpec
open scoped ENNReal

variable {St : Type} [Fintype St] [DecidableEq St]

/-! ## The pieces -/

/-- The number of permutations, as a real number. -/
noncomputable abbrev permCount (St : Type) [Fintype St] [DecidableEq St] : ℝ :=
  Fintype.card (Equiv.Perm St)

theorem permCount_pos : 0 < permCount St := by
  unfold permCount
  exact_mod_cast Fintype.card_pos

/-- **A heavy set of edges in `G`**: the permutations of `G` containing `L` are more than `β^|L|`
times their share among all permutations. -/
def Heavy (β : ℝ) (G : Finset (Equiv.Perm St)) (L : Finset (St × St)) : Prop :=
  β ^ L.card * (containing L).card * G.card < (G ∩ containing L).card * permCount St

theorem containing_empty : containing (∅ : Finset (St × St)) = Finset.univ := by
  ext π
  simp [mem_containing]

theorem containing_union (L τ : Finset (St × St)) :
    containing (L ∪ τ) = containing L ∩ containing τ := by
  ext π
  simp only [mem_containing, Finset.mem_inter, Finset.mem_union]
  constructor
  · exact fun h ↦ ⟨fun e he ↦ h e (Or.inl he), fun e he ↦ h e (Or.inr he)⟩
  · rintro ⟨h₁, h₂⟩ e (he | he)
    · exact h₁ e he
    · exact h₂ e he

/-- **A dense piece**: in a nonempty set `G`, a set `L` of edges, empty or heavy, such that the
permutations of `G` containing `L` are nonempty, and every set `τ` of edges is at most `β^|τ|`
times as heavy among them as among the permutations containing `L`. -/
theorem exists_piece {β : ℝ} (hβ : 1 ≤ β) {G : Finset (Equiv.Perm St)} (hG : G.Nonempty) :
    ∃ L : Finset (St × St), (G ∩ containing L).Nonempty ∧ (L = ∅ ∨ Heavy β G L) ∧
      ∀ τ : Finset (St × St),
        ((G ∩ containing (L ∪ τ)).card : ℝ) * (containing L).card ≤
          β ^ τ.card * (G ∩ containing L).card * (containing (L ∪ τ)).card := by
  classical
  set H := (Finset.univ : Finset (Finset (St × St))).filter fun L ↦ L = ∅ ∨ Heavy β G L
  have h0 : (∅ : Finset (St × St)) ∈ H := by simp [H]
  obtain ⟨L, hLH, hmax⟩ := H.exists_max_image Finset.card ⟨∅, h0⟩
  have hL : L = ∅ ∨ Heavy β G L := (Finset.mem_filter.mp hLH).2
  have hβ0 : 0 < β := lt_of_lt_of_le one_pos hβ
  have hN := permCount_pos (St := St)
  have hGpos : (0 : ℝ) < G.card := by exact_mod_cast hG.card_pos
  -- the lower bound of `L`: `β^|L| · |containing L| · |G| ≤ |G ∩ containing L| · N`
  have hlow : β ^ L.card * (containing L).card * G.card ≤
      (G ∩ containing L).card * permCount St := by
    rcases hL with rfl | hh
    · simp only [Finset.card_empty, pow_zero, one_mul, containing_empty, Finset.inter_univ,
        Finset.card_univ, permCount]
      exact le_of_eq (mul_comm _ _)
    · exact hh.le
  refine ⟨L, ?_, hL, fun τ ↦ ?_⟩
  · rcases hL with rfl | hh
    · rwa [containing_empty, Finset.inter_univ]
    · refine Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 ↦ ?_)
      unfold Heavy at hh
      rw [h0, Nat.cast_zero, zero_mul] at hh
      have : 0 ≤ β ^ L.card * (containing L).card * G.card := by positivity
      linarith
  by_cases hτ : τ ⊆ L
  · rw [Finset.union_eq_left.mpr hτ, mul_comm (β ^ τ.card), mul_assoc, mul_comm]
    have : (1 : ℝ) ≤ β ^ τ.card := one_le_pow₀ hβ
    have : (0 : ℝ) ≤ (G ∩ containing L).card * (containing L).card := by positivity
    nlinarith
  · have hlt : L.card < (L ∪ τ).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,
        fun h ↦ hτ (h ▸ Finset.subset_union_right)⟩)
    have hnot : ¬ Heavy β G (L ∪ τ) := fun hh ↦ by
      have := hmax (L ∪ τ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hh⟩)
      omega
    unfold Heavy at hnot
    push Not at hnot
    have hcard : (L ∪ τ).card ≤ L.card + τ.card := Finset.card_union_le L τ
    have hpow : β ^ (L ∪ τ).card ≤ β ^ L.card * β ^ τ.card := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hβ hcard
    set a : ℝ := ((G ∩ containing (L ∪ τ)).card : ℝ)
    set b : ℝ := ((G ∩ containing L).card : ℝ)
    set c : ℝ := ((containing L).card : ℝ)
    set d : ℝ := ((containing (L ∪ τ)).card : ℝ)
    set g : ℝ := (G.card : ℝ)
    set N := permCount St
    have ha : 0 ≤ a := by positivity
    have hd : 0 ≤ d := by positivity
    have hc : 0 ≤ c := by positivity
    have hpL : 0 < β ^ L.card := pow_pos hβ0 _
    have hpt : 0 ≤ β ^ τ.card := (pow_pos hβ0 _).le
    -- `a·N ≤ β^|L∪τ|·d·g` and `β^|L|·c·g ≤ b·N`
    have h1 : a * N * (β ^ L.card * c * g) ≤ β ^ (L ∪ τ).card * d * g * (b * N) := by
      calc a * N * (β ^ L.card * c * g) ≤ β ^ (L ∪ τ).card * d * g * (β ^ L.card * c * g) :=
            mul_le_mul_of_nonneg_right hnot (by positivity)
        _ ≤ β ^ (L ∪ τ).card * d * g * (b * N) :=
            mul_le_mul_of_nonneg_left hlow (by positivity)
    have h2 : a * c * β ^ L.card ≤ β ^ (L ∪ τ).card * d * b := by
      have : (a * c * β ^ L.card) * (N * g) ≤ (β ^ (L ∪ τ).card * d * b) * (N * g) := by
        nlinarith [h1]
      exact le_of_mul_le_mul_right this (by positivity)
    have h3 : a * c * β ^ L.card ≤ β ^ τ.card * b * d * β ^ L.card := by
      calc a * c * β ^ L.card ≤ β ^ (L ∪ τ).card * d * b := h2
        _ ≤ β ^ L.card * β ^ τ.card * d * b := by
            have : 0 ≤ d * b := by positivity
            nlinarith
        _ = β ^ τ.card * b * d * β ^ L.card := by ring
    exact le_of_mul_le_mul_right h3 hpL

/-- **A heavy set of edges is small**: `β^|L| · |G| < N`. -/
theorem pow_mul_card_lt_of_heavy {β : ℝ} (hβ : 1 ≤ β) {G : Finset (Equiv.Perm St)}
    {L : Finset (St × St)} (h : Heavy β G L) : β ^ L.card * G.card < permCount St := by
  unfold Heavy at h
  have hsub : ((G ∩ containing L).card : ℝ) ≤ (containing L).card := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  have hc : (0 : ℝ) < (containing L).card := by
    by_contra hc
    have hc0 : ((containing L).card : ℝ) = 0 := le_antisymm (not_lt.mp hc) (by positivity)
    have : ((G ∩ containing L).card : ℝ) = 0 := le_antisymm (hc0 ▸ hsub) (by positivity)
    rw [this, zero_mul] at h
    have : 0 ≤ β ^ L.card * (containing L).card * G.card := by
      have : (0 : ℝ) ≤ β := le_trans zero_le_one hβ
      positivity
    linarith
  have : β ^ L.card * G.card * (containing L).card < permCount St * (containing L).card := by
    have hN := permCount_pos (St := St)
    nlinarith
  exact lt_of_mul_lt_mul_right this hc.le


/-! ## A piece is bounded by its fixed edges -/

/-- A set of edges that a permutation contains is, as a list, a consistent list. -/
theorem isPartialPerm_toList {L : Finset (St × St)} (h : (containing L).Nonempty) :
    Common.IsPartialPerm L.toList := by
  obtain ⟨π, hπ⟩ := h
  have hπ' : ∀ e ∈ L.toList, π e.1 = e.2 := fun e he ↦
    mem_containing.mp hπ e (Finset.mem_toList.mp he)
  refine ⟨List.Nodup.map_on (fun e he e' he' h ↦ ?_) L.nodup_toList,
    List.Nodup.map_on (fun e he e' he' h ↦ ?_) L.nodup_toList⟩
  · have h2 : e.2 = e'.2 := by rw [← hπ' e he, ← hπ' e' he', h]
    exact Prod.ext h h2
  · have h1 : e.1 = e'.1 := π.injective (by rw [hπ' e he, hπ' e' he', h])
    exact Prod.ext h1 h

/-- **A piece is bounded by its fixed edges**: if every set `τ` of edges is at most `β^|τ|` times as
heavy among the permutations of `G` containing `L` as among all permutations containing `L`, the
sum of the probabilities over the piece is at most `β^q` times its size times the probability from
the preset edges `L`. -/
theorem sum_piece_le {α : Type} {β : ℝ} (hβ : 1 ≤ β) (q : ℕ)
    (D : OracleComp (PermutationOracles St) α)
    (hD : Common.QueryCostAtMost D (permutationCost St) q) (p : α → Prop)
    (G : Finset (Equiv.Perm St)) (L : Finset (St × St)) (hne : (G ∩ containing L).Nonempty)
    (hdense : ∀ τ : Finset (St × St),
      ((G ∩ containing (L ∪ τ)).card : ℝ) * (containing L).card ≤
        β ^ τ.card * (G ∩ containing L).card * (containing (L ∪ τ)).card) :
    ∑ π ∈ G ∩ containing L, Pr{let z ← simulateQ (permutationAnswers π) D}[p z] ≤
      ENNReal.ofReal (β ^ q) * (G ∩ containing L).card *
        Pr{let z ← presetRun L.toList D}[p z] := by
  classical
  set F := G ∩ containing L
  set C := containing L
  have hC : (C).Nonempty := hne.mono Finset.inter_subset_right
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  have hβ0 : (0 : ℝ) ≤ β := le_trans zero_le_one hβ
  set c : ℝ≥0∞ := ENNReal.ofReal (β ^ q) * F.card / C.card
  have hw : ∀ τ : Finset (St × St), τ.card ≤ q →
      ∑ π ∈ containing τ, (if π ∈ F then (1 : ℝ≥0∞) else 0) ≤
        c * ∑ π ∈ containing τ, (if π ∈ C then (1 : ℝ≥0∞) else 0) := by
    intro τ hτ
    rw [Finset.sum_boole, Finset.sum_boole]
    have e1 : (containing τ).filter (· ∈ F) = G ∩ containing (L ∪ τ) := by
      ext π
      simp only [F, Finset.mem_filter, Finset.mem_inter, containing_union]
      tauto
    have e2 : (containing τ).filter (· ∈ C) = containing (L ∪ τ) := by
      ext π
      simp only [C, Finset.mem_filter, containing_union, Finset.mem_inter]
      tauto
    rw [e1, e2]
    have hreal : ((G ∩ containing (L ∪ τ)).card : ℝ) ≤
        β ^ q * F.card / C.card * (containing (L ∪ τ)).card := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hCpos]
      calc ((G ∩ containing (L ∪ τ)).card : ℝ) * C.card
          ≤ β ^ τ.card * F.card * (containing (L ∪ τ)).card := hdense τ
        _ ≤ β ^ q * F.card * (containing (L ∪ τ)).card := by
            have : β ^ τ.card ≤ β ^ q := pow_le_pow_right₀ hβ hτ
            have : (0 : ℝ) ≤ F.card * (containing (L ∪ τ)).card := by positivity
            nlinarith
    have := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_div_of_pos hCpos, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast] at this
    simpa only [Nat.cast_sum, c] using this
  have h := sum_mul_prEvent_le_of_dense (fun π ↦ if π ∈ F then 1 else 0)
    (fun π ↦ if π ∈ C then 1 else 0) c q hw D hD p
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter] at h
  have hpre := card_mul_prEvent_presetRun (isPartialPerm_toList hC) D p
  rw [Finset.toList_toFinset] at hpre
  rw [← hpre] at h
  refine h.trans (le_of_eq ?_)
  simp only [c]
  rw [div_eq_mul_inv, mul_assoc (ENNReal.ofReal (β ^ q) * F.card), ← mul_assoc _ (C.card : ℝ≥0∞),
    ENNReal.inv_mul_cancel (by exact_mod_cast hC.card_pos.ne') (ENNReal.natCast_ne_top _),
    one_mul]

/-! ## The decomposition -/

/-- **The decomposition**: for `β ≥ 1` with `β^q ≤ 2`, a threshold `θ ≥ 0` with `β^n · θ < N` only
for `n ≤ P`, and a computation of at most `q` calls whose event every consistent list of at most
`P` edges bounds by `ε'`, the sum of the event's probabilities over a set `G` of permutations is at
most `2ε'·|G| + θ`. -/
theorem sum_le_of_pieces {α : Type} {β : ℝ} (hβ : 1 ≤ β) {q P : ℕ} (hβq : β ^ q ≤ 2) {θ : ℝ}
    (hθ : 0 ≤ θ) (hP : ∀ n : ℕ, β ^ n * θ < permCount St → n ≤ P)
    (D : OracleComp (PermutationOracles St) α)
    (hD : Common.QueryCostAtMost D (permutationCost St) q) (p : α → Prop) (ε' : ℝ≥0∞)
    (hBF : ∀ L : Common.PermutationEdges St, Common.IsPartialPerm L → L.length ≤ P →
      Pr{let z ← presetRun L D}[p z] ≤ ε') :
    ∀ G : Finset (Equiv.Perm St),
      ∑ π ∈ G, Pr{let z ← simulateQ (permutationAnswers π) D}[p z] ≤
        2 * ε' * G.card + ENNReal.ofReal θ := by
  classical
  intro G
  induction G using Finset.strongInduction with
  | H G ih =>
    by_cases hsmall : (G.card : ℝ) ≤ θ
    · calc ∑ π ∈ G, Pr{let z ← simulateQ (permutationAnswers π) D}[p z]
          ≤ ∑ π ∈ G, (1 : ℝ≥0∞) := Finset.sum_le_sum fun π _ ↦ prEvent_le_one _
        _ = ENNReal.ofReal G.card := by simp
        _ ≤ ENNReal.ofReal θ := ENNReal.ofReal_le_ofReal hsmall
        _ ≤ _ := le_add_self
    · push Not at hsmall
      have hG : G.Nonempty := Finset.card_pos.mp (by exact_mod_cast hθ.trans_lt hsmall)
      obtain ⟨L, hne, hL, hdense⟩ := exists_piece hβ hG
      have hLP : L.card ≤ P := by
        rcases hL with rfl | hh
        · simp
        · refine hP _ (lt_of_le_of_lt ?_ (pow_mul_card_lt_of_heavy hβ hh))
          exact mul_le_mul_of_nonneg_left hsmall.le (pow_nonneg (le_trans zero_le_one hβ) _)
      have hpiece := sum_piece_le hβ q D hD p G L hne hdense
      have hpre := hBF L.toList (isPartialPerm_toList (hne.mono Finset.inter_subset_right))
        (by rw [Finset.length_toList]; exact hLP)
      have hsub : G \ containing L ⊂ G := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun h ↦ ?_⟩
        obtain ⟨π, hπ⟩ := hne
        have hπG := (Finset.mem_inter.mp hπ).1
        rw [← h] at hπG
        exact (Finset.mem_sdiff.mp hπG).2 (Finset.mem_inter.mp hπ).2
      have hrest := ih _ hsub
      have h2 : ENNReal.ofReal (β ^ q) ≤ 2 := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
        exact ENNReal.ofReal_le_ofReal hβq
      rw [← Finset.sum_inter_add_sum_sdiff G (containing L)]
      calc _ ≤ ENNReal.ofReal (β ^ q) * (G ∩ containing L).card *
              Pr{let z ← presetRun L.toList D}[p z] +
            (2 * ε' * (G \ containing L).card + ENNReal.ofReal θ) := add_le_add hpiece hrest
        _ ≤ 2 * (G ∩ containing L).card * ε' +
            (2 * ε' * (G \ containing L).card + ENNReal.ofReal θ) := by
            gcongr
        _ = 2 * ε' * G.card + ENNReal.ofReal θ := by
            rw [← Finset.card_inter_add_card_sdiff G (containing L), Nat.cast_add]
            ring

/-! ## With advice -/

/-- **The bound against advice**, for `β ≥ 1` with `β^q ≤ 2` and `β^n < 2^S/γ` only for `n ≤ P`:
for every first stage `f` into `S` bits and computation `D a` on the advice `a`, of at most `q`
calls, whose event every consistent list of at most `P` edges bounds by `ε'`, the event has
probability at most `2ε' + γ` against a uniform permutation with its advice. -/
theorem prEvent_adviceRun_le_of {α : Type} {S : ℕ} (f : Equiv.Perm St → BitVec S)
    (D : BitVec S → OracleComp (PermutationOracles St) α) {q P : ℕ}
    (hD : ∀ a, Common.QueryCostAtMost (D a) (permutationCost St) q) (p : α → Prop) (ε' : ℝ≥0∞)
    (hBF : ∀ a, ∀ L : Common.PermutationEdges St, Common.IsPartialPerm L → L.length ≤ P →
      Pr{let z ← presetRun L (D a)}[p z] ≤ ε')
    {γ : ℝ} (hγ : 0 < γ) {β : ℝ} (hβ : 1 ≤ β) (hβq : β ^ q ≤ 2)
    (hP : ∀ n : ℕ, β ^ n * γ < 2 ^ S → n ≤ P) :
    Pr{let z ← adviceRun f D}[p z] ≤ 2 * ε' + ENNReal.ofReal γ := by
  classical
  set N := permCount St
  have hN : 0 < N := permCount_pos
  set θ : ℝ := γ * N / 2 ^ S
  have hθ : 0 ≤ θ := by positivity
  have hP' : ∀ n : ℕ, β ^ n * θ < N → n ≤ P := fun n hn ↦ hP n (by
    have h2 : (0 : ℝ) < 2 ^ S := by positivity
    rw [show β ^ n * θ = β ^ n * γ * N / 2 ^ S by simp only [θ]; ring, div_lt_iff₀ h2] at hn
    have : β ^ n * γ * N < 2 ^ S * N := by linarith
    exact lt_of_mul_lt_mul_right this hN.le)
  have hsum := fun a ↦ sum_le_of_pieces hβ hβq hθ hP' (D a) (hD a) p ε' (hBF a)
  unfold adviceRun
  rw [prEvent_uniformPermutation_bind, ← Finset.mul_sum,
    ← Finset.sum_fiberwise Finset.univ f]
  have hfib : ∀ a, ∑ π ∈ Finset.univ.filter (fun π ↦ f π = a),
      Pr{let z ← simulateQ (permutationAnswers π) (D (f π))}[p z] =
      ∑ π ∈ Finset.univ.filter (fun π ↦ f π = a),
        Pr{let z ← simulateQ (permutationAnswers π) (D a)}[p z] := fun a ↦
    Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]
  simp_rw [hfib]
  have hNe : (Fintype.card (Equiv.Perm St) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  calc (Fintype.card (Equiv.Perm St) : ℝ≥0∞)⁻¹ * ∑ a, ∑ π ∈ Finset.univ.filter (fun π ↦ f π = a),
        Pr{let z ← simulateQ (permutationAnswers π) (D a)}[p z]
      ≤ (Fintype.card (Equiv.Perm St) : ℝ≥0∞)⁻¹ *
          ∑ a : BitVec S, (2 * ε' * (Finset.univ.filter (fun π ↦ f π = a)).card +
            ENNReal.ofReal θ) := by
        gcongr with a
        exact hsum a _
    _ = (Fintype.card (Equiv.Perm St) : ℝ≥0∞)⁻¹ * (Fintype.card (Equiv.Perm St)) *
          (2 * ε' + ENNReal.ofReal γ) := by
        have hcard : ∑ a : BitVec S, ((Finset.univ.filter (fun π ↦ f π = a)).card : ℝ≥0∞) =
            Fintype.card (Equiv.Perm St) := by
          rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise (fun π _ ↦ Finset.mem_univ _),
            Finset.card_univ]
        have hθ' : ((2 ^ S : ℕ) : ℝ≥0∞) * ENNReal.ofReal θ =
            ENNReal.ofReal γ * Fintype.card (Equiv.Perm St) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hγ.le]
          congr 1
          simp only [θ, N, permCount]
          push_cast
          field_simp
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcard, Finset.sum_const, Finset.card_univ,
          Fintype.card_bitVec, nsmul_eq_mul, hθ']
        ring
    _ = 2 * ε' + ENNReal.ofReal γ := by
        rw [ENNReal.inv_mul_cancel hNe (ENNReal.natCast_ne_top _), one_mul]

/-- **The transfer from preset edges to advice, with the constants of this proof**: for `γ > 0`
and `P ≥ q(S + log₂ γ⁻¹)`, a computation of at most `q` calls on `S` bits of advice whose event
every consistent list of at most `P` edges bounds by `ε'` has the event with probability at most
`2ε' + γ` against a uniform permutation with its advice. -/
theorem prEvent_adviceRun_le {α : Type} {S : ℕ} (f : Equiv.Perm St → BitVec S)
    (D : BitVec S → OracleComp (PermutationOracles St) α) {q P : ℕ}
    (hD : ∀ a, Common.QueryCostAtMost (D a) (permutationCost St) q) (p : α → Prop) (ε' : ℝ≥0∞)
    (hBF : ∀ a, ∀ L : Common.PermutationEdges St, Common.IsPartialPerm L → L.length ≤ P →
      Pr{let z ← presetRun L (D a)}[p z] ≤ ε')
    {γ : ℝ} (hγ : 0 < γ) (hPq : q * (S + Real.logb 2 γ⁻¹) ≤ P) :
    Pr{let z ← adviceRun f D}[p z] ≤ 2 * ε' + ENNReal.ofReal γ := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · refine prEvent_adviceRun_le_of f D hD p ε' hBF hγ (β := max 1 (2 ^ S / γ)) (le_max_left _ _)
      (by simp) fun n hn ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · exact Nat.zero_le _
    · exfalso
      have h1 : 2 ^ S / γ ≤ max 1 (2 ^ S / γ) ^ n :=
        (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) hn0.ne')
      rw [div_le_iff₀ hγ] at h1
      linarith
  · have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    set β : ℝ := (2 : ℝ) ^ ((1 : ℝ) / q)
    have hpow : ∀ n : ℕ, β ^ n = (2 : ℝ) ^ ((n : ℝ) / q) := fun n ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    refine prEvent_adviceRun_le_of f D hD p ε' hBF hγ (β := β)
      (Real.one_le_rpow (by norm_num) (by positivity)) ?_ fun n hn ↦ ?_
    · rw [hpow, div_self hq'.ne', Real.rpow_one]
    · by_contra hnP
      push Not at hnP
      have hlt : (S : ℝ) + Real.logb 2 γ⁻¹ < (n : ℝ) / q := by
        rw [lt_div_iff₀ hq']
        have : (P : ℝ) < n := by exact_mod_cast hnP
        linarith
      have h2 : (2 : ℝ) ^ ((S : ℝ) + Real.logb 2 γ⁻¹) < (2 : ℝ) ^ ((n : ℝ) / q) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
      rw [Real.rpow_add (by norm_num), Real.rpow_natCast,
        Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr hγ), ← hpow] at h2
      have : 2 ^ S < β ^ n * γ := by
        rw [← div_lt_iff₀ hγ, ← mul_one (2 ^ S : ℝ), mul_div_assoc, one_div]
        exact h2
      linarith

/-- **The transfer from preset edges to advice** (Coretti, Dodis and Guo, CRYPTO 2018, Theorem 1,
part 2, for a random permutation). -/
theorem adviceTransfer : AdviceTransfer := by
  intro St _ _ Adv β game win q P S ε' γ hcost hBF hγ hP f A
  by_cases hγ1 : 1 ≤ γ
  · calc Pr{let z ← adviceRun f fun a ↦ game (A a)}[win z] ≤ 1 := prEvent_le_one _
      _ ≤ 2 * ENNReal.ofReal γ := by
          rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by
            simp, ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ _ := le_add_self
  · push Not at hγ1
    have hlog : 0 < Real.logb 2 γ⁻¹ :=
      Real.logb_pos (by norm_num) ((one_lt_inv₀ hγ).mpr hγ1)
    have hPq : (q : ℝ) * (S + Real.logb 2 γ⁻¹) ≤ P := by
      have hS : (0 : ℝ) ≤ S := Nat.cast_nonneg _
      have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg _
      nlinarith
    refine (prEvent_adviceRun_le f (fun a ↦ game (A a)) (fun a ↦ hcost (A a)) win ε'
      (fun a L hL hLP ↦ hBF L hL hLP (A a)) hγ hPq).trans ?_
    gcongr
    exact le_mul_of_one_le_left (zero_le) (by norm_num)

end Recursion.Advice
