/-
  Recursion.Advice.Transfer

  The transfer from preset edges to advice: the decomposition of a set of objects into pieces
  dense outside a few fixed edges, and the bound against advice.
-/

import Recursion.Advice.Eager

/-!
# From preset edges to advice

The argument is for any finite type `Ω` of objects that answer queries, with edges that hold of
them (`Recursion/Advice/Dense.lean`); a permutation and a pair of permutations are such objects.
Fix a computation `D` of at most `q` queries, an event `p`, and `β ≥ 1` with `β^q ≤ 2`. Write `N`
for the number of objects and `P(ω)` for the probability of `p` when `D` runs against `ω`.

**The pieces** (`exists_piece`). In a nonempty set `G` of objects, call a set `L` of edges
*heavy* when the objects of `G` containing `L` are more than `β^|L|` times their share among all
objects: `|G ∩ containing L| · N > β^|L| · |containing L| · |G|`. Take `L` of largest size among
the empty set and the heavy sets. Then every set `τ` of edges is at most `β^|τ|` times as heavy in
`G ∩ containing L` as among all objects containing `L`, because `L ∪ τ` is not heavy when it is
larger than `L`. This is the decomposition of Coretti, Dodis and Guo (Lemma 13 with Claims 14 and
15). A uniform distribution on a set has min-entropy the logarithm of its size, so their sources
are sets here and their deficiencies ratios of sizes. Their density condition, a min-entropy of at
least `(1 - δ)` times the logarithm of a falling power of `N - |L|`, becomes a probability of at
most `β^|τ|` times the share of `τ` among the objects containing `L`, so that no comparison of a
falling power with a power of `N` is needed (their `log(N/e)`, and the condition `N ≥ 16`).

**A piece is bounded by its fixed edges** (`sum_piece_le`): with `sum_mul_prEvent_le_of_dense`
(their Claim 18, second part), the sum of `P` over the piece `G ∩ containing L` is at most
`β^q ≤ 2` times its size times the average of `P` over the objects containing `L`.

**The size of the fixed edges.** A heavy `L` has `β^|L| · |G| < N` (`pow_mul_card_lt_of_heavy`).
As long as `|G|` exceeds a threshold `θ`, `β^|L| · θ < N`, which the parameters turn into
`|L| ≤ P`.

**The decomposition** (`sum_le_of_pieces`): taking off pieces until at most `θ` objects are left,
the sum of `P` over a set `G` is at most `2ε'·|G| + θ`, when over the objects containing every set
of at most `P` edges the event's average is at most `ε'`.

**With advice** (`average_advice_le_of`): the objects with advice `a` form a set `G_a`; with
`θ = γ·N/2^S`, the sum over the `2^S` advices is at most `2ε'·N + γ·N`, so the event has
probability at most `2ε' + γ` when `β^n < 2^S/γ` only for `n ≤ P`. The threshold is absolute, not
relative to `|G_a|`, so no advice needs to be set aside for a large deficiency (their Claim 19).
For `q > 0`, `β = 2^(1/q)` gives the condition `P ≥ q(S + log₂ γ⁻¹)` (`average_advice_le`).
Coretti, Dodis and Guo's condition `P ≥ 6(S + 2 log₂ γ⁻¹)·q` and bound `2ε' + 2γ` follow for a
permutation (`adviceTransfer`).
-/

namespace Recursion.Advice

open OracleComp OracleSpec
open scoped ENNReal

section Model

variable {Ω E : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [Fintype E] [DecidableEq E]
  {holds : Ω → E → Prop} [∀ ω e, Decidable (holds ω e)]

/-! ## The pieces -/

/-- The number of objects, as a real number. -/
noncomputable abbrev objCount (Ω : Type) [Fintype Ω] : ℝ := Fintype.card Ω

omit [DecidableEq Ω] in
theorem objCount_pos : 0 < objCount Ω := by
  unfold objCount
  exact_mod_cast Fintype.card_pos

variable (holds) in
/-- **A heavy set of edges in `G`**: the objects of `G` containing `L` are more than `β^|L|`
times their share among all objects. -/
def Heavy (β : ℝ) (G : Finset Ω) (L : Finset E) : Prop :=
  β ^ L.card * (containingIn holds L).card * G.card <
    (G ∩ containingIn holds L).card * objCount Ω

/-- **A dense piece**: in a nonempty set `G`, a set `L` of edges, empty or heavy, such that the
objects of `G` containing `L` are nonempty, and every set `τ` of edges is at most `β^|τ|` times as
heavy among them as among the objects containing `L`. -/
theorem exists_piece {β : ℝ} (hβ : 1 ≤ β) {G : Finset Ω} (hG : G.Nonempty) :
    ∃ L : Finset E, (G ∩ containingIn holds L).Nonempty ∧ (L = ∅ ∨ Heavy holds β G L) ∧
      ∀ τ : Finset E,
        ((G ∩ containingIn holds (L ∪ τ)).card : ℝ) * (containingIn holds L).card ≤
          β ^ τ.card * (G ∩ containingIn holds L).card * (containingIn holds (L ∪ τ)).card := by
  classical
  set H := (Finset.univ : Finset (Finset E)).filter fun L ↦ L = ∅ ∨ Heavy holds β G L
  have h0 : (∅ : Finset E) ∈ H := by simp [H]
  obtain ⟨L, hLH, hmax⟩ := H.exists_max_image Finset.card ⟨∅, h0⟩
  have hL : L = ∅ ∨ Heavy holds β G L := (Finset.mem_filter.mp hLH).2
  have hβ0 : 0 < β := lt_of_lt_of_le one_pos hβ
  have hN := objCount_pos (Ω := Ω)
  have hGpos : (0 : ℝ) < G.card := by exact_mod_cast hG.card_pos
  -- the lower bound of `L`: `β^|L| · |containing L| · |G| ≤ |G ∩ containing L| · N`
  have hlow : β ^ L.card * (containingIn holds L).card * G.card ≤
      (G ∩ containingIn holds L).card * objCount Ω := by
    rcases hL with rfl | hh
    · simp only [Finset.card_empty, pow_zero, one_mul, containingIn_empty, Finset.inter_univ,
        Finset.card_univ, objCount]
      exact le_of_eq (mul_comm _ _)
    · exact hh.le
  refine ⟨L, ?_, hL, fun τ ↦ ?_⟩
  · rcases hL with rfl | hh
    · rwa [containingIn_empty, Finset.inter_univ]
    · refine Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 ↦ ?_)
      unfold Heavy at hh
      rw [h0, Nat.cast_zero, zero_mul] at hh
      have : 0 ≤ β ^ L.card * (containingIn holds L).card * G.card := by positivity
      linarith
  by_cases hτ : τ ⊆ L
  · rw [Finset.union_eq_left.mpr hτ, mul_comm (β ^ τ.card), mul_assoc, mul_comm]
    have : (1 : ℝ) ≤ β ^ τ.card := one_le_pow₀ hβ
    have : (0 : ℝ) ≤ (G ∩ containingIn holds L).card * (containingIn holds L).card := by positivity
    nlinarith
  · have hlt : L.card < (L ∪ τ).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,
        fun h ↦ hτ (h ▸ Finset.subset_union_right)⟩)
    have hnot : ¬ Heavy holds β G (L ∪ τ) := fun hh ↦ by
      have := hmax (L ∪ τ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hh⟩)
      omega
    unfold Heavy at hnot
    push Not at hnot
    have hcard : (L ∪ τ).card ≤ L.card + τ.card := Finset.card_union_le L τ
    have hpow : β ^ (L ∪ τ).card ≤ β ^ L.card * β ^ τ.card := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hβ hcard
    set a : ℝ := ((G ∩ containingIn holds (L ∪ τ)).card : ℝ)
    set b : ℝ := ((G ∩ containingIn holds L).card : ℝ)
    set c : ℝ := ((containingIn holds L).card : ℝ)
    set d : ℝ := ((containingIn holds (L ∪ τ)).card : ℝ)
    set g : ℝ := (G.card : ℝ)
    set N := objCount Ω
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

omit [Fintype E] [DecidableEq E] in
/-- **A heavy set of edges is small**: `β^|L| · |G| < N`. -/
theorem pow_mul_card_lt_of_heavy {β : ℝ} (hβ : 1 ≤ β) {G : Finset Ω}
    {L : Finset E} (h : Heavy holds β G L) : β ^ L.card * G.card < objCount Ω := by
  unfold Heavy at h
  have hsub : ((G ∩ containingIn holds L).card : ℝ) ≤ (containingIn holds L).card := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  have hc : (0 : ℝ) < (containingIn holds L).card := by
    by_contra hc
    have hc0 : ((containingIn holds L).card : ℝ) = 0 := le_antisymm (not_lt.mp hc) (by positivity)
    have : ((G ∩ containingIn holds L).card : ℝ) = 0 := le_antisymm (hc0 ▸ hsub) (by positivity)
    rw [this, zero_mul] at h
    have : 0 ≤ β ^ L.card * (containingIn holds L).card * G.card := by
      have : (0 : ℝ) ≤ β := le_trans zero_le_one hβ
      positivity
    linarith
  have : β ^ L.card * G.card * (containingIn holds L).card <
      objCount Ω * (containingIn holds L).card := by
    have hN := objCount_pos (Ω := Ω)
    nlinarith
  exact lt_of_mul_lt_mul_right this hc.le


/-! ## A piece is bounded by its fixed edges -/

variable {ι : Type} {spec : OracleSpec ι} [∀ t, Fintype (spec t)] {ans : Ω → (t : ι) → spec t}
  {edge : (t : ι) → spec t → E}

omit [Nonempty Ω] [Fintype E] in
/-- **A piece is bounded by its fixed edges**: if every set `τ` of edges is at most `β^|τ|` times as
heavy among the objects of `G` containing `L` as among all objects containing `L`, the sum of the
probabilities over the piece is at most `β^q` times its size times the average over the objects
containing `L`. -/
theorem sum_piece_le (hans : ∀ ω t a, holds ω (edge t a) ↔ ans ω t = a) {α : Type} {β : ℝ}
    (hβ : 1 ≤ β) (q : ℕ) (D : OracleComp (unifSpec + spec) α)
    (hD : Common.QueryCostAtMost D (modelCost (spec := spec)) q) (p : α → Prop)
    (G : Finset Ω) (L : Finset E) (hne : (G ∩ containingIn holds L).Nonempty)
    (hdense : ∀ τ : Finset E,
      ((G ∩ containingIn holds (L ∪ τ)).card : ℝ) * (containingIn holds L).card ≤
        β ^ τ.card * (G ∩ containingIn holds L).card * (containingIn holds (L ∪ τ)).card) :
    ∑ ω ∈ G ∩ containingIn holds L, Pr{let z ← simulateQ (modelAnswers ans ω) D}[p z] ≤
      ENNReal.ofReal (β ^ q) * (G ∩ containingIn holds L).card / (containingIn holds L).card *
        ∑ ω ∈ containingIn holds L, Pr{let z ← simulateQ (modelAnswers ans ω) D}[p z] := by
  classical
  set F := G ∩ containingIn holds L
  set C := containingIn holds L
  have hC : (C).Nonempty := hne.mono Finset.inter_subset_right
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  have hβ0 : (0 : ℝ) ≤ β := le_trans zero_le_one hβ
  set c : ℝ≥0∞ := ENNReal.ofReal (β ^ q) * F.card / C.card
  have hw : ∀ τ : Finset E, τ.card ≤ q →
      ∑ ω ∈ containingIn holds τ, (if ω ∈ F then (1 : ℝ≥0∞) else 0) ≤
        c * ∑ ω ∈ containingIn holds τ, (if ω ∈ C then (1 : ℝ≥0∞) else 0) := by
    intro τ hτ
    rw [Finset.sum_boole, Finset.sum_boole]
    have e1 : (containingIn holds τ).filter (· ∈ F) = G ∩ containingIn holds (L ∪ τ) := by
      ext ω
      simp only [F, Finset.mem_filter, Finset.mem_inter, containingIn_union]
      tauto
    have e2 : (containingIn holds τ).filter (· ∈ C) = containingIn holds (L ∪ τ) := by
      ext ω
      simp only [C, Finset.mem_filter, containingIn_union, Finset.mem_inter]
      tauto
    rw [e1, e2]
    have hreal : ((G ∩ containingIn holds (L ∪ τ)).card : ℝ) ≤
        β ^ q * F.card / C.card * (containingIn holds (L ∪ τ)).card := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hCpos]
      calc ((G ∩ containingIn holds (L ∪ τ)).card : ℝ) * C.card
          ≤ β ^ τ.card * F.card * (containingIn holds (L ∪ τ)).card := hdense τ
        _ ≤ β ^ q * F.card * (containingIn holds (L ∪ τ)).card := by
            have : β ^ τ.card ≤ β ^ q := pow_le_pow_right₀ hβ hτ
            have : (0 : ℝ) ≤ F.card * (containingIn holds (L ∪ τ)).card := by positivity
            nlinarith
    have := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_div_of_pos hCpos, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast] at this
    simpa only [Nat.cast_sum, c] using this
  have h := sum_mul_prEvent_le_of_dense hans (fun ω ↦ if ω ∈ F then 1 else 0)
    (fun ω ↦ if ω ∈ C then 1 else 0) c q hw D hD p
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter] at h
  exact h

/-! ## The decomposition -/

/-- **The decomposition**: for `β ≥ 1` with `β^q ≤ 2`, a threshold `θ ≥ 0` with `β^n · θ < N` only
for `n ≤ P`, and a computation of at most `q` queries whose event has average at most `ε'` over
the objects containing any set of at most `P` edges, the sum of the event's probabilities over a
set `G` of objects is at most `2ε'·|G| + θ`. -/
theorem sum_le_of_pieces (hans : ∀ ω t a, holds ω (edge t a) ↔ ans ω t = a) {α : Type} {β : ℝ}
    (hβ : 1 ≤ β) {q P : ℕ} (hβq : β ^ q ≤ 2) {θ : ℝ} (hθ : 0 ≤ θ)
    (hP : ∀ n : ℕ, β ^ n * θ < objCount Ω → n ≤ P)
    (D : OracleComp (unifSpec + spec) α) (hD : Common.QueryCostAtMost D (modelCost (spec := spec)) q)
    (p : α → Prop) (ε' : ℝ≥0∞)
    (hBF : ∀ L : Finset E, (containingIn holds L).Nonempty → L.card ≤ P →
      ∑ ω ∈ containingIn holds L, Pr{let z ← simulateQ (modelAnswers ans ω) D}[p z] ≤
        ε' * (containingIn holds L).card) :
    ∀ G : Finset Ω,
      ∑ ω ∈ G, Pr{let z ← simulateQ (modelAnswers ans ω) D}[p z] ≤
        2 * ε' * G.card + ENNReal.ofReal θ := by
  classical
  intro G
  induction G using Finset.strongInduction with
  | H G ih =>
    by_cases hsmall : (G.card : ℝ) ≤ θ
    · calc ∑ ω ∈ G, Pr{let z ← simulateQ (modelAnswers ans ω) D}[p z]
          ≤ ∑ ω ∈ G, (1 : ℝ≥0∞) := Finset.sum_le_sum fun ω _ ↦ prEvent_le_one _
        _ = ENNReal.ofReal G.card := by simp
        _ ≤ ENNReal.ofReal θ := ENNReal.ofReal_le_ofReal hsmall
        _ ≤ _ := le_add_self
    · push Not at hsmall
      have hG : G.Nonempty := Finset.card_pos.mp (by exact_mod_cast hθ.trans_lt hsmall)
      obtain ⟨L, hne, hL, hdense⟩ := exists_piece (holds := holds) hβ hG
      have hLP : L.card ≤ P := by
        rcases hL with rfl | hh
        · simp
        · refine hP _ (lt_of_le_of_lt ?_ (pow_mul_card_lt_of_heavy hβ hh))
          exact mul_le_mul_of_nonneg_left hsmall.le (pow_nonneg (le_trans zero_le_one hβ) _)
      have hpiece := sum_piece_le hans hβ q D hD p G L hne hdense
      have hC : (containingIn holds L).Nonempty := hne.mono Finset.inter_subset_right
      have hpre := hBF L hC hLP
      have hCne : ((containingIn holds L).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
      have hsub : G \ containingIn holds L ⊂ G := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun h ↦ ?_⟩
        obtain ⟨ω, hω⟩ := hne
        have hωG := (Finset.mem_inter.mp hω).1
        rw [← h] at hωG
        exact (Finset.mem_sdiff.mp hωG).2 (Finset.mem_inter.mp hω).2
      have hrest := ih _ hsub
      have h2 : ENNReal.ofReal (β ^ q) ≤ 2 := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
        exact ENNReal.ofReal_le_ofReal hβq
      rw [← Finset.sum_inter_add_sum_sdiff G (containingIn holds L)]
      calc _ ≤ ENNReal.ofReal (β ^ q) * (G ∩ containingIn holds L).card /
              (containingIn holds L).card * (ε' * (containingIn holds L).card) +
            (2 * ε' * (G \ containingIn holds L).card + ENNReal.ofReal θ) :=
            add_le_add (hpiece.trans (by gcongr)) hrest
        _ = ENNReal.ofReal (β ^ q) * (G ∩ containingIn holds L).card * ε' +
            (2 * ε' * (G \ containingIn holds L).card + ENNReal.ofReal θ) := by
            rw [div_eq_mul_inv, mul_comm ε', ← mul_assoc,
              mul_assoc _ _ ((containingIn holds L).card : ℝ≥0∞),
              ENNReal.inv_mul_cancel hCne (ENNReal.natCast_ne_top _), mul_one]
        _ ≤ 2 * (G ∩ containingIn holds L).card * ε' +
            (2 * ε' * (G \ containingIn holds L).card + ENNReal.ofReal θ) := by
            gcongr
        _ = 2 * ε' * G.card + ENNReal.ofReal θ := by
            rw [← Finset.card_inter_add_card_sdiff G (containingIn holds L), Nat.cast_add]
            ring

/-! ## With advice -/

/-- **The bound against advice**, for `β ≥ 1` with `β^q ≤ 2` and `β^n < 2^S/γ` only for `n ≤ P`:
for every first stage `f` into `S` bits and computation `D a` on the advice `a`, of at most `q`
queries, whose event has average at most `ε'` over the objects containing any set of at most `P`
edges, the event's average over the objects with their advice is at most `2ε' + γ`. -/
theorem average_advice_le_of (hans : ∀ ω t a, holds ω (edge t a) ↔ ans ω t = a) {α : Type}
    {S : ℕ} (f : Ω → BitVec S) (D : BitVec S → OracleComp (unifSpec + spec) α) {q P : ℕ}
    (hD : ∀ a, Common.QueryCostAtMost (D a) (modelCost (spec := spec)) q) (p : α → Prop) (ε' : ℝ≥0∞)
    (hBF : ∀ a, ∀ L : Finset E, (containingIn holds L).Nonempty → L.card ≤ P →
      ∑ ω ∈ containingIn holds L, Pr{let z ← simulateQ (modelAnswers ans ω) (D a)}[p z] ≤
        ε' * (containingIn holds L).card)
    {γ : ℝ} (hγ : 0 < γ) {β : ℝ} (hβ : 1 ≤ β) (hβq : β ^ q ≤ 2)
    (hP : ∀ n : ℕ, β ^ n * γ < 2 ^ S → n ≤ P) :
    (Fintype.card Ω : ℝ≥0∞)⁻¹ *
        ∑ ω, Pr{let z ← simulateQ (modelAnswers ans ω) (D (f ω))}[p z] ≤
      2 * ε' + ENNReal.ofReal γ := by
  classical
  set N := objCount Ω
  have hN : 0 < N := objCount_pos
  set θ : ℝ := γ * N / 2 ^ S
  have hθ : 0 ≤ θ := by positivity
  have hP' : ∀ n : ℕ, β ^ n * θ < N → n ≤ P := fun n hn ↦ hP n (by
    have h2 : (0 : ℝ) < 2 ^ S := by positivity
    rw [show β ^ n * θ = β ^ n * γ * N / 2 ^ S by simp only [θ]; ring, div_lt_iff₀ h2] at hn
    have : β ^ n * γ * N < 2 ^ S * N := by linarith
    exact lt_of_mul_lt_mul_right this hN.le)
  have hsum := fun a ↦ sum_le_of_pieces hans hβ hβq hθ hP' (D a) (hD a) p ε' (hBF a)
  rw [← Finset.sum_fiberwise Finset.univ f]
  have hfib : ∀ a, ∑ ω ∈ Finset.univ.filter (fun ω ↦ f ω = a),
      Pr{let z ← simulateQ (modelAnswers ans ω) (D (f ω))}[p z] =
      ∑ ω ∈ Finset.univ.filter (fun ω ↦ f ω = a),
        Pr{let z ← simulateQ (modelAnswers ans ω) (D a)}[p z] := fun a ↦
    Finset.sum_congr rfl fun ω hω ↦ by rw [(Finset.mem_filter.mp hω).2]
  simp_rw [hfib]
  have hNe : (Fintype.card Ω : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  calc (Fintype.card Ω : ℝ≥0∞)⁻¹ * ∑ a, ∑ ω ∈ Finset.univ.filter (fun ω ↦ f ω = a),
        Pr{let z ← simulateQ (modelAnswers ans ω) (D a)}[p z]
      ≤ (Fintype.card Ω : ℝ≥0∞)⁻¹ *
          ∑ a : BitVec S, (2 * ε' * (Finset.univ.filter (fun ω ↦ f ω = a)).card +
            ENNReal.ofReal θ) := by
        gcongr with a
        exact hsum a _
    _ = (Fintype.card Ω : ℝ≥0∞)⁻¹ * (Fintype.card Ω) * (2 * ε' + ENNReal.ofReal γ) := by
        have hcard : ∑ a : BitVec S, ((Finset.univ.filter (fun ω ↦ f ω = a)).card : ℝ≥0∞) =
            Fintype.card Ω := by
          rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise (fun ω _ ↦ Finset.mem_univ _),
            Finset.card_univ]
        have hθ' : ((2 ^ S : ℕ) : ℝ≥0∞) * ENNReal.ofReal θ =
            ENNReal.ofReal γ * Fintype.card Ω := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hγ.le]
          congr 1
          simp only [θ, N, objCount]
          push_cast
          field_simp
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcard, Finset.sum_const, Finset.card_univ,
          Fintype.card_bitVec, nsmul_eq_mul, hθ']
        ring
    _ = 2 * ε' + ENNReal.ofReal γ := by
        rw [ENNReal.inv_mul_cancel hNe (ENNReal.natCast_ne_top _), one_mul]

/-- **The transfer from preset edges to advice, with the constants of this proof**: for `γ > 0`
and `P ≥ q(S + log₂ γ⁻¹)`, a computation of at most `q` queries on `S` bits of advice whose event
has average at most `ε'` over the objects containing any set of at most `P` edges has the event
with average at most `2ε' + γ` over the objects with their advice. -/
theorem average_advice_le (hans : ∀ ω t a, holds ω (edge t a) ↔ ans ω t = a) {α : Type}
    {S : ℕ} (f : Ω → BitVec S) (D : BitVec S → OracleComp (unifSpec + spec) α) {q P : ℕ}
    (hD : ∀ a, Common.QueryCostAtMost (D a) (modelCost (spec := spec)) q) (p : α → Prop) (ε' : ℝ≥0∞)
    (hBF : ∀ a, ∀ L : Finset E, (containingIn holds L).Nonempty → L.card ≤ P →
      ∑ ω ∈ containingIn holds L, Pr{let z ← simulateQ (modelAnswers ans ω) (D a)}[p z] ≤
        ε' * (containingIn holds L).card)
    {γ : ℝ} (hγ : 0 < γ) (hPq : q * (S + Real.logb 2 γ⁻¹) ≤ P) :
    (Fintype.card Ω : ℝ≥0∞)⁻¹ *
        ∑ ω, Pr{let z ← simulateQ (modelAnswers ans ω) (D (f ω))}[p z] ≤
      2 * ε' + ENNReal.ofReal γ := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · refine average_advice_le_of hans f D hD p ε' hBF hγ (β := max 1 (2 ^ S / γ))
      (le_max_left _ _) (by simp) fun n hn ↦ ?_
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
    refine average_advice_le_of hans f D hD p ε' hBF hγ (β := β)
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

/-- **The transfer with Coretti, Dodis and Guo's constants**: for `γ > 0` and
`6(S + 2 log₂ γ⁻¹)·q ≤ P`, the bound `2ε' + 2γ`. -/
theorem average_advice_le_cdg (hans : ∀ ω t a, holds ω (edge t a) ↔ ans ω t = a) {α : Type}
    {S : ℕ} (f : Ω → BitVec S) (D : BitVec S → OracleComp (unifSpec + spec) α) {q P : ℕ}
    (hD : ∀ a, Common.QueryCostAtMost (D a) (modelCost (spec := spec)) q) (p : α → Prop) (ε' : ℝ≥0∞)
    (hBF : ∀ a, ∀ L : Finset E, (containingIn holds L).Nonempty → L.card ≤ P →
      ∑ ω ∈ containingIn holds L, Pr{let z ← simulateQ (modelAnswers ans ω) (D a)}[p z] ≤
        ε' * (containingIn holds L).card)
    {γ : ℝ} (hγ : 0 < γ) (hP : 6 * (S + 2 * Real.logb 2 γ⁻¹) * q ≤ P) :
    (Fintype.card Ω : ℝ≥0∞)⁻¹ *
        ∑ ω, Pr{let z ← simulateQ (modelAnswers ans ω) (D (f ω))}[p z] ≤
      2 * ε' + 2 * ENNReal.ofReal γ := by
  by_cases hγ1 : 1 ≤ γ
  · calc (Fintype.card Ω : ℝ≥0∞)⁻¹ *
          ∑ ω, Pr{let z ← simulateQ (modelAnswers ans ω) (D (f ω))}[p z]
        ≤ (Fintype.card Ω : ℝ≥0∞)⁻¹ * ∑ _ω : Ω, 1 := by
          gcongr with ω
          exact prEvent_le_one _
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
            ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_pos.ne')
              (ENNReal.natCast_ne_top _)]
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
    refine (average_advice_le hans f D hD p ε' hBF hγ hPq).trans ?_
    gcongr
    exact le_mul_of_one_le_left (zero_le) (by norm_num)

end Model

/-! ## A permutation -/

variable {St : Type} [Fintype St] [DecidableEq St]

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

/-- **The transfer from preset edges to advice** (Coretti, Dodis and Guo, CRYPTO 2018, Theorem 1,
part 2, for a random permutation). -/
theorem adviceTransfer : AdviceTransfer := by
  intro St _ _ Adv β game win q P S ε' γ hcost hBF hγ hP f A
  have hav : Pr{let z ← adviceRun f fun a ↦ game (A a)}[win z] =
      (Fintype.card (Equiv.Perm St) : ℝ≥0∞)⁻¹ *
        ∑ π, Pr{let z ← simulateQ (modelAnswers permAns π) (game (A (f π)))}[win z] := by
    unfold adviceRun
    rw [prEvent_uniformPermutation_bind, ← Finset.mul_sum]
    simp only [permutationAnswers_eq]
  rw [hav]
  refine average_advice_le_cdg permHolds_edge f (fun a ↦ game (A a))
    (fun a ↦ permutationCost_eq (St := St) ▸ hcost (A a)) win ε' (fun a L hC hLP ↦ ?_) hγ hP
  have h := card_mul_prEvent_presetRun (isPartialPerm_toList hC) (game (A a)) win
  rw [Finset.toList_toFinset] at h
  simp only [permutationAnswers_eq] at h
  rw [← h, mul_comm]
  gcongr
  exact hBF L.toList (isPartialPerm_toList hC) (by rw [Finset.length_toList]; exact hLP) (A a)

end Recursion.Advice
