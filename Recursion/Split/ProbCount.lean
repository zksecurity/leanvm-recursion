/-
  Recursion.Split.ProbCount

  The completions of a split log: the pairs of permutations that answer its half queries, how
  one more answer splits them, and how a fresh answer is distributed among them.
-/

module

public import Recursion.Split.Interface

/-!
# Completions of a split log

Two uniform permutations, conditioned on the answers of a split log, are uniform on the
**completions** of the log (`ext`): the pairs of permutations that give every recorded answer. Every
probability of the probabilistic part is a sum over completions, normalized by their number.

* **One permutation.** The permutations extending a list of edges (`extP`). Extending by one more
  edge `(a, y)` gives as many permutations for every output `y` outside the known range
  (`card_extP_append_out`), composing with the transposition of two outputs, and as many for every
  input outside the known domain (`card_extP_append_in`).
* **Two halves.** The completions of a split log are a product (`ext`, `mem_ext`). A half query
  splits them by its answer (`sum_ext_eq_sum`). A new query is answered outside the known answers
  of its side (`knownAns`, `ans_notMem_knownAns`), equally often by every fresh answer
  (`card_ext_append_eq`), and there are at least `2^1600 - |ℓ|` fresh answers
  (`card_freshAns_ge`). Hence a sum over the completions is the average over fresh answers of the
  sums over the extended completions (`sum_ext_le_of_fresh`), and the average over fresh answers
  of a value at most one exceeds its average over all states by at most `|ℓ| / (2^1600 - |ℓ|)`
  (`avg_fresh_le`).
* **Fibres.** A uniform state has a given capacity (lanes `16 … 24`) with probability `2^-576`,
  a given `cap8` (lanes `17 … 24`) with probability `2^-512` and a given `laneDigest` (lanes
  `0 … 3`) with probability `2^-256` (`sum_capOf_div_le'`, `sum_cap8_le`, `sum_laneDigest_le`).
-/

namespace Recursion.Split

open LeanVM LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open scoped ENNReal

@[expose] public section

/- The enumerations of `Digest` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## Completions of the edges of one permutation -/

section Perm

variable {S : Type} [Fintype S] [DecidableEq S]

/-- The permutations of `S` extending the edges `E`: `π a = b` for every edge `(a, b)`. -/
def extP (E : List (S × S)) : Finset (Equiv.Perm S) :=
  Finset.univ.filter fun π ↦ ∀ e ∈ E, π e.1 = e.2

theorem mem_extP {E : List (S × S)} {π : Equiv.Perm S} : π ∈ extP E ↔ ∀ e ∈ E, π e.1 = e.2 := by
  simp only [extP, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_extP_append {E : List (S × S)} {a b : S} {π : Equiv.Perm S} :
    π ∈ extP (E ++ [(a, b)]) ↔ π ∈ extP E ∧ π a = b := by
  simp only [mem_extP, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]

theorem extP_nil : extP ([] : List (S × S)) = Finset.univ := by
  ext π
  simp only [mem_extP, List.not_mem_nil, false_imp_iff, implies_true, Finset.mem_univ]

/-- **Output symmetry.** Two outputs outside the known range extend equally often. -/
theorem card_extP_append_out {E : List (S × S)} {a y y' : S} (hy : y ∉ E.map Prod.snd)
    (hy' : y' ∉ E.map Prod.snd) :
    (extP (E ++ [(a, y)])).card = (extP (E ++ [(a, y')])).card := by
  have hfix : ∀ e ∈ E, Equiv.swap y y' e.2 = e.2 := fun e he ↦
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ hy (by rw [← h]; exact List.mem_map_of_mem he))
      (fun h ↦ hy' (by rw [← h]; exact List.mem_map_of_mem he))
  refine Finset.card_bij' (fun π _ ↦ Equiv.swap y y' * π) (fun π _ ↦ Equiv.swap y y' * π)
    (fun π hπ ↦ ?_) (fun π hπ ↦ ?_) (fun π _ ↦ Equiv.swap_mul_self_mul _ _ _)
    (fun π _ ↦ Equiv.swap_mul_self_mul _ _ _)
  · rw [mem_extP_append] at hπ ⊢
    refine ⟨mem_extP.mpr fun e he ↦ ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, mem_extP.mp hπ.1 e he, hfix e he]
    · rw [Equiv.Perm.mul_apply, hπ.2, Equiv.swap_apply_left]
  · rw [mem_extP_append] at hπ ⊢
    refine ⟨mem_extP.mpr fun e he ↦ ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, mem_extP.mp hπ.1 e he, hfix e he]
    · rw [Equiv.Perm.mul_apply, hπ.2, Equiv.swap_apply_right]

/-- **Input symmetry.** Two inputs outside the known domain extend equally often. -/
theorem card_extP_append_in {E : List (S × S)} {x x' b : S} (hx : x ∉ E.map Prod.fst)
    (hx' : x' ∉ E.map Prod.fst) :
    (extP (E ++ [(x, b)])).card = (extP (E ++ [(x', b)])).card := by
  have hfix : ∀ e ∈ E, Equiv.swap x x' e.1 = e.1 := fun e he ↦
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx (by rw [← h]; exact List.mem_map_of_mem he))
      (fun h ↦ hx' (by rw [← h]; exact List.mem_map_of_mem he))
  refine Finset.card_bij' (fun π _ ↦ π * Equiv.swap x x') (fun π _ ↦ π * Equiv.swap x x')
    (fun π hπ ↦ ?_) (fun π hπ ↦ ?_) (fun π _ ↦ Equiv.mul_swap_mul_self _ _ _)
    (fun π _ ↦ Equiv.mul_swap_mul_self _ _ _)
  · rw [mem_extP_append] at hπ ⊢
    refine ⟨mem_extP.mpr fun e he ↦ ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, hfix e he, mem_extP.mp hπ.1 e he]
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, hπ.2]
  · rw [mem_extP_append] at hπ ⊢
    refine ⟨mem_extP.mpr fun e he ↦ ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, hfix e he, mem_extP.mp hπ.1 e he]
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hπ.2]

/-- An extension maps an input outside the known domain outside the known range. -/
theorem apply_notMem_snd {E : List (S × S)} {π : Equiv.Perm S} (hπ : π ∈ extP E) {x : S}
    (hx : x ∉ E.map Prod.fst) : π x ∉ E.map Prod.snd := by
  intro h
  obtain ⟨e, he, hex⟩ := List.mem_map.mp h
  exact hx (List.mem_map.mpr ⟨e, he, π.injective ((mem_extP.mp hπ e he).trans hex)⟩)

/-- An extension's inverse maps an output outside the known range outside the known domain. -/
theorem symm_apply_notMem_fst {E : List (S × S)} {π : Equiv.Perm S} (hπ : π ∈ extP E) {y : S}
    (hy : y ∉ E.map Prod.snd) : π.symm y ∉ E.map Prod.fst := by
  intro h
  obtain ⟨e, he, hey⟩ := List.mem_map.mp h
  exact hy (List.mem_map.mpr ⟨e, he, by rw [← mem_extP.mp hπ e he, hey, Equiv.apply_symm_apply]⟩)

end Perm

/-! ## Completions of a split log -/

/-- **The completions of a split log**: the pair giving every recorded answer. -/
noncomputable def ext (ℓ : SplitLog) : Finset PermutationPair := extP (uEdges ℓ) ×ˢ extP (vEdges ℓ)

theorem ans_eq_iff (T : PermutationPair) (e : HalfQuery × KeccakState) :
    T.ans e.1 = e.2 ↔ (∀ p, uEdge e = some p → T.1 p.1 = p.2) ∧
      (∀ p, vEdge e = some p → T.2 p.1 = p.2) := by
  obtain ⟨q, a⟩ := e
  rcases q with ⟨_ | _, x⟩ | ⟨_ | _, y⟩
  · simp only [PermutationPair.ans, uEdge, vEdge, Option.some.injEq, forall_eq', reduceCtorEq,
      false_imp_iff, implies_true, and_true]
  · simp only [PermutationPair.ans, uEdge, vEdge, Option.some.injEq, forall_eq', reduceCtorEq,
      false_imp_iff, implies_true, true_and]
  · simp only [PermutationPair.ans, uEdge, vEdge, Option.some.injEq, forall_eq', reduceCtorEq,
      false_imp_iff, implies_true, and_true]
    rw [Equiv.symm_apply_eq, eq_comm]
  · simp only [PermutationPair.ans, uEdge, vEdge, Option.some.injEq, forall_eq', reduceCtorEq,
      false_imp_iff, implies_true, true_and]
    rw [Equiv.symm_apply_eq, eq_comm]

theorem mem_ext {ℓ : SplitLog} {T : PermutationPair} : T ∈ ext ℓ ↔ ∀ e ∈ ℓ, T.ans e.1 = e.2 := by
  simp only [ext, Finset.mem_product, mem_extP, uEdges, vEdges, List.mem_filterMap,
    forall_exists_index, and_imp, ans_eq_iff]
  constructor
  · rintro ⟨hu, hv⟩ e he
    exact ⟨fun p hp ↦ hu p e he hp, fun p hp ↦ hv p e he hp⟩
  · intro h
    exact ⟨fun p e he hp ↦ (h e he).1 p hp, fun p e he hp ↦ (h e he).2 p hp⟩

theorem ext_nil : ext [] = Finset.univ := by
  simp only [ext, uEdges, vEdges, List.filterMap_nil, extP_nil, Finset.univ_product_univ]

theorem ext_append (ℓ : SplitLog) (e : HalfQuery × KeccakState) :
    ext (ℓ ++ [e]) = (ext ℓ).filter fun T ↦ T.ans e.1 = e.2 := by
  ext T
  simp only [Finset.mem_filter, mem_ext, List.mem_append, List.mem_singleton, or_imp,
    forall_and, forall_eq]

theorem mem_ext_append {ℓ : SplitLog} {e : HalfQuery × KeccakState} {T : PermutationPair} :
    T ∈ ext (ℓ ++ [e]) ↔ T ∈ ext ℓ ∧ T.ans e.1 = e.2 := by
  rw [ext_append, Finset.mem_filter]

theorem ext_append_append (ℓ ℓ' : SplitLog) :
    ext (ℓ ++ ℓ') = (ext ℓ).filter fun T ↦ ∀ e ∈ ℓ', T.ans e.1 = e.2 := by
  ext T
  simp only [Finset.mem_filter, mem_ext, List.mem_append, or_imp, forall_and]

/-- **A half query splits the completions by its answer.** -/
theorem sum_ext_eq_sum (ℓ : SplitLog) (q : HalfQuery) (G : PermutationPair → ℝ≥0∞) :
    ∑ T ∈ ext ℓ, G T = ∑ y, ∑ T ∈ ext (ℓ ++ [(q, y)]), G T := by
  simp only [ext_append]
  exact (Finset.sum_fiberwise (ext ℓ) (fun T ↦ T.ans q) G).symm

theorem card_eq_sum_ones {β : Type} (s : Finset β) : ((s.card : ℕ) : ℝ≥0∞) = ∑ _x ∈ s, 1 := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]

theorem card_ext_eq_sum (ℓ : SplitLog) (q : HalfQuery) :
    ((ext ℓ).card : ℝ≥0∞) = ∑ y, ((ext (ℓ ++ [(q, y)])).card : ℝ≥0∞) := by
  rw [card_eq_sum_ones, sum_ext_eq_sum ℓ q]
  exact Finset.sum_congr rfl fun y _ ↦ (card_eq_sum_ones _).symm

/-! ## Fresh answers -/

/-- The answers already known on the side of a half query: the known range for a forward query,
the known domain for an inverse query, of its half. -/
def knownAns (ℓ : SplitLog) : HalfQuery → List KeccakState
  | .fwd .u _ => uRan ℓ
  | .inv .u _ => uDom ℓ
  | .fwd .v _ => vRan ℓ
  | .inv .v _ => vDom ℓ

/-- The fresh answers of a half query: the states outside its known answers. -/
noncomputable def freshAns (ℓ : SplitLog) (q : HalfQuery) : Finset KeccakState :=
  Finset.univ.filter fun y ↦ y ∉ knownAns ℓ q

theorem mem_freshAns {ℓ : SplitLog} {q : HalfQuery} {y : KeccakState} :
    y ∈ freshAns ℓ q ↔ y ∉ knownAns ℓ q := by
  simp only [freshAns, Finset.mem_filter, Finset.mem_univ, true_and]

theorem length_knownAns_le (ℓ : SplitLog) (q : HalfQuery) : (knownAns ℓ q).length ≤ ℓ.length := by
  have h := length_uEdges_add_vEdges_le ℓ
  rcases q with ⟨_ | _, x⟩ | ⟨_ | _, y⟩ <;>
    simp only [knownAns, uRan, uDom, vRan, vDom, List.length_map] <;> omega

/-- At least `|S| - |ℓ|` answers are fresh. -/
theorem card_freshAns_ge (ℓ : SplitLog) (q : HalfQuery) :
    Fintype.card KeccakState - ℓ.length ≤ (freshAns ℓ q).card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun y : KeccakState ↦ y ∈ knownAns ℓ q)
  have hin : (Finset.univ.filter fun y : KeccakState ↦ y ∈ knownAns ℓ q).card ≤ ℓ.length :=
    calc _ ≤ (knownAns ℓ q).toFinset.card :=
          Finset.card_le_card fun y hy ↦ by
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] using hy
      _ ≤ (knownAns ℓ q).length := List.toFinset_card_le _
      _ ≤ ℓ.length := length_knownAns_le ℓ q
  rw [Finset.card_univ] at hsplit
  simp only [freshAns]
  omega

/-- **A new half query is answered with a fresh answer.** -/
theorem ans_notMem_knownAns {ℓ : SplitLog} {q : HalfQuery} (hq : IsNew ℓ q) {T : PermutationPair}
    (hT : T ∈ ext ℓ) : T.ans q ∉ knownAns ℓ q := by
  rw [ext, Finset.mem_product] at hT
  rcases q with ⟨_ | _, x⟩ | ⟨_ | _, y⟩
  · exact apply_notMem_snd hT.1 hq
  · exact apply_notMem_snd hT.2 hq
  · exact symm_apply_notMem_fst hT.1 hq
  · exact symm_apply_notMem_fst hT.2 hq

theorem uEdges_concat (ℓ : SplitLog) (e : HalfQuery × KeccakState) :
    uEdges (ℓ ++ [e]) = uEdges ℓ ++ (uEdge e).toList := by
  simp only [uEdges, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  cases uEdge e <;> rfl

theorem vEdges_concat (ℓ : SplitLog) (e : HalfQuery × KeccakState) :
    vEdges (ℓ ++ [e]) = vEdges ℓ ++ (vEdge e).toList := by
  simp only [vEdges, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  cases vEdge e <;> rfl

/-- **Symmetry**: every fresh answer extends the completions equally often. -/
theorem card_ext_append_eq {ℓ : SplitLog} (q : HalfQuery) {y y' : KeccakState}
    (hy : y ∉ knownAns ℓ q) (hy' : y' ∉ knownAns ℓ q) :
    (ext (ℓ ++ [(q, y)])).card = (ext (ℓ ++ [(q, y')])).card := by
  simp only [ext, uEdges_concat, vEdges_concat, Finset.card_product]
  rcases q with ⟨_ | _, x⟩ | ⟨_ | _, m⟩ <;>
    simp only [uEdge, vEdge, Option.toList_some, Option.toList_none, List.append_nil] <;>
    simp only [knownAns, uRan, vRan, uDom, vDom] at hy hy'
  · rw [card_extP_append_out hy hy']
  · rw [card_extP_append_out hy hy']
  · rw [card_extP_append_in hy hy']
  · rw [card_extP_append_in hy hy']

/-- **A sum over completions, at a new query, is an average over fresh answers**: if the sum over
the completions extended by each fresh answer `y` is at most `φ y` per completion, the sum over the
completions is at most the average of `φ` over the fresh answers per completion. -/
theorem sum_ext_le_of_fresh {ℓ : SplitLog} {q : HalfQuery} (hq : IsNew ℓ q)
    (G : PermutationPair → ℝ≥0∞)
    (φ : KeccakState → ℝ≥0∞)
    (hφ : ∀ y ∈ freshAns ℓ q,
      ∑ T ∈ ext (ℓ ++ [(q, y)]), G T ≤ φ y * (ext (ℓ ++ [(q, y)])).card) :
    ∑ T ∈ ext ℓ, G T ≤
      (∑ y ∈ freshAns ℓ q, φ y) / (freshAns ℓ q).card * (ext ℓ).card := by
  have hzero : ∀ y ∉ freshAns ℓ q, ext (ℓ ++ [(q, y)]) = ∅ := by
    intro y hy
    refine Finset.eq_empty_of_forall_notMem fun T hT ↦ ?_
    rw [mem_ext_append] at hT
    have h := ans_notMem_knownAns hq hT.1
    rw [hT.2] at h
    exact hy (mem_freshAns.mpr h)
  have hsub : ∀ (H : KeccakState → ℝ≥0∞), (∀ y ∉ freshAns ℓ q, H y = 0) →
      ∑ y, H y = ∑ y ∈ freshAns ℓ q, H y := fun H hH ↦
    (Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ hH y hy).symm
  rw [sum_ext_eq_sum ℓ q G, hsub _ fun y hy ↦ by rw [hzero y hy, Finset.sum_empty]]
  rcases (freshAns ℓ q).eq_empty_or_nonempty with hF | ⟨y0, hy0⟩
  · rw [hF, Finset.sum_empty]
    exact zero_le
  set c : ℕ := (ext (ℓ ++ [(q, y0)])).card
  have hc : ∀ y ∈ freshAns ℓ q, (ext (ℓ ++ [(q, y)])).card = c := fun y hy ↦
    card_ext_append_eq q (mem_freshAns.mp hy) (mem_freshAns.mp hy0)
  have hcard : ((ext ℓ).card : ℝ≥0∞) = (freshAns ℓ q).card * c := by
    rw [card_ext_eq_sum ℓ q, hsub _ fun y hy ↦ by rw [hzero y hy, Finset.card_empty, Nat.cast_zero],
      Finset.sum_congr rfl fun y hy ↦ by rw [hc y hy], Finset.sum_const, nsmul_eq_mul]
  have hF0 : ((freshAns ℓ q).card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨y0, hy0⟩).ne'
  calc ∑ y ∈ freshAns ℓ q, ∑ T ∈ ext (ℓ ++ [(q, y)]), G T
      ≤ ∑ y ∈ freshAns ℓ q, φ y * c :=
        Finset.sum_le_sum fun y hy ↦ (hφ y hy).trans_eq (by rw [hc y hy])
    _ = (∑ y ∈ freshAns ℓ q, φ y) / (freshAns ℓ q).card * ((freshAns ℓ q).card * c) := by
        rw [← mul_assoc, ENNReal.div_mul_cancel hF0 (ENNReal.natCast_ne_top _), Finset.sum_mul]
    _ = _ := by rw [hcard]

/-- `2^1600` as the number of states. -/
theorem card_kstate_ennreal : (Fintype.card KeccakState : ℝ≥0∞) = 2 ^ 1600 := by
  rw [card_kstate, Nat.cast_pow, Nat.cast_ofNat]

/-- At least `2^1600 - |ℓ|` fresh answers, in `ℝ≥0∞`. -/
theorem card_freshAns_ge' (ℓ : SplitLog) (q : HalfQuery) :
    (2 ^ 1600 : ℝ≥0∞) - ℓ.length ≤ (freshAns ℓ q).card := by
  rw [← card_kstate_ennreal, ← ENNReal.natCast_sub]
  exact_mod_cast card_freshAns_ge ℓ q

/-- **Averaging over fresh answers.** For values at most one, the average over the fresh answers
exceeds the average over all states by at most `|ℓ| / (2^1600 - |ℓ|)`. -/
theorem avg_fresh_le (ℓ : SplitLog) (q : HalfQuery) (φ : KeccakState → ℝ≥0∞)
    (hφ : ∀ y, φ y ≤ 1) :
    (∑ y ∈ freshAns ℓ q, φ y) / (freshAns ℓ q).card ≤
      (∑ y, φ y) / 2 ^ 1600 + ℓ.length / (2 ^ 1600 - ℓ.length) := by
  set F := freshAns ℓ q
  set f : ℝ≥0∞ := (F.card : ℝ≥0∞)
  set N : ℝ≥0∞ := 2 ^ 1600
  have hN0 : N ≠ 0 := pow_ne_zero _ two_ne_zero
  have hNt : N ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hcardN : (Fintype.card KeccakState : ℝ≥0∞) = N := card_kstate_ennreal
  have hfN : f ≤ N := by
    rw [← hcardN]
    show ((F.card : ℕ) : ℝ≥0∞) ≤ _
    exact_mod_cast Finset.card_le_univ F
  have hft : f ≠ ⊤ := ENNReal.natCast_ne_top _
  rcases eq_or_ne f 0 with hf0 | hf0
  · have : F = ∅ := Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp hf0)
    rw [this, Finset.sum_empty, ENNReal.zero_div]
    exact zero_le
  set A := ∑ y, φ y
  have hAN : A ≤ N := by
    calc A ≤ ∑ _y : KeccakState, (1 : ℝ≥0∞) := Finset.sum_le_sum fun y _ ↦ hφ y
      _ = N := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_kstate_ennreal]
  have hx : A / N ≤ 1 := ENNReal.div_le_of_le_mul (by rw [one_mul]; exact hAN)
  have hsplitN : N / f = 1 + (N - f) / f := by
    rw [← ENNReal.div_self hf0 hft, ← ENNReal.add_div, add_tsub_cancel_of_le hfN]
  have hAf : A / f = A / N * (N / f) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_assoc N⁻¹,
      ENNReal.inv_mul_cancel hN0 hNt, one_mul]
  have hdisc : (N - f) / f ≤ ℓ.length / (N - ℓ.length) := by
    have h1 : N - f ≤ ℓ.length := by
      rw [tsub_le_iff_right, ← hcardN]
      have : Fintype.card KeccakState - ℓ.length ≤ F.card := card_freshAns_ge ℓ q
      have h2 : Fintype.card KeccakState ≤ ℓ.length + F.card := by omega
      calc ((Fintype.card KeccakState : ℕ) : ℝ≥0∞) ≤ ((ℓ.length + F.card : ℕ) : ℝ≥0∞) := by
            exact_mod_cast h2
        _ = ℓ.length + f := by rw [Nat.cast_add]
    exact ENNReal.div_le_div h1 (card_freshAns_ge' ℓ q)
  calc (∑ y ∈ F, φ y) / f ≤ A / f := by
        gcongr
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ F)
    _ = A / N + A / N * ((N - f) / f) := by rw [hAf, hsplitN, mul_add, mul_one]
    _ ≤ A / N + 1 * ((N - f) / f) := by gcongr
    _ ≤ A / N + ℓ.length / (N - ℓ.length) := by rw [one_mul]; gcongr

/-- An average of a constant over the fresh answers is the constant. -/
theorem avg_fresh_const (ℓ : SplitLog) (q : HalfQuery) (c : ℝ≥0∞) :
    (∑ _y ∈ freshAns ℓ q, c) / (freshAns ℓ q).card ≤ c := by
  rw [Finset.sum_const, nsmul_eq_mul]
  rcases eq_or_ne ((freshAns ℓ q).card : ℝ≥0∞) 0 with h0 | h0
  · rw [h0, zero_mul, ENNReal.zero_div]; exact zero_le
  · rw [mul_comm, ENNReal.mul_div_cancel_right h0 (ENNReal.natCast_ne_top _)]

/-- The states whose projection lies in a list: at most its length times the largest fibre. -/
theorem sum_ind_mem_le' {X : Type} (f : KeccakState → X) (l : List X) (c : ℝ≥0∞)
    (hc : ∀ x, ∑ u : KeccakState, ind (f u = x) ≤ c) :
    ∑ u : KeccakState, ind (f u ∈ l) ≤ l.length * c := by
  induction l with
  | nil => simp only [List.not_mem_nil, ind_of_not not_false, Finset.sum_const_zero,
      List.length_nil, Nat.cast_zero, zero_mul, le_refl]
  | cons x l ih =>
    calc ∑ u : KeccakState, ind (f u ∈ x :: l)
        ≤ ∑ u : KeccakState, (ind (f u = x) + ind (f u ∈ l)) := by
          gcongr with u
          refine (ind_mono fun h ↦ ?_).trans (ind_or_le _ _)
          simpa only [List.mem_cons] using h
      _ = ∑ u : KeccakState, ind (f u = x) + ∑ u : KeccakState, ind (f u ∈ l) :=
          Finset.sum_add_distrib
      _ ≤ c + l.length * c := add_le_add (hc x) ih
      _ = (x :: l).length * c := by
          rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-- The average over fresh answers of the indicator of a list is at most its length over
`2^1600 - |ℓ|`. -/
theorem avg_fresh_mem_le (ℓ : SplitLog) (q : HalfQuery) (l : List KeccakState) :
    (∑ y ∈ freshAns ℓ q, ind (y ∈ l)) / (freshAns ℓ q).card ≤
      l.length / (2 ^ 1600 - ℓ.length) := by
  have hs : ∑ y ∈ freshAns ℓ q, ind (y ∈ l) ≤ l.length := by
    calc ∑ y ∈ freshAns ℓ q, ind (y ∈ l) ≤ ∑ y, ind (id y ∈ l) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ l.length * 1 := sum_ind_mem_le' id l 1 fun x ↦
          sum_ind_le_one fun u u' hu hu' ↦ hu.trans hu'.symm
      _ = l.length := mul_one _
  exact ENNReal.div_le_div hs (card_freshAns_ge' ℓ q)

/-! ## Fibres of the projections of a state -/

/-- A function of a state determined injectively by the second component of a split takes a
given value on at most `|S| / |γ|` states. -/
theorem sum_ind_fibre_snd_le {β γ X : Type} [Fintype β] [Fintype γ] [Nonempty β]
    (e : KeccakState ≃ β × γ) (f : KeccakState → X)
    (hf : ∀ u u', f u = f u' → (e u).2 = (e u').2) (x : X) :
    (∑ u, ind (f u = x)) / Fintype.card KeccakState ≤ (Fintype.card γ : ℝ≥0∞)⁻¹ := by
  by_cases hx : ∃ u0, f u0 = x
  · obtain ⟨u0, rfl⟩ := hx
    calc (∑ u, ind (f u = f u0)) / Fintype.card KeccakState
        ≤ (∑ u, ind ((e u).2 = (e u0).2)) / Fintype.card KeccakState := by
          gcongr with u
          exact ind_mono (hf u u0)
      _ = (∑ c, ind (c = (e u0).2)) / Fintype.card γ := sum_snd_div e fun c ↦ ind (c = (e u0).2)
      _ ≤ 1 / Fintype.card γ := by
          gcongr
          exact sum_ind_le_one fun c c' hc hc' ↦ hc.trans hc'.symm
      _ = (Fintype.card γ : ℝ≥0∞)⁻¹ := one_div _
  · push Not at hx
    simp only [ind, hx, ite_false, Finset.sum_const_zero, ENNReal.zero_div]
    exact zero_le

theorem sum_ind_fibre_fst_le {β γ X : Type} [Fintype β] [Fintype γ] [Nonempty γ]
    (e : KeccakState ≃ β × γ) (f : KeccakState → X)
    (hf : ∀ u u', f u = f u' → (e u).1 = (e u').1) (x : X) :
    (∑ u, ind (f u = x)) / Fintype.card KeccakState ≤ (Fintype.card β : ℝ≥0∞)⁻¹ :=
  sum_ind_fibre_snd_le (e.trans (Equiv.prodComm β γ)) f (fun u u' h ↦ hf u u' h) x

theorem card_fun_uint64 (m : ℕ) : (Fintype.card (Fin m → UInt64) : ℝ≥0∞) = 2 ^ (64 * m) := by
  rw [Fintype.card_fun, Fintype.card_fin, card_uint64, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- A uniform state has a given capacity with probability `2^-576`. -/
theorem sum_capOf_div_le' (c : Fin 9 → UInt64) :
    (∑ u : KeccakState, ind (capOf u = c)) / 2 ^ 1600 ≤ (2 ^ 576 : ℝ≥0∞)⁻¹ := by
  have h := sum_ind_fibre_snd_le capEquiv capOf (fun u u' h ↦ by rw [capEquiv_snd, capEquiv_snd, h]) c
  rwa [card_kstate_ennreal, card_fun_uint64] at h

theorem lane_eq_of_cap8_eq {u u' : KeccakState} (h : cap8 u = cap8 u') (i : ℕ) (hi : 17 ≤ i) :
    Keccak.lane u i = Keccak.lane u' i := by
  have h' := congrArg (fun l : List UInt64 ↦ l.getD (i - 17) 0) h
  simp only [cap8, List.getD_eq_getElem?_getD, List.getElem?_drop, Vector.getElem?_toList] at h'
  simp only [Keccak.lane, Array.getD_eq_getD_getElem?]
  rw [show 17 + (i - 17) = i by omega] at h'
  simpa only [Vector.getElem?_toArray] using h'

/-- A uniform state has a given `cap8` with probability `2^-512`. -/
theorem sum_cap8_le (c : List UInt64) :
    (∑ u : KeccakState, ind (cap8 u = c)) / 2 ^ 1600 ≤ (2 ^ 512 : ℝ≥0∞)⁻¹ := by
  have h := sum_ind_fibre_snd_le (splitEquiv 17 (by norm_num)) cap8 (fun u u' h ↦ by
    funext i
    rw [splitEquiv_snd, splitEquiv_snd]
    exact lane_eq_of_cap8_eq h _ (by omega)) c
  rwa [card_kstate_ennreal, card_fun_uint64] at h

/-- A uniform state has a given `laneDigest` with probability `2^-256`. -/
theorem sum_laneDigest_le (d : Digest) :
    (∑ u : KeccakState, ind (laneDigest u = d)) / 2 ^ 1600 ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  have h := sum_ind_fibre_fst_le (splitEquiv 4 (by norm_num)) laneDigest (fun u u' h ↦ by
    funext i
    rw [splitEquiv_fst, splitEquiv_fst]
    have h' := congrArg (fun v : Digest ↦ v[(i : ℕ)]'i.isLt) h
    fin_cases i <;> exact h') d
  rwa [card_kstate_ennreal, card_fun_uint64] at h

/-- The states whose projection lies in a list: at most its length times the fibre. -/
theorem sum_ind_mem_le {X : Type} (f : KeccakState → X) (l : List X) (c : ℝ≥0∞)
    (hc : ∀ x, (∑ u : KeccakState, ind (f u = x)) / 2 ^ 1600 ≤ c) :
    (∑ u : KeccakState, ind (f u ∈ l)) / 2 ^ 1600 ≤ l.length * c := by
  induction l with
  | nil => simp only [List.not_mem_nil, ind_of_not not_false, Finset.sum_const_zero,
      ENNReal.zero_div, List.length_nil, Nat.cast_zero, zero_mul, le_refl]
  | cons x l ih =>
    calc (∑ u : KeccakState, ind (f u ∈ x :: l)) / 2 ^ 1600
        ≤ (∑ u : KeccakState, (ind (f u = x) + ind (f u ∈ l))) / 2 ^ 1600 := by
          gcongr with u
          refine (ind_mono fun h ↦ ?_).trans (ind_or_le _ _)
          simpa only [List.mem_cons] using h
      _ = (∑ u : KeccakState, ind (f u = x)) / 2 ^ 1600 +
            (∑ u : KeccakState, ind (f u ∈ l)) / 2 ^ 1600 := by
          rw [Finset.sum_add_distrib, ENNReal.add_div]
      _ ≤ c + l.length * c := add_le_add (hc x) ih
      _ = (x :: l).length * c := by
          rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

end
end Recursion.Split
