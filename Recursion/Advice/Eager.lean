/-
  Recursion.Advice.Eager

  The permutation drawn up front, as sums over permutations, and its agreement with leanVM's lazily
  sampled permutation.
-/

import Recursion.Advice.Dense

/-!
# The lazy and the eager permutation

**Sums.** A run against a uniform permutation is the average over all permutations
(`prEvent_uniformPermutation_bind`), and a run from preset edges `L` the average over the
permutations containing `L` (`card_mul_prEvent_presetRun`).

**Agreement** (`lazyEagerAgree`). For a consistent list `L` of edges, `|containing L|` times the
probability of an event of the lazy run from `L` is the sum, over the permutations containing `L`,
of its probability against the permutation (`card_mul_prEvent_lazy`). The proof is an induction
over the computation. A recorded answer is that of every permutation containing `L`. A fresh
forward query `x` is drawn uniformly outside the outputs of `L`; the permutations containing `L`
split by their value `y` at `x` into sets of equal size, those containing `(x, y) :: L`, because
composing with the swap of two unused outputs maps one onto the other
(`card_containing_insert_forward`, `card_mul_prEvent_uniformAvoiding_forward`). The inverse query
is the same with inputs and outputs exchanged.
-/

namespace Recursion.Advice

open OracleComp OracleSpec
open scoped ENNReal

variable {St : Type} [Fintype St] [DecidableEq St]

/-! ## Sums over permutations -/

/-- A run against a uniform element of a finite type is the average over its elements. -/
theorem prEvent_uniformSample_bind {T β : Type} [Fintype T] [SampleableType T]
    (k : T → ProbComp β) (p : β → Prop) :
    Pr{let z ← ($ᵗ T) >>= k}[p z] = ∑ t, (Fintype.card T : ℝ≥0∞)⁻¹ * Pr{let z ← k t}[p z] := by
  rw [prEvent_bind_eq_sum_fintype]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [SampleableType.prEvent_uniformSample_eq_singleton]

/-- **A run against a uniform permutation is the average over the permutations.** -/
theorem prEvent_uniformPermutation_bind {β : Type} (k : Equiv.Perm St → ProbComp β)
    (p : β → Prop) :
    Pr{let z ← uniformPermutation St >>= k}[p z] =
      ∑ π, (Fintype.card (Equiv.Perm St) : ℝ≥0∞)⁻¹ * Pr{let z ← k π}[p z] := by
  let : SampleableType (Equiv.Perm St) := SampleableType.ofFintype (Equiv.Perm St)
  exact prEvent_uniformSample_bind (T := Equiv.Perm St) k p

theorem exists_mem_containing_toFinset {L : Common.PermutationEdges St}
    (hL : Common.IsPartialPerm L) : ∃ π, π ∈ containing L.toFinset := by
  obtain ⟨π, hπ⟩ := Common.exists_perm_extends hL
  exact ⟨π, mem_containing.mpr fun e he ↦ hπ e (List.mem_toFinset.mp he)⟩

theorem card_containing_pos {L : Common.PermutationEdges St} (hL : Common.IsPartialPerm L) :
    0 < (containing L.toFinset).card := by
  obtain ⟨π, hπ⟩ := exists_mem_containing_toFinset hL
  exact Finset.card_pos.mpr ⟨π, hπ⟩

/-- **A run from preset edges is the average over the permutations containing them**:
`|containing L|` times its probability is the sum of the probabilities against them. -/
theorem card_mul_prEvent_presetRun {β : Type} {L : Common.PermutationEdges St}
    (hL : Common.IsPartialPerm L) (D : OracleComp (PermutationOracles St) β) (p : β → Prop) :
    ((containing L.toFinset).card : ℝ≥0∞) * Pr{let z ← presetRun L D}[p z] =
      ∑ π ∈ containing L.toFinset, Pr{let z ← simulateQ (permutationAnswers π) D}[p z] := by
  have h : ∃ π : Equiv.Perm St, ∀ e ∈ L, π e.1 = e.2 := Common.exists_perm_extends hL
  have hmem : ∀ π, π ∈ containing L.toFinset ↔ ∀ e ∈ L, π e.1 = e.2 := fun π ↦ by
    simp [mem_containing]
  unfold presetRun uniformContaining
  let : Nonempty {π : Equiv.Perm St // ∀ e ∈ L, π e.1 = e.2} := ⟨⟨h.choose, h.choose_spec⟩⟩
  let : SampleableType {π : Equiv.Perm St // ∀ e ∈ L, π e.1 = e.2} :=
    SampleableType.subtype (Equiv.Perm St) fun π ↦ ∀ e ∈ L, π e.1 = e.2
  rw [dite_eq_left_of_eq_true (eq_true h), bind_map_left, prEvent_uniformSample_bind,
    Fintype.card_subtype,
    ← Finset.mul_sum]
  have e : Finset.univ.filter (fun π : Equiv.Perm St ↦ ∀ e ∈ L, π e.1 = e.2) =
      containing L.toFinset := by
    ext π
    simp [hmem]
  rw [e, ← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast (card_containing_pos hL).ne')
    (ENNReal.natCast_ne_top _), one_mul]
  exact (Finset.sum_subtype _ hmem fun π ↦
    Pr{let z ← simulateQ (permutationAnswers π) D}[p z]).symm

/-! ## The fresh answers -/

/-- A permutation containing a consistent list maps an input outside the list outside its outputs.
-/
theorem apply_notMem_snd {L : Common.PermutationEdges St} {x : St}
    (hx : x ∉ L.map Prod.fst) {π : Equiv.Perm St} (hπ : π ∈ containing L.toFinset) :
    π x ∉ L.map Prod.snd := by
  intro h
  obtain ⟨⟨a, b⟩, he, hb⟩ := List.mem_map.mp h
  have hab : π a = b := mem_containing.mp hπ _ (List.mem_toFinset.mpr he)
  have : a = x := π.injective (by rw [hab]; exact hb)
  exact hx (List.mem_map.mpr ⟨(a, b), he, this⟩)

/-- A permutation containing a consistent list maps an output outside the list to an input outside
its inputs. -/
theorem symm_apply_notMem_fst {L : Common.PermutationEdges St} {y : St}
    (hy : y ∉ L.map Prod.snd) {π : Equiv.Perm St} (hπ : π ∈ containing L.toFinset) :
    π.symm y ∉ L.map Prod.fst := by
  intro h
  obtain ⟨⟨a, b⟩, he, ha⟩ := List.mem_map.mp h
  have hab : π a = b := mem_containing.mp hπ _ (List.mem_toFinset.mpr he)
  have : b = y := by rw [← hab]; simp only at ha; rw [ha]; exact π.apply_symm_apply y
  exact hy (List.mem_map.mpr ⟨(a, b), he, this⟩)

/-- **Forward fibers have equal size**: for an input `x` outside a list and two outputs `y`, `y'`
outside it, as many permutations containing the list map `x` to `y` as to `y'`. -/
theorem card_containing_insert_forward {L : Common.PermutationEdges St} {x y y' : St}
    (hy : y ∉ L.map Prod.snd) (hy' : y' ∉ L.map Prod.snd) :
    (containing (insert (x, y) L.toFinset)).card =
      (containing (insert (x, y') L.toFinset)).card := by
  have key : ∀ {y y' : St}, y ∉ L.map Prod.snd → y' ∉ L.map Prod.snd →
      ∀ π ∈ containing (insert (x, y) L.toFinset),
        Equiv.swap y y' * π ∈ containing (insert (x, y') L.toFinset) := by
    intro y y' hy hy' π hπ
    rw [mem_containing] at hπ ⊢
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · simp [hπ (x, y) (Finset.mem_insert_self _ _)]
    · have hb : π e.1 = e.2 := hπ e (Finset.mem_insert_of_mem he)
      have h1 : e.2 ≠ y := fun h ↦ hy (h ▸ List.mem_map_of_mem (List.mem_toFinset.mp he))
      have h2 : e.2 ≠ y' := fun h ↦ hy' (h ▸ List.mem_map_of_mem (List.mem_toFinset.mp he))
      simp [hb, Equiv.swap_apply_of_ne_of_ne h1 h2]
  refine Finset.card_bij' (fun π _ ↦ Equiv.swap y y' * π) (fun π _ ↦ Equiv.swap y y' * π)
    (key hy hy') (fun π hπ ↦ ?_) (fun π _ ↦ Equiv.swap_mul_self_mul _ _ _)
    (fun π _ ↦ Equiv.swap_mul_self_mul _ _ _)
  rw [Equiv.swap_comm]
  exact key hy' hy π hπ

/-- **Inverse fibers have equal size**: for an output `y` outside a list and two inputs `x`, `x'`
outside it, as many permutations containing the list map `x` to `y` as `x'`. -/
theorem card_containing_insert_inverse {L : Common.PermutationEdges St} {x x' y : St}
    (hx : x ∉ L.map Prod.fst) (hx' : x' ∉ L.map Prod.fst) :
    (containing (insert (x, y) L.toFinset)).card =
      (containing (insert (x', y) L.toFinset)).card := by
  have key : ∀ {x x' : St}, x ∉ L.map Prod.fst → x' ∉ L.map Prod.fst →
      ∀ π ∈ containing (insert (x, y) L.toFinset),
        π * Equiv.swap x x' ∈ containing (insert (x', y) L.toFinset) := by
    intro x x' hx hx' π hπ
    rw [mem_containing] at hπ ⊢
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · simp [hπ (x, y) (Finset.mem_insert_self _ _)]
    · have hb : π e.1 = e.2 := hπ e (Finset.mem_insert_of_mem he)
      have h1 : e.1 ≠ x := fun h ↦ hx (h ▸ List.mem_map_of_mem (List.mem_toFinset.mp he))
      have h2 : e.1 ≠ x' := fun h ↦ hx' (h ▸ List.mem_map_of_mem (List.mem_toFinset.mp he))
      simp [hb, Equiv.swap_apply_of_ne_of_ne h1 h2]
  refine Finset.card_bij' (fun π _ ↦ π * Equiv.swap x x') (fun π _ ↦ π * Equiv.swap x x')
    (key hx hx') (fun π hπ ↦ ?_) (fun π _ ↦ Equiv.mul_swap_mul_self _ _ _)
    (fun π _ ↦ Equiv.mul_swap_mul_self _ _ _)
  rw [Equiv.swap_comm]
  exact key hx' hx π hπ

/-- The permutations containing a list split by their value at an input outside it. -/
theorem card_containing_eq_sum_forward {L : Common.PermutationEdges St} {x : St}
    (hx : x ∉ L.map Prod.fst) :
    (containing L.toFinset).card =
      ∑ y ∈ Finset.univ.filter (fun y ↦ y ∉ L.map Prod.snd),
        (containing (insert (x, y) L.toFinset)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun π ↦ π x)
    (t := Finset.univ.filter fun y ↦ y ∉ L.map Prod.snd)
    (fun π hπ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, apply_notMem_snd hx hπ⟩)]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [containing_insert]

/-- The permutations containing a list split by their value at an output outside it. -/
theorem card_containing_eq_sum_inverse {L : Common.PermutationEdges St} {y : St}
    (hy : y ∉ L.map Prod.snd) :
    (containing L.toFinset).card =
      ∑ x ∈ Finset.univ.filter (fun x ↦ x ∉ L.map Prod.fst),
        (containing (insert (x, y) L.toFinset)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun π ↦ π.symm y)
    (t := Finset.univ.filter fun x ↦ x ∉ L.map Prod.fst)
    (fun π hπ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, symm_apply_notMem_fst hy hπ⟩)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [containing_insert]
  congr 1
  refine Finset.filter_congr fun π _ ↦ ?_
  rw [Equiv.symm_apply_eq, eq_comm]


/-! ## Agreement -/

section Lazy

variable [SampleableType St]

theorem run'_lazy_query_bind {β : Type} (t : (PermutationOracles St).Domain)
    (g : (PermutationOracles St).Range t → OracleComp (PermutationOracles St) β)
    (L : Common.PermutationEdges St) :
    (simulateQ lazyPermutationOracles (liftM ((PermutationOracles St).query t) >>= g)).run' L =
      (lazyPermutationOracles t).run L >>= fun z ↦
        (simulateQ lazyPermutationOracles (g z.1)).run' z.2 := by
  rw [simulateQ_query_bind]
  simp [StateT.run'_eq, StateT.run_bind]


/-- The probability that a draw outside `l` is `y`: `1 / #{y ∉ l}` outside `l`, `0` in it. -/
theorem prEvent_uniformAvoiding_eq {l : List St} (h : ∃ y, y ∉ l) (y : St) :
    Pr{let z ← Common.uniformAvoiding l}[z = y] =
      if y ∈ l then 0 else ((Finset.univ.filter fun y ↦ y ∉ l).card : ℝ≥0∞)⁻¹ := by
  rw [Common.prEvent_uniformAvoiding h]
  split_ifs with hy
  · have e : Finset.univ.filter (fun z ↦ z ∉ l ∧ z = y) = ∅ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      rintro hz rfl
      exact hz hy
    rw [e, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div]
  · have e : Finset.univ.filter (fun z ↦ z ∉ l ∧ z = y) = {y} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · exact fun h ↦ h.2
      · rintro rfl
        exact ⟨hy, rfl⟩
    rw [e, Finset.card_singleton, Nat.cast_one, one_div]

/-- **A fresh forward answer**: `|containing L|` times the probability that a draw outside the
outputs of `L` is `y` is the number of permutations containing `L` and `(x, y)`. -/
theorem card_mul_prEvent_uniformAvoiding_forward {L : Common.PermutationEdges St} {x : St}
    (hx : x ∉ L.map Prod.fst) (hfree : ∃ y, y ∉ L.map Prod.snd) (y : St) :
    ((containing L.toFinset).card : ℝ≥0∞) *
        Pr{let z ← Common.uniformAvoiding (L.map Prod.snd)}[z = y] =
      (containing (insert (x, y) L.toFinset)).card := by
  rw [prEvent_uniformAvoiding_eq hfree]
  split_ifs with hy
  · rw [mul_zero, eq_comm, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro π hπ
    rw [containing_insert, Finset.mem_filter] at hπ
    exact apply_notMem_snd hx hπ.1 (hπ.2 ▸ hy)
  · rw [card_containing_eq_sum_forward hx,
      Finset.sum_congr rfl fun y' hy' ↦ card_containing_insert_forward (x := x)
        (Finset.mem_filter.mp hy').2 hy, Finset.sum_const, smul_eq_mul, Nat.cast_mul,
      mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel _ (ENNReal.natCast_ne_top _), one_mul]
    obtain ⟨y₀, hy₀⟩ := hfree
    exact_mod_cast (Finset.card_pos.mpr
      ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₀⟩⟩).ne'

/-- **A fresh inverse answer**: `|containing L|` times the probability that a draw outside the
inputs of `L` is `x` is the number of permutations containing `L` and `(x, y)`. -/
theorem card_mul_prEvent_uniformAvoiding_inverse {L : Common.PermutationEdges St} {y : St}
    (hy : y ∉ L.map Prod.snd) (hfree : ∃ x, x ∉ L.map Prod.fst) (x : St) :
    ((containing L.toFinset).card : ℝ≥0∞) *
        Pr{let z ← Common.uniformAvoiding (L.map Prod.fst)}[z = x] =
      (containing (insert (x, y) L.toFinset)).card := by
  rw [prEvent_uniformAvoiding_eq hfree]
  split_ifs with hx
  · rw [mul_zero, eq_comm, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro π hπ
    rw [containing_insert, Finset.mem_filter] at hπ
    have : π.symm y = x := by rw [← hπ.2]; exact π.symm_apply_apply x
    exact symm_apply_notMem_fst hy hπ.1 (this ▸ hx)
  · rw [card_containing_eq_sum_inverse hy,
      Finset.sum_congr rfl fun x' hx' ↦ card_containing_insert_inverse (y := y)
        (Finset.mem_filter.mp hx').2 hx, Finset.sum_const, smul_eq_mul, Nat.cast_mul,
      mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel _ (ENNReal.natCast_ne_top _), one_mul]
    obtain ⟨x₀, hx₀⟩ := hfree
    exact_mod_cast (Finset.card_pos.mpr
      ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩).ne'

omit [Fintype St] [DecidableEq St] [SampleableType St] in
theorem isPartialPerm_cons {L : Common.PermutationEdges St} (hL : Common.IsPartialPerm L)
    {x y : St} (hx : x ∉ L.map Prod.fst) (hy : y ∉ L.map Prod.snd) :
    Common.IsPartialPerm ((x, y) :: L) :=
  ⟨List.nodup_cons.mpr ⟨hx, hL.1⟩, List.nodup_cons.mpr ⟨hy, hL.2⟩⟩

/-- **The lazy run as a sum over permutations**: for a consistent list `L`, `|containing L|` times
the probability of an event of the lazy run from `L` is the sum, over the permutations containing
`L`, of its probability against the permutation. -/
theorem card_mul_prEvent_lazy {β : Type} (p : β → Prop) (D : OracleComp (PermutationOracles St) β) :
    ∀ L : Common.PermutationEdges St, Common.IsPartialPerm L →
      ((containing L.toFinset).card : ℝ≥0∞) *
          Pr{let z ← (simulateQ lazyPermutationOracles D).run' L}[p z] =
        ∑ π ∈ containing L.toFinset, Pr{let z ← simulateQ (permutationAnswers π) D}[p z] := by
  induction D using OracleComp.inductionOn with
  | pure a =>
    intro L _
    simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure, Finset.sum_const,
      nsmul_eq_mul]
  | query_bind t g ih =>
    intro L hL
    rw [run'_lazy_query_bind]
    rcases t with n | (x | y)
    · have e1 : (lazyPermutationOracles (.inl n) :
          StateT (Common.PermutationEdges St) ProbComp (Fin (n + 1))).run L =
            (fun i ↦ (i, L)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
        simp [lazyPermutationOracles]
      rw [e1, bind_map_left, prEvent_bind_eq_sum_fintype, Finset.mul_sum]
      simp_rw [simulateQ_coin_bind, prEvent_bind_eq_sum_fintype]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_left_comm, ih i L hL, Finset.mul_sum]
    · have e1 : (lazyPermutationOracles (.inr (.forward x)) :
          StateT (Common.PermutationEdges St) ProbComp St).run L =
            match Common.forwardLookup L x with
            | some y => pure (y, L)
            | none => (fun y ↦ (y, (x, y) :: L)) <$> Common.uniformAvoiding (L.map Prod.snd) := rfl
      simp_rw [simulateQ_forward_bind]
      rw [e1]
      rcases hfx : Common.forwardLookup L x with _ | y
      · have hx : x ∉ L.map Prod.fst := Common.fwdLookup_eq_none_iff.mp hfx
        have hfree : ∃ y, y ∉ L.map Prod.snd := by
          by_contra hall
          push Not at hall
          exact hx (Common.forall_mem_fst_of_forall_mem_snd hL hall x)
        dsimp only
        rw [bind_map_left, prEvent_bind_eq_sum_fintype, Finset.mul_sum,
          sum_containing_forward L.toFinset x fun π y ↦
            Pr{let z ← simulateQ (permutationAnswers π) (g y)}[p z]]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        erw [← mul_assoc, card_mul_prEvent_uniformAvoiding_forward hx hfree y]
        dsimp only
        by_cases hy : y ∈ L.map Prod.snd
        · have h0 : (containing (insert (x, y) L.toFinset)).card = 0 := by
            have := card_mul_prEvent_uniformAvoiding_forward hx hfree y
            rw [prEvent_uniformAvoiding_eq hfree] at this
            simp only [hy, ↓reduceIte, mul_zero] at this
            exact_mod_cast this.symm
          rw [h0, Nat.cast_zero, zero_mul, Finset.card_eq_zero.mp h0, Finset.sum_empty]
        · have := ih y ((x, y) :: L) (isPartialPerm_cons hL hx hy)
          rwa [List.toFinset_cons] at this
      · have hy : (x, y) ∈ L := Common.mem_of_fwdLookup_eq_some hfx
        dsimp only
        rw [pure_bind, ih y L hL]
        refine Finset.sum_congr rfl fun π hπ ↦ ?_
        rw [mem_containing.mp hπ (x, y) (List.mem_toFinset.mpr hy)]
    · have e1 : (lazyPermutationOracles (.inr (.inverse y)) :
          StateT (Common.PermutationEdges St) ProbComp St).run L =
            match Common.inverseLookup L y with
            | some x => pure (x, L)
            | none => (fun x ↦ (x, (x, y) :: L)) <$> Common.uniformAvoiding (L.map Prod.fst) := rfl
      simp_rw [simulateQ_inverse_bind]
      rw [e1]
      rcases hfy : Common.inverseLookup L y with _ | x
      · have hy : y ∉ L.map Prod.snd := Common.invLookup_eq_none_iff.mp hfy
        have hfree : ∃ x, x ∉ L.map Prod.fst := by
          by_contra hall
          push Not at hall
          exact hy (Common.forall_mem_snd_of_forall_mem_fst hL hall y)
        dsimp only
        rw [bind_map_left, prEvent_bind_eq_sum_fintype, Finset.mul_sum,
          sum_containing_inverse L.toFinset y fun π x ↦
            Pr{let z ← simulateQ (permutationAnswers π) (g x)}[p z]]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        erw [← mul_assoc, card_mul_prEvent_uniformAvoiding_inverse hy hfree x]
        dsimp only
        by_cases hx : x ∈ L.map Prod.fst
        · have h0 : (containing (insert (x, y) L.toFinset)).card = 0 := by
            have := card_mul_prEvent_uniformAvoiding_inverse hy hfree x
            rw [prEvent_uniformAvoiding_eq hfree] at this
            simp only [hx, ↓reduceIte, mul_zero] at this
            exact_mod_cast this.symm
          rw [h0, Nat.cast_zero, zero_mul, Finset.card_eq_zero.mp h0, Finset.sum_empty]
        · have := ih x ((x, y) :: L) (isPartialPerm_cons hL hx hy)
          rwa [List.toFinset_cons] at this
      · have hx : (x, y) ∈ L := Common.mem_of_invLookup_eq_some hfy
        dsimp only
        rw [pure_bind, ih x L hL]
        refine Finset.sum_congr rfl fun π hπ ↦ ?_
        have : π x = y := mem_containing.mp hπ (x, y) (List.mem_toFinset.mpr hx)
        rw [← this, π.symm_apply_apply]

/-- **The lazy and the eager permutation agree.** -/
theorem lazyEagerAgree_of {β : Type} (L : Common.PermutationEdges St) (hL : Common.IsPartialPerm L)
    (D : OracleComp (PermutationOracles St) β) (p : β → Prop) :
    Pr{let z ← (simulateQ lazyPermutationOracles D).run' L}[p z] =
      Pr{let z ← presetRun L D}[p z] := by
  have h := (card_mul_prEvent_lazy p D L hL).trans (card_mul_prEvent_presetRun hL D p).symm
  exact (ENNReal.mul_right_inj (by exact_mod_cast (card_containing_pos hL).ne')
    (ENNReal.natCast_ne_top _)).mp h

end Lazy

theorem lazyEagerAgree : LazyEagerAgree :=
  fun _ _ _ _ _ L hL D p ↦ lazyEagerAgree_of L hL D p

end Recursion.Advice
