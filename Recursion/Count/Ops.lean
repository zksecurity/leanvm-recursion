/-
  Recursion.Count.Ops

  The counted arithmetic's values and steps.
-/

module

public import RecursionStatement.Count.Ops
public import Recursion.Count
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counted arithmetic: values and steps

Each combinator of `RecursionStatement/Count/Ops.lean` computes the function it counts
(`sumFin_val`, …, `pow_val`), and takes at most a step per term or cell more than its terms'
steps (`sumFin_steps_le`, …); a power by squaring at most two steps per binary digit of the
exponent (`pow_steps_le`).
-/

namespace Recursion.Counted

@[expose] public section

variable {α β : Type}

@[simp] theorem sumFin_val {R : Type} [AddCommMonoid R] (n : ℕ) (f : Fin n → Counted R) :
    (sumFin n f).val = ∑ i, (f i).val := rfl

@[simp] theorem prodFin_val {R : Type} [CommMonoid R] (n : ℕ) (f : Fin n → Counted R) :
    (prodFin n f).val = ∏ i, (f i).val := rfl

@[simp] theorem sumRange_val {R : Type} [AddCommMonoid R] (n : ℕ) (f : ℕ → Counted R) :
    (sumRange n f).val = ∑ i ∈ Finset.range n, (f i).val := rfl

@[simp] theorem prodRange_val {R : Type} [CommMonoid R] (n : ℕ) (f : ℕ → Counted R) :
    (prodRange n f).val = ∏ i ∈ Finset.range n, (f i).val := rfl

@[simp] theorem sumCube_val {R : Type} [AddCommMonoid R] (m : ℕ) (f : (Fin m → Bool) → Counted R) :
    (sumCube m f).val = ∑ u, (f u).val := rfl

theorem forallCube_val (m : ℕ) (p : (Fin m → Bool) → Counted Bool) :
    (forallCube m p).val = true ↔ ∀ u, (p u).val = true := by
  simp only [forallCube, decide_eq_true_iff]

@[simp] theorem ofFn_val (n : ℕ) (f : Fin n → Counted α) :
    (ofFn n f).val = Vector.ofFn fun i ↦ (f i).val := rfl

@[simp] theorem listOfFn_val (n : ℕ) (f : Fin n → Counted α) :
    (listOfFn n f).val = List.ofFn fun i ↦ (f i).val := rfl

@[simp] theorem flatMap_val (f : α → Counted (List β)) (l : List α) :
    (flatMap f l).val = l.flatMap fun a ↦ (f a).val := rfl

@[simp] theorem getD_val (l : List α) (i : ℕ) (d : α) : (getD l i d).val = l.getD i d := rfl

theorem getD_steps_le (l : List α) (i : ℕ) (d : α) : (getD l i d).steps ≤ l.length + 1 := by
  simp only [getD, priced_steps]; omega

theorem forallFin_val (n : ℕ) (p : Fin n → Counted Bool) :
    (forallFin n p).val = true ↔ ∀ i, (p i).val = true := by
  simp only [forallFin, all_val, List.all_eq_true, List.mem_finRange, true_implies]

/-- A sum of terms within `B` each, over `Fin n`. -/
theorem fin_sum_le {n B : ℕ} {g : Fin n → ℕ} (h : ∀ i, g i ≤ B) :
    ∑ i, (g i + 1) + 1 ≤ n * (B + 1) + 1 := by
  have : ∑ i, (g i + 1) ≤ ∑ _i : Fin n, (B + 1) := Finset.sum_le_sum fun i _ ↦ by
    have := h i; omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

theorem sumFin_steps_le {R : Type} [AddCommMonoid R] {n B : ℕ} {f : Fin n → Counted R}
    (h : ∀ i, (f i).steps ≤ B) : (sumFin n f).steps ≤ n * (B + 1) + 1 := fin_sum_le h

theorem prodFin_steps_le {R : Type} [CommMonoid R] {n B : ℕ} {f : Fin n → Counted R}
    (h : ∀ i, (f i).steps ≤ B) : (prodFin n f).steps ≤ n * (B + 1) + 1 := fin_sum_le h

theorem prodRange_steps_le {R : Type} [CommMonoid R] {n B : ℕ} {f : ℕ → Counted R}
    (h : ∀ i < n, (f i).steps ≤ B) : (prodRange n f).steps ≤ n * (B + 1) + 1 := by
  have : ∑ i ∈ Finset.range n, ((f i).steps + 1) ≤ ∑ _i ∈ Finset.range n, (B + 1) :=
    Finset.sum_le_sum fun i hi ↦ by have := h i (Finset.mem_range.mp hi); omega
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
  show _ + 1 ≤ _
  omega

theorem cube_sum_le {m B : ℕ} {g : (Fin m → Bool) → ℕ} (h : ∀ u, g u ≤ B) :
    ∑ u, (g u + 1) + 1 ≤ 2 ^ m * (B + 1) + 1 := by
  have : ∑ u, (g u + 1) ≤ ∑ _u : Fin m → Bool, (B + 1) :=
    Finset.sum_le_sum fun u _ ↦ by have := h u; omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, smul_eq_mul] at this
  omega

theorem sumCube_steps_le {R : Type} [AddCommMonoid R] {m B : ℕ} {f : (Fin m → Bool) → Counted R}
    (h : ∀ u, (f u).steps ≤ B) : (sumCube m f).steps ≤ 2 ^ m * (B + 1) + 1 := cube_sum_le h

theorem forallCube_steps_le {m B : ℕ} {p : (Fin m → Bool) → Counted Bool}
    (h : ∀ u, (p u).steps ≤ B) : (forallCube m p).steps ≤ 2 ^ m * (B + 1) + 1 := cube_sum_le h

theorem ofFn_steps_le {n B : ℕ} {f : Fin n → Counted α} (h : ∀ i, (f i).steps ≤ B) :
    (ofFn n f).steps ≤ n * (B + 1) + 1 := fin_sum_le h

theorem listOfFn_steps_le {n B : ℕ} {f : Fin n → Counted α} (h : ∀ i, (f i).steps ≤ B) :
    (listOfFn n f).steps ≤ n * (B + 1) + 1 := fin_sum_le h

theorem sumRange_steps_le {R : Type} [AddCommMonoid R] {n B : ℕ} {f : ℕ → Counted R}
    (h : ∀ i < n, (f i).steps ≤ B) : (sumRange n f).steps ≤ n * (B + 1) + 1 := by
  have : ∑ i ∈ Finset.range n, ((f i).steps + 1) ≤ ∑ _i ∈ Finset.range n, (B + 1) :=
    Finset.sum_le_sum fun i hi ↦ by have := h i (Finset.mem_range.mp hi); omega
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
  show _ + 1 ≤ _
  omega

theorem forallFin_steps_le {n B : ℕ} {p : Fin n → Counted Bool} (h : ∀ i, (p i).steps ≤ B) :
    (forallFin n p).steps ≤ n * (B + 1) + 1 := by
  have := all_steps_le p B (List.finRange n) fun i _ ↦ h i
  rwa [List.length_finRange] at this

theorem list_sum_le {l : List α} {g : α → ℕ} {B : ℕ} (h : ∀ a ∈ l, g a ≤ B) :
    (l.map g).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h a (by simp)
    have := ih fun b hb ↦ h b (by simp [hb])
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem flatMap_steps_le {f : α → Counted (List β)} {l : List α} {B L : ℕ}
    (h : ∀ a ∈ l, (f a).steps ≤ B ∧ (f a).val.length ≤ L) :
    (flatMap f l).steps ≤ l.length * (B + L + 1) + 1 := by
  have := list_sum_le (g := fun a ↦ (f a).steps + (f a).val.length + 1) (B := B + L + 1)
    fun a ha ↦ by have := h a ha; omega
  show _ + 1 ≤ _
  omega

theorem flatMap_length_le {f : α → Counted (List β)} {l : List α} {L : ℕ}
    (h : ∀ a ∈ l, (f a).val.length ≤ L) : (flatMap f l).val.length ≤ l.length * L := by
  rw [flatMap_val, List.length_flatMap]
  exact list_sum_le h

/-! ## Powers -/

theorem pow_val {M : Type} [Monoid M] : ∀ (a : M) (e : ℕ), (pow a e).val = a ^ e
  | a, 0 => by simp [pow]
  | a, e + 1 => by
    have ih := pow_val (a * a) ((e + 1) / 2)
    simp only [pow, bind_val, step_val]
    rw [ih, ← sq, ← pow_mul]
    split
    · rename_i h
      rw [step_val]
      congr 1
      omega
    · rename_i h
      rw [step_val, ← pow_succ']
      congr 1
      omega
termination_by _ e => e
decreasing_by omega

theorem pow_steps_le {M : Type} [Monoid M] : ∀ (a : M) (e : ℕ), (pow a e).steps ≤ powPrice e
  | a, 0 => by simp [pow, powPrice]
  | a, e + 1 => by
    have ih := pow_steps_le (a * a) ((e + 1) / 2)
    have hs : ((if (e + 1) % 2 = 0 then step (pow (a * a) ((e + 1) / 2)).val
        else step (a * (pow (a * a) ((e + 1) / 2)).val)) : Counted M).steps = 1 := by
      split <;> rfl
    simp only [pow, bind_steps, step_steps, step_val, hs]
    unfold powPrice at ih ⊢
    rcases Nat.lt_or_ge (e + 1) 2 with he | he
    · obtain rfl : e = 0 := by omega
      simp only [Nat.zero_add, Nat.reduceDiv, Nat.log_one_right]
      simp only [pow, step_steps] at ih ⊢
      omega
    · rw [Nat.log_of_one_lt_of_le (by decide) he]
      omega
termination_by _ e => e
decreasing_by omega

theorem powPrice_mono {e e' : ℕ} (h : e ≤ e') : powPrice e ≤ powPrice e' := by
  unfold powPrice
  have := Nat.log_mono_right (b := 2) h
  omega

end
end Recursion.Counted

namespace Recursion.Steps

open Recursion.Counted

@[expose] public section

@[simp] theorem andC_val (a b : Counted Bool) : (Steps.andC a b).val = (a.val && b.val) := by
  cases h : a.val <;> simp [Steps.andC, h]

@[simp] theorem orC_val (a b : Counted Bool) : (Steps.orC a b).val = (a.val || b.val) := by
  cases h : a.val <;> simp [Steps.orC, h]

@[simp] theorem notC_val (a : Counted Bool) : (Steps.notC a).val = !a.val := by
  simp [Steps.notC]

theorem andC_steps_le (a b : Counted Bool) : (Steps.andC a b).steps ≤ a.steps + b.steps + 1 := by
  simp only [Steps.andC, bind_steps]; split <;> simp

theorem orC_steps_le (a b : Counted Bool) : (Steps.orC a b).steps ≤ a.steps + b.steps + 1 := by
  simp only [Steps.orC, bind_steps]; split <;> simp

theorem notC_steps_le (a : Counted Bool) : (Steps.notC a).steps ≤ a.steps + 1 := by
  simp [Steps.notC]

end
end Recursion.Steps
