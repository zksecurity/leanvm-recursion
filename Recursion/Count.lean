/-
  Recursion.Count

  The counting model's values and steps.
-/

module

public import RecursionStatement.Count

/-!
# Counted computations

The value and the steps of every counted computation of `RecursionStatement/Count.lean`: the
writer monad's (`bind_val`, `bind_steps`), and the list operations', whose values are the list
functions' (`all_val`, `any_val`, `find?_val`, `map_val`, `filter_val`, `foldl_val`) and whose
steps are at most a step per cell and the predicate's steps at it (`all_steps_le`, …).
-/

namespace Recursion.Counted

@[expose] public section

variable {α β : Type}

@[simp] theorem pure_val (a : α) : (pure a : Counted α).val = a := rfl
@[simp] theorem pure_steps (a : α) : (pure a : Counted α).steps = 0 := rfl
@[simp] theorem bind_val (x : Counted α) (f : α → Counted β) : (x >>= f).val = (f x.val).val :=
  rfl
@[simp] theorem bind_steps (x : Counted α) (f : α → Counted β) :
    (x >>= f).steps = x.steps + (f x.val).steps := rfl
@[simp] theorem step_val (a : α) : (step a).val = a := rfl
@[simp] theorem step_steps (a : α) : (step a).steps = 1 := rfl
@[simp] theorem priced_val (n : ℕ) (a : α) : (priced n a).val = a := rfl
@[simp] theorem priced_steps (n : ℕ) (a : α) : (priced n a).steps = n := rfl
@[simp] theorem tick_steps (n : ℕ) : (tick n).steps = n := rfl
@[simp] theorem range_val (n : ℕ) : (range n).val = List.range n := rfl
@[simp] theorem range_steps (n : ℕ) : (range n).steps = n + 1 := rfl
@[simp] theorem take_val (n : ℕ) (l : List α) : (take n l).val = l.take n := rfl
@[simp] theorem take_steps (n : ℕ) (l : List α) : (take n l).steps = min n l.length + 1 := rfl
@[simp] theorem drop_val (n : ℕ) (l : List α) : (drop n l).val = l.drop n := rfl
@[simp] theorem drop_steps (n : ℕ) (l : List α) : (drop n l).steps = min n l.length + 1 := rfl
@[simp] theorem append_val (l₁ l₂ : List α) : (append l₁ l₂).val = l₁ ++ l₂ := rfl
@[simp] theorem append_steps (l₁ l₂ : List α) : (append l₁ l₂).steps = l₁.length + 1 := rfl
@[simp] theorem length_val (l : List α) : (length l).val = l.length := rfl
@[simp] theorem getLast?_val (l : List α) : (getLast? l).val = l.getLast? := rfl
@[simp] theorem getLast?_steps (l : List α) : (getLast? l).steps = l.length + 1 := rfl

theorem ite_val {c : Prop} [Decidable c] (x y : Counted α) :
    (if c then x else y).val = if c then x.val else y.val := by
  split <;> rfl

theorem ite_steps {c : Prop} [Decidable c] (x y : Counted α) :
    (if c then x else y).steps = if c then x.steps else y.steps := by
  split <;> rfl

/-! ## Values -/

@[simp] theorem all_val (p : α → Counted Bool) :
    ∀ l : List α, (all l p).val = l.all fun a ↦ (p a).val
  | [] => rfl
  | a :: l => by
    simp only [all, bind_val, List.all_cons]
    cases (p a).val <;> simp [all_val p l]

@[simp] theorem any_val (p : α → Counted Bool) :
    ∀ l : List α, (any l p).val = l.any fun a ↦ (p a).val
  | [] => rfl
  | a :: l => by
    simp only [any, bind_val, List.any_cons]
    cases (p a).val <;> simp [any_val p l]

@[simp] theorem find?_val (p : α → Counted Bool) :
    ∀ l : List α, (find? l p).val = l.find? fun a ↦ (p a).val
  | [] => rfl
  | a :: l => by
    simp only [find?, bind_val]
    rw [List.find?_cons]
    cases (p a).val <;> simp [find?_val p l]

@[simp] theorem map_val (f : α → Counted β) :
    ∀ l : List α, (map f l).val = l.map fun a ↦ (f a).val
  | [] => rfl
  | a :: l => by simp [map, map_val f l]

@[simp] theorem filter_val (p : α → Counted Bool) :
    ∀ l : List α, (filter p l).val = l.filter fun a ↦ (p a).val
  | [] => rfl
  | a :: l => by
    simp only [filter, bind_val, step_val, List.filter_cons, filter_val p l]

@[simp] theorem foldl_val (f : β → α → Counted β) :
    ∀ (b : β) (l : List α), (foldl f b l).val = l.foldl (fun b a ↦ (f b a).val) b
  | b, [] => rfl
  | b, a :: l => by simp [foldl, foldl_val f _ l]

/-! ## Steps -/

theorem all_steps_le (p : α → Counted Bool) (B : ℕ) :
    ∀ l : List α, (∀ a ∈ l, (p a).steps ≤ B) → (all l p).steps ≤ l.length * (B + 1) + 1
  | [], _ => by simp [all]
  | a :: l, h => by
    have ha := h a (by simp)
    have ih := all_steps_le p B l fun b hb ↦ h b (by simp [hb])
    simp only [all, bind_steps, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]
    cases (p a).val <;> simp only [Bool.false_eq_true, ↓reduceIte, step_steps, bind_steps,
      tick_steps] <;> omega

theorem any_steps_le (p : α → Counted Bool) (B : ℕ) :
    ∀ l : List α, (∀ a ∈ l, (p a).steps ≤ B) → (any l p).steps ≤ l.length * (B + 1) + 1
  | [], _ => by simp [any]
  | a :: l, h => by
    have ha := h a (by simp)
    have ih := any_steps_le p B l fun b hb ↦ h b (by simp [hb])
    simp only [any, bind_steps, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]
    cases (p a).val <;> simp only [Bool.false_eq_true, ↓reduceIte, step_steps, bind_steps,
      tick_steps] <;> omega

theorem find?_steps_le (p : α → Counted Bool) (B : ℕ) :
    ∀ l : List α, (∀ a ∈ l, (p a).steps ≤ B) → (find? l p).steps ≤ l.length * (B + 1) + 1
  | [], _ => by simp [find?]
  | a :: l, h => by
    have ha := h a (by simp)
    have ih := find?_steps_le p B l fun b hb ↦ h b (by simp [hb])
    simp only [find?, bind_steps, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]
    cases (p a).val <;> simp only [Bool.false_eq_true, ↓reduceIte, step_steps, bind_steps,
      tick_steps] <;> omega

theorem any_steps_le_sum (p : α → Counted Bool) :
    ∀ l : List α, (any l p).steps ≤ (l.map fun a ↦ (p a).steps + 1).sum + 1
  | [] => by simp [any]
  | a :: l => by
    have ih := any_steps_le_sum p l
    simp only [any, bind_steps, List.map_cons, List.sum_cons]
    cases (p a).val <;> simp only [Bool.false_eq_true, ↓reduceIte, step_steps, bind_steps,
      tick_steps] <;> omega

theorem filter_steps_le (p : α → Counted Bool) (B : ℕ) :
    ∀ l : List α, (∀ a ∈ l, (p a).steps ≤ B) → (filter p l).steps ≤ l.length * (B + 1) + 1
  | [], _ => by simp [filter]
  | a :: l, h => by
    have ha := h a (by simp)
    have ih := filter_steps_le p B l fun b hb ↦ h b (by simp [hb])
    simp only [filter, bind_steps, step_steps, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem map_steps_le (f : α → Counted β) (B : ℕ) :
    ∀ l : List α, (∀ a ∈ l, (f a).steps ≤ B) → (map f l).steps ≤ l.length * (B + 1) + 1
  | [], _ => by simp [map]
  | a :: l, h => by
    have ha := h a (by simp)
    have ih := map_steps_le f B l fun b hb ↦ h b (by simp [hb])
    simp only [map, bind_steps, step_steps, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem length_filter_val_le (p : α → Counted Bool) (l : List α) :
    (filter p l).val.length ≤ l.length := by
  rw [filter_val]; exact List.length_filter_le _ _

end
end Recursion.Counted
