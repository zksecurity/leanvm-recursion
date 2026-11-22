/-
  Recursion.Salted.BitLength

  Codes of shifted and appended bodies, and the binary digits of a sum.
-/

module

public import Recursion.Salted.Shift
public import Mathlib.Data.Nat.Size

/-!
# Codes of shifted bodies

A function index is coded as its distance from the function that holds it, so a shifted body at the
shifted index has the code of the body (`termCode_shift`, `bodiesCode_shift`); the code of appended
bodies is the codes one after the other (`bodiesCode_append`). A number `n` has a code of
`2 · |bits n| + 1` bits (`natCode_length`), and a sum has at most the binary digits of its terms
together (`bits_length_add_le`).
-/

namespace Recursion.Salted

open LeanVM LeanVM.Cost

@[expose] public section

/-! ## Codes under a shift -/

theorem indexCode_shift (self f k : ℕ) : indexCode (self + k) (f + k) = indexCode self f := by
  unfold indexCode
  by_cases h : self ≤ f
  · rw [ite_eq_left h, ite_eq_left (show self + k ≤ f + k by omega),
      show f + k - (self + k) = f - self by omega]
  · rw [ite_eq_right h, ite_eq_right (show ¬ self + k ≤ f + k by omega),
      show self + k - (f + k) = self - f by omega]

theorem length_shiftList (k : ℕ) (vs : List MachineValue) :
    (MachineValue.shiftList k vs).length = vs.length := by
  rw [shiftList_eq_map, List.length_map]

theorem length_termShiftList (k : ℕ) (ts : List Term) :
    (Term.shiftList k ts).length = ts.length := by
  rw [termShiftList_eq_map, List.length_map]

mutual

theorem valueCode_shift (self k : ℕ) :
    ∀ v : MachineValue, valueCode (self + k) (MachineValue.shift k v) = valueCode self v
  | .nat n => by simp only [MachineValue.shift, valueCode]
  | .constructor tag fields => by
    simp only [MachineValue.shift, valueCode, valuesCode_shift self k fields, length_shiftList]
  | .array entries => by
    simp only [MachineValue.shift, valueCode, valuesCode_shift self k entries.toList, length_shiftList]
  | .closure f captured => by
    simp only [MachineValue.shift, valueCode, valuesCode_shift self k captured, length_shiftList,
      indexCode_shift]

theorem valuesCode_shift (self k : ℕ) :
    ∀ vs : List MachineValue,
      valuesCode (self + k) (MachineValue.shiftList k vs) = valuesCode self vs
  | [] => rfl
  | v :: vs => by
    simp only [MachineValue.shiftList, valuesCode, valueCode_shift self k v,
      valuesCode_shift self k vs]

end

mutual

theorem termCode_shift (self k : ℕ) :
    ∀ t : Term, termCode (self + k) (Term.shift k t) = termCode self t
  | .position i => by simp only [Term.shift, termCode]
  | .literal v => by simp only [Term.shift, termCode, valueCode_shift]
  | .primitive o ts => by
    simp only [Term.shift, termCode, termsCode_shift self k ts, length_termShiftList]
  | .constructor tag ts => by
    simp only [Term.shift, termCode, termsCode_shift self k ts, length_termShiftList]
  | .field i t => by simp only [Term.shift, termCode, termCode_shift self k t]
  | .case t alts => by
    simp only [Term.shift, termCode, termCode_shift self k t, termsCode_shift self k alts, length_termShiftList]
  | .letIn t b => by simp only [Term.shift, termCode, termCode_shift self k t, termCode_shift self k b]
  | .call f ts => by
    simp only [Term.shift, termCode, termsCode_shift self k ts, length_termShiftList,
      indexCode_shift]
  | .closure f ts => by
    simp only [Term.shift, termCode, termsCode_shift self k ts, length_termShiftList,
      indexCode_shift]
  | .applyClosure t ts => by
    simp only [Term.shift, termCode, termCode_shift self k t, termsCode_shift self k ts, length_termShiftList]

theorem termsCode_shift (self k : ℕ) :
    ∀ ts : List Term, termsCode (self + k) (Term.shiftList k ts) = termsCode self ts
  | [] => rfl
  | t :: ts => by
    simp only [Term.shiftList, termsCode, termCode_shift self k t, termsCode_shift self k ts]

end

/-- **Shifted bodies at shifted indices have the code of the bodies.** -/
theorem bodiesCode_shift (k : ℕ) :
    ∀ (start : ℕ) (ts : List Term),
      bodiesCode (start + k) (ts.map (Term.shift k)) = bodiesCode start ts
  | _, [] => rfl
  | start, t :: ts => by
    rw [List.map_cons, bodiesCode, bodiesCode, termCode_shift,
      show start + k + 1 = start + 1 + k by omega, bodiesCode_shift k (start + 1) ts]

theorem bodiesCode_append :
    ∀ (start : ℕ) (xs ys : List Term),
      bodiesCode start (xs ++ ys) = bodiesCode start xs ++ bodiesCode (start + xs.length) ys
  | start, [], ys => by simp [bodiesCode]
  | start, x :: xs, ys => by
    rw [List.cons_append, bodiesCode, bodiesCode, bodiesCode_append (start + 1) xs ys,
      List.append_assoc, List.length_cons, show start + 1 + xs.length = start + (xs.length + 1) by
        omega]

theorem toList_shift (k : ℕ) (P : MachineProgram) :
    (P.shift k).toList = P.toList.map (Term.shift k) := by
  simp [MachineProgram.shift]

/-! ## The bound -/

theorem natCode_length (n : ℕ) : (natCode n).length = 2 * n.bits.length + 1 := by
  simp only [natCode, List.length_append, List.length_replicate, List.length_cons]
  omega

/-- **The binary digits of a sum** are at most those of its terms together. -/
theorem bits_length_add_le (a b : ℕ) : (a + b).bits.length ≤ a.bits.length + b.bits.length := by
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have hsa : 1 ≤ a.size := Nat.size_pos.mpr ha
  have hsb : 1 ≤ b.size := Nat.size_pos.mpr hb
  refine Nat.size_le.mpr ?_
  have h1 : a < 2 ^ a.size := Nat.lt_size_self a
  have h2 : b < 2 ^ b.size := Nat.lt_size_self b
  have h3 : 2 ^ a.size + 2 ^ b.size ≤ 2 ^ (a.size + b.size) := by
    rw [pow_add]
    have e1 : 2 ≤ 2 ^ a.size := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ a.size := Nat.pow_le_pow_right (by norm_num) hsa
    have e2 : 2 ≤ 2 ^ b.size := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ b.size := Nat.pow_le_pow_right (by norm_num) hsb
    nlinarith
  omega

end
end Recursion.Salted
