/-
  Recursion.Bounded.Code

  A program's code determines the program.
-/

module

public import RecursionStatement.Salted.Program

/-!
# The program's code is injective

The code of a number (`natCode`) is self-delimiting: as many ones as binary digits, a zero, the
digits. So is every code built from it by concatenation with counts in front of lists: the code of
a function index (`indexCode`), of a value (`valueCode`), of a term (`termCode`) and of a program
(`programCode`). Each is parsed uniquely from the front (`natCode_inj`, `indexCode_inj`,
`valueCode_inj`, `termCode_inj`, `bodiesCode_inj`), and **`programCode_injective`**: two programs of
one code are equal.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Cost

@[expose] public section

/-! ## Numbers and indices -/

theorem replicate_true_inj : ∀ (k l : ℕ) (x y : List Bool),
    List.replicate k true ++ false :: x = List.replicate l true ++ false :: y → k = l ∧ x = y
  | 0, 0, x, y, h => by simpa using h
  | 0, l + 1, x, y, h => by simp [List.replicate_succ] at h
  | k + 1, 0, x, y, h => by simp [List.replicate_succ] at h
  | k + 1, l + 1, x, y, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨rfl, rfl⟩ := replicate_true_inj k l x y h
    exact ⟨rfl, rfl⟩

theorem bits_inj {n m : ℕ} (h : n.bits = m.bits) : n = m :=
  Nat.eq_of_testBit_eq fun i ↦ by rw [Nat.testBit_eq_inth, Nat.testBit_eq_inth, h]

/-- **A number's code is parsed uniquely from the front.** -/
theorem natCode_inj {n m : ℕ} {r r' : List Bool} (h : natCode n ++ r = natCode m ++ r') :
    n = m ∧ r = r' := by
  simp only [natCode, List.append_assoc, List.cons_append] at h
  obtain ⟨hk, h⟩ := replicate_true_inj _ _ _ _ h
  obtain ⟨hb, hr⟩ := List.append_inj h hk
  exact ⟨bits_inj hb, hr⟩

/-- **A function index's code is parsed uniquely from the front.** -/
theorem indexCode_inj {s f g : ℕ} {r r' : List Bool} (h : indexCode s f ++ r = indexCode s g ++ r') :
    f = g ∧ r = r' := by
  unfold indexCode at h
  split_ifs at h with h1 h2 h2
  · simp only [List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨he, hr⟩ := natCode_inj h
    exact ⟨by omega, hr⟩
  · simp at h
  · simp at h
  · simp only [List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨he, hr⟩ := natCode_inj h
    exact ⟨by omega, hr⟩

/-! ## Values -/

mutual

/-- **A value's code is parsed uniquely from the front.** -/
theorem valueCode_inj (s : ℕ) : ∀ (v w : MachineValue) (r r' : List Bool),
    valueCode s v ++ r = valueCode s w ++ r' → v = w ∧ r = r'
  | .nat n, w, r, r', h => by
    cases w <;> simp only [valueCode, List.append_assoc] at h <;>
      obtain ⟨hk, h0⟩ := natCode_inj h <;> simp at hk
    obtain ⟨rfl, rfl⟩ := natCode_inj h0
    exact ⟨rfl, rfl⟩
  | .constructor tag fs, w, r, r', h => by
    cases w <;> simp only [valueCode, List.append_assoc] at h <;>
      obtain ⟨hk, h0⟩ := natCode_inj h <;> simp at hk
    rename_i tag' fs'
    obtain ⟨rfl, h1⟩ := natCode_inj h0
    obtain ⟨hl, h2⟩ := natCode_inj h1
    obtain ⟨rfl, rfl⟩ := valuesCode_inj s fs fs' r r' hl h2
    exact ⟨rfl, rfl⟩
  | .array entries, w, r, r', h => by
    cases w <;> simp only [valueCode, List.append_assoc] at h <;>
      obtain ⟨hk, h0⟩ := natCode_inj h <;> simp at hk
    rename_i entries'
    obtain ⟨hl, h1⟩ := natCode_inj h0
    obtain ⟨he, rfl⟩ := valuesCode_inj s entries.toList entries'.toList r r' hl h1
    exact ⟨by rw [Array.toList_inj.mp he], rfl⟩
  | .closure f us, w, r, r', h => by
    cases w <;> simp only [valueCode, List.append_assoc] at h <;>
      obtain ⟨hk, h0⟩ := natCode_inj h <;> simp at hk
    rename_i f' us'
    obtain ⟨rfl, h1⟩ := indexCode_inj h0
    obtain ⟨hl, h2⟩ := natCode_inj h1
    obtain ⟨rfl, rfl⟩ := valuesCode_inj s us us' r r' hl h2
    exact ⟨rfl, rfl⟩

/-- **Values' codes of one count are parsed uniquely from the front.** -/
theorem valuesCode_inj (s : ℕ) : ∀ (vs ws : List MachineValue) (r r' : List Bool),
    vs.length = ws.length → valuesCode s vs ++ r = valuesCode s ws ++ r' → vs = ws ∧ r = r'
  | [], [], r, r', _, h => ⟨rfl, by simpa [valuesCode] using h⟩
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | v :: vs, w :: ws, r, r', hl, h => by
    simp only [valuesCode, List.append_assoc] at h
    obtain ⟨rfl, h1⟩ := valueCode_inj s v w _ _ h
    obtain ⟨rfl, rfl⟩ := valuesCode_inj s vs ws r r' (by simpa using hl) h1
    exact ⟨rfl, rfl⟩

end

/-! ## Terms -/

theorem operationIndex_injective : Function.Injective operationIndex := by
  intro o o' h
  cases o <;> cases o' <;> simp_all [operationIndex]

mutual

/-- **A term's code is parsed uniquely from the front.** -/
theorem termCode_inj (s : ℕ) : ∀ (t t' : Term) (r r' : List Bool),
    termCode s t ++ r = termCode s t' ++ r' → t = t' ∧ r = r'
  | .position i, t', r, r', h => by
    cases t' <;> simp only [termCode, List.append_assoc] at h <;>
      obtain ⟨hk, h0⟩ := natCode_inj h <;> simp at hk
    obtain ⟨rfl, rfl⟩ := natCode_inj h0
    exact ⟨rfl, rfl⟩
  | .literal v, t', r, r', h => by
    cases t' <;> simp only [termCode, List.append_assoc] at h <;>
      obtain ⟨hk, h0⟩ := natCode_inj h <;> simp at hk
    obtain ⟨rfl, rfl⟩ := valueCode_inj s _ _ _ _ h0
    exact ⟨rfl, rfl⟩
  | .primitive o ts, t', r, r', h => by
    cases t' <;> simp only [termCode, List.append_assoc] at h <;>
      obtain ⟨hk, h0⟩ := natCode_inj h <;> simp at hk
    rename_i o' ts'
    obtain ⟨ho, h1⟩ := natCode_inj h0
    obtain rfl := operationIndex_injective ho
    obtain ⟨hl, h2⟩ := natCode_inj h1
    obtain ⟨rfl, rfl⟩ := termsCode_inj s ts ts' r r' hl h2
    exact ⟨rfl, rfl⟩
  | .constructor tag ts, t', r, r', h => by
    cases t' <;> simp only [termCode, List.append_assoc] at h <;>
      obtain ⟨hk, h0⟩ := natCode_inj h <;> simp at hk
    rename_i tag' ts'
    obtain ⟨rfl, h1⟩ := natCode_inj h0
    obtain ⟨hl, h2⟩ := natCode_inj h1
    obtain ⟨rfl, rfl⟩ := termsCode_inj s ts ts' r r' hl h2
    exact ⟨rfl, rfl⟩
  | .field i t, t', r, r', h => by
    cases t' <;> simp only [termCode, List.append_assoc] at h <;>
      obtain ⟨hk, h0⟩ := natCode_inj h <;> simp at hk
    rename_i i' u
    obtain ⟨rfl, h1⟩ := natCode_inj h0
    obtain ⟨rfl, rfl⟩ := termCode_inj s t u r r' h1
    exact ⟨rfl, rfl⟩
  | .case t alts, t', r, r', h => by
    cases t' <;> simp only [termCode, List.append_assoc] at h <;>
      obtain ⟨hk, h0⟩ := natCode_inj h <;> simp at hk
    rename_i u alts'
    obtain ⟨rfl, h1⟩ := termCode_inj s t u _ _ h0
    obtain ⟨hl, h2⟩ := natCode_inj h1
    obtain ⟨rfl, rfl⟩ := termsCode_inj s alts alts' r r' hl h2
    exact ⟨rfl, rfl⟩
  | .letIn t b, t', r, r', h => by
    cases t' <;> simp only [termCode, List.append_assoc] at h <;>
      obtain ⟨hk, h0⟩ := natCode_inj h <;> simp at hk
    rename_i u b'
    obtain ⟨rfl, h1⟩ := termCode_inj s t u _ _ h0
    obtain ⟨rfl, rfl⟩ := termCode_inj s b b' r r' h1
    exact ⟨rfl, rfl⟩
  | .call f ts, t', r, r', h => by
    cases t' <;> simp only [termCode, List.append_assoc] at h <;>
      obtain ⟨hk, h0⟩ := natCode_inj h <;> simp at hk
    rename_i f' ts'
    obtain ⟨rfl, h1⟩ := indexCode_inj h0
    obtain ⟨hl, h2⟩ := natCode_inj h1
    obtain ⟨rfl, rfl⟩ := termsCode_inj s ts ts' r r' hl h2
    exact ⟨rfl, rfl⟩
  | .closure f ts, t', r, r', h => by
    cases t' <;> simp only [termCode, List.append_assoc] at h <;>
      obtain ⟨hk, h0⟩ := natCode_inj h <;> simp at hk
    rename_i f' ts'
    obtain ⟨rfl, h1⟩ := indexCode_inj h0
    obtain ⟨hl, h2⟩ := natCode_inj h1
    obtain ⟨rfl, rfl⟩ := termsCode_inj s ts ts' r r' hl h2
    exact ⟨rfl, rfl⟩
  | .applyClosure t ts, t', r, r', h => by
    cases t' <;> simp only [termCode, List.append_assoc] at h <;>
      obtain ⟨hk, h0⟩ := natCode_inj h <;> simp at hk
    rename_i u ts'
    obtain ⟨rfl, h1⟩ := termCode_inj s t u _ _ h0
    obtain ⟨hl, h2⟩ := natCode_inj h1
    obtain ⟨rfl, rfl⟩ := termsCode_inj s ts ts' r r' hl h2
    exact ⟨rfl, rfl⟩

/-- **Terms' codes of one count are parsed uniquely from the front.** -/
theorem termsCode_inj (s : ℕ) : ∀ (ts ts' : List Term) (r r' : List Bool),
    ts.length = ts'.length → termsCode s ts ++ r = termsCode s ts' ++ r' → ts = ts' ∧ r = r'
  | [], [], r, r', _, h => ⟨rfl, by simpa [termsCode] using h⟩
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | t :: ts, t' :: ts', r, r', hl, h => by
    simp only [termsCode, List.append_assoc] at h
    obtain ⟨rfl, h1⟩ := termCode_inj s t t' _ _ h
    obtain ⟨rfl, rfl⟩ := termsCode_inj s ts ts' r r' (by simpa using hl) h1
    exact ⟨rfl, rfl⟩

end

/-! ## Programs -/

/-- **Bodies' codes of one count are parsed uniquely from the front.** -/
theorem bodiesCode_inj : ∀ (start : ℕ) (ts ts' : List Term) (r r' : List Bool),
    ts.length = ts'.length → bodiesCode start ts ++ r = bodiesCode start ts' ++ r' →
      ts = ts' ∧ r = r'
  | _, [], [], r, r', _, h => ⟨rfl, by simpa [bodiesCode] using h⟩
  | _, [], _ :: _, _, _, hl, _ => by simp at hl
  | _, _ :: _, [], _, _, hl, _ => by simp at hl
  | start, t :: ts, t' :: ts', r, r', hl, h => by
    simp only [bodiesCode, List.append_assoc] at h
    obtain ⟨rfl, h1⟩ := termCode_inj start t t' _ _ h
    obtain ⟨rfl, rfl⟩ := bodiesCode_inj (start + 1) ts ts' r r' (by simpa using hl) h1
    exact ⟨rfl, rfl⟩

/-- **Two programs of one code are equal.** -/
theorem programCode_injective : Function.Injective programCode := by
  intro P Q h
  have h' : natCode P.toList.length ++ (bodiesCode 0 P.toList ++ []) =
      natCode Q.toList.length ++ (bodiesCode 0 Q.toList ++ []) := by
    simpa only [List.append_nil, programCode] using h
  obtain ⟨hl, h⟩ := natCode_inj h'
  obtain ⟨he, -⟩ := bodiesCode_inj 0 _ _ _ _ hl h
  exact Array.toList_inj.mp he

end
end Recursion.Salted
