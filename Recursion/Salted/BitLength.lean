/-
  Recursion.Salted.BitLength

  The reduction program's bit length is at most the adversary's and the bits the reduction adds.
-/

module

public import Recursion.Salted.Shift
public import Mathlib.Data.Nat.Size

/-!
# The reduction program's bit length

A function index is coded as its distance from the function that holds it, so a shifted body at the
shifted index has the code of the body (`termCode_shift`, `bodiesCode_shift`). The reduction
program's code is the code of the count of its functions, the entry's code, then the codes of the
records writer's, the extractor's and the adversary's bodies, each as in its own program
(`programCode_reductionProgram`). The count `8 + |T| + |A|` has at most the binary digits of
`8 + |T|` and of `|A|` together (`bits_length_add_le`), which gives
**`bitLength_reductionProgram_le`**: `ℓ(B) ≤ ℓ(A) + reductionBits T depth`.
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

/-! ## The reduction program's code -/

/-- **The reduction program's code**: the count of its functions, the entry's code, then the codes
of the writer's, the extractor's and the adversary's bodies, each as in its own program. -/
theorem programCode_reductionProgram (A T : MachineProgram) (depth : ℕ) :
    let writerIndex := 1
    let extractorIndex := writerIndex + recordsWriter.toList.length
    let adversaryIndex := extractorIndex + T.toList.length
    programCode (reductionProgram A T depth) =
      natCode (adversaryIndex + A.toList.length) ++
        termCode 0 (reductionEntry depth writerIndex extractorIndex adversaryIndex) ++
        bodiesCode 0 recordsWriter.toList ++ bodiesCode 0 T.toList ++ bodiesCode 0 A.toList := by
  intro writerIndex extractorIndex adversaryIndex
  have hB : (reductionProgram A T depth).toList =
      [reductionEntry depth writerIndex extractorIndex adversaryIndex] ++
        recordsWriter.toList.map (Term.shift writerIndex) ++
        T.toList.map (Term.shift extractorIndex) ++ A.toList.map (Term.shift adversaryIndex) := by
    simp only [reductionProgram, Array.toList_append, toList_shift, List.cons_append,
      List.nil_append]
    rfl
  have hlen : (reductionProgram A T depth).toList.length = adversaryIndex + A.toList.length := by
    rw [hB]
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega
  rw [programCode, hlen, hB, bodiesCode_append, bodiesCode_append, bodiesCode_append]
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
  rw [show (0 + (0 + 1) : ℕ) = 0 + writerIndex from rfl, bodiesCode_shift,
    show 0 + (0 + 1 + recordsWriter.toList.length) = 0 + extractorIndex by rfl, bodiesCode_shift,
    show 0 + (0 + 1 + recordsWriter.toList.length + T.toList.length) = 0 + adversaryIndex by rfl,
    bodiesCode_shift]
  simp only [bodiesCode, List.append_assoc, List.nil_append]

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

/-- **The reduction program's bit length** is at most the adversary's and the bits the reduction
adds to it. -/
theorem bitLength_reductionProgram_le (A T : MachineProgram) (depth : ℕ) :
    (reductionProgram A T depth).bitLength ≤ A.bitLength + reductionBits T depth := by
  unfold MachineProgram.bitLength reductionBits
  rw [programCode_reductionProgram]
  simp only [programCode, List.length_append, natCode_length]
  have := bits_length_add_le (1 + recordsWriter.toList.length + T.toList.length) A.toList.length
  have hT : (bodiesCode 0 T.toList).length ≤ T.bitLength := by
    simp [MachineProgram.bitLength, programCode]
  have hW : (bodiesCode 0 recordsWriter.toList).length ≤ recordsWriter.bitLength := by
    simp [MachineProgram.bitLength, programCode]
  omega

end
end Recursion.Salted
