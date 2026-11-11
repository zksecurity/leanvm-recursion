/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.HashWholeSpec
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Hash64

/-! Byte-counted short hashes check every source word, literal zero suffix and actual padding cell. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.HashTail
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A byte-counted eight-word hash retains its exact source count and every input and output equality. -/
structure Certificate where
  /-- The number of complete message cells selected by the source byte count. -/
  count : Fin 9
  /-- Every original source cell, including its literal-zero suffix, is checked. -/
  words : Fin 8 → EqualityProof
  /-- The source byte count equals sixteen times the selected word count. -/
  length : EqualityProof
  /-- Every actual fixed precompile cell retains its exact padding value. -/
  padding : Fin 13 → EqualityProof
  /-- Every visible output retains its original physical address. -/
  output : Nat → EqualityProof

/-- The original source cells beyond the selected byte count must be literal zeros. -/
def sourceTerm (count : Fin 9) (inputs : Fin 13 → Term) (i : Fin 8) : Term :=
  if i.val < count.val then inputs ⟨i.val, by omega⟩ else .constant 0

/-- Count and source expressions are checked independently of all compiler metadata. -/
def check (ast : Ast) (map : FrameMap) (premises : List Equation) (a b out extra length : Expr)
    (om : Fin 4 → K) (tail b8 cap output : K) (certificate : Certificate) : Option Nat := do
  let inputs := Duplex.inputTerms om tail b8 cap
  guard (SourceWords.check ast map premises a 2 (fun i => sourceTerm certificate.count inputs ⟨i.val, by omega⟩)
    (fun i => certificate.words ⟨i.val, by omega⟩))
  guard (SourceWords.check ast map premises b 2 (fun i => sourceTerm certificate.count inputs ⟨2 + i.val, by omega⟩)
    (fun i => certificate.words ⟨2 + i.val, by omega⟩))
  guard (SourceWords.check ast map premises extra 4 (fun i => sourceTerm certificate.count inputs ⟨4 + i.val, by omega⟩)
    (fun i => certificate.words ⟨4 + i.val, by omega⟩))
  let lengthTerm ← SourceWords.scalar ast map length
  guard (checkTermEq premises lengthTerm (.constant (literal (16 * certificate.count.val))) certificate.length)
  guard ((List.finRange 13).all fun i => i.val < certificate.count.val || checkTermEq premises
    (inputs i) (.constant (HashWholeSpec.fixed ⟨certificate.count.val, by have := certificate.count.isLt; omega⟩ i)) (certificate.padding i))
  let outputSize ← SourceWords.size ast map out
  guard (outputSize = 2 ∨ outputSize = 13)
  let actualSize ← SourceSuffix.check ast map premises out outputSize
    (fun i => .local (output * gpow i.val)) (fun i => certificate.output i.val)
  guard (actualSize = outputSize)
  pure outputSize

/-- The finite count is exactly reconstructed by the source's ordinary scalar byte-count decoder. -/
theorem byteCount_literal (n : Fin 9) :
    byteCount (some (.scalar (literal (16 * n.val)))) 128 = some (16 * n.val) := by
  fin_cases n <;> decide

/-- Accepted count-aware hashes reconstruct the identical source call and full precompile permutation. -/
theorem sound (ast : Ast) (map : FrameMap) (premises : List Equation) (a b out extra length : Expr)
    (om : Fin 4 → K) (tail b8 cap output : K) (certificate : Certificate) (outputSize : Nat)
    (checked : check ast map premises a b out extra length om tail b8 cap output certificate = some outputSize)
    (read : K → Option E) (pc fp : K) (env : Env) (represented : map.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (next : Regs K)
    (executed : executeWith read ⟨pc, fp⟩ (.keccak om tail b8 cap output false false) = some next) :
    ∃ values, Args ast read env [a, b, out, .call "__kw_tail" [extra], .call "__kw_len" [length]] values ∧ KeccakCall read "keccak" values := by
  unfold check at checked
  obtain ⟨leftChecked, tailCheck⟩ := guard_some checked
  obtain ⟨rightChecked, tailCheck⟩ := guard_some tailCheck
  obtain ⟨extraChecked, tailCheck⟩ := guard_some tailCheck
  obtain ⟨lengthTerm, lengthEncoded, tailCheck⟩ := Option.bind_eq_some_iff.mp tailCheck
  obtain ⟨lengthChecked, tailCheck⟩ := guard_some tailCheck
  obtain ⟨paddingChecked, tailCheck⟩ := guard_some tailCheck
  obtain ⟨n, _, tailCheck⟩ := Option.bind_eq_some_iff.mp tailCheck
  obtain ⟨outWidth, tailCheck⟩ := guard_some tailCheck
  obtain ⟨actualSize, outChecked, tailCheck⟩ := Option.bind_eq_some_iff.mp tailCheck
  obtain ⟨sameSize, same⟩ := guard_some tailCheck
  cases same
  subst actualSize
  obtain ⟨inputs, outputs, inputReads, outputReads, relation, _⟩ :=
    KeccakFacts.instruction_sound read ⟨pc, fp⟩ next om tail b8 cap output false false executed
  let count : Fin 9 := ⟨certificate.count.val, by have := certificate.count.isLt; omega⟩
  let cells := HashWholeSpec.message (8 : Fin 9) count inputs
  have sourceReads : ∀ i : Fin 8, (sourceTerm certificate.count (Duplex.inputTerms om tail b8 cap) i).eval read fp = some (cells i) := by
    intro i
    simp only [sourceTerm, cells, HashWholeSpec.message, count]
    split
    · exact inputReads _
    · rfl
  obtain ⟨leftValue, leftEval, leftWords⟩ := SourceWords.sound ast map premises a 2 _ _ leftChecked read fp env represented valid
    (fun i => cells ⟨i.val, by omega⟩) (fun i => sourceReads ⟨i.val, by omega⟩)
  obtain ⟨rightValue, rightEval, rightWords⟩ := SourceWords.sound ast map premises b 2 _ _ rightChecked read fp env represented valid
    (fun i => cells ⟨2 + i.val, by omega⟩) (fun i => sourceReads ⟨2 + i.val, by omega⟩)
  obtain ⟨extraValue, extraEval, extraWords⟩ := SourceWords.sound ast map premises extra 4 _ _ extraChecked read fp env represented valid
    (fun i => cells ⟨4 + i.val, by omega⟩) (fun i => sourceReads ⟨4 + i.val, by omega⟩)
  obtain ⟨len, lenRead, lenLiteral⟩ := checkTermEq_sound premises _ _ certificate.length read fp valid lengthChecked
  have lenSame : len = literal (16 * certificate.count.val) := Option.some.inj lenLiteral.symm
  subst len
  have lengthEval := SourceWords.scalar_sound ast map length lengthTerm lengthEncoded read fp env represented _ lenRead
  have padding : ∀ i : Fin 13, count.val ≤ i.val → inputs i = HashWholeSpec.fixed count i := by
    intro i bound
    have accepted := List.all_eq_true.mp paddingChecked i (List.mem_finRange i)
    simp only [show ¬i.val < certificate.count.val by exact Nat.not_lt.mpr bound, decide_false, Bool.false_or] at accepted
    obtain ⟨x, hx, hp⟩ := checkTermEq_sound premises _ _ (certificate.padding i) read fp valid accepted
    exact (Option.some.inj (hx.symm.trans (inputReads i))) ▸ (Option.some.inj hp.symm)
  obtain ⟨outValue, outEval, outShape, _, outReads⟩ := SourceSuffix.sound ast map premises out outputSize _ _ _ outChecked
    read fp env represented valid (fun i => outputs ⟨i.val, by omega⟩) (fun i => outputReads ⟨i.val, by omega⟩)
  have sourceOutput : Output read outValue outputs := Duplex.output_sound read outValue outputSize outputs outWidth outShape (by
    simpa only [Nat.sub_self, Nat.zero_add] using outReads)
  let lv := literal (16 * certificate.count.val)
  have lengthKeyword : Eval ast read env (.call "__kw_len" [length]) (.keyword "len" (.scalar lv)) := by
    have keyName : ("__kw_len".drop 5).toString = "len" := by
      rw [String.Slice.toString_eq]
      apply String.ext
      rw [String.toList_copy_drop]
      rfl
    simpa only [keyName] using (Eval.keyword (name := "__kw_len") (by decide) lengthEval)
  have extraKeyword : Eval ast read env (.call "__kw_tail" [extra]) (.keyword "tail" extraValue) := by
    have keyName : ("__kw_tail".drop 5).toString = "tail" := by
      rw [String.Slice.toString_eq]
      apply String.ext
      rw [String.toList_copy_drop]
      rfl
    simpa only [keyName] using (Eval.keyword (name := "__kw_tail") (by decide) extraEval)
  refine ⟨[leftValue, rightValue, outValue, .keyword "tail" extraValue, .keyword "len" (.scalar lv)],
    .cons leftEval (.cons rightEval (.cons outEval (.cons extraKeyword (.cons lengthKeyword .nil)))), ?_⟩
  simp only [KeccakCall, ↓reduceIte]
  refine ⟨leftValue, rightValue, outValue, [.keyword "tail" extraValue, .keyword "len" (.scalar lv)], _, _, some extraValue, some (.scalar lv), none,
    rfl, leftWords, by simp only [List.length_ofFn], rightWords, by simp only [List.length_ofFn],
    rfl, rfl, rfl, _, ⟨extraWords, by simp only [List.length_ofFn]⟩, ?_, 16 * certificate.count.val, ?_, ?_⟩
  · intro x member
    have allCells : List.ofFn (fun i : Fin 2 => cells ⟨i.val, by omega⟩) ++
        List.ofFn (fun i : Fin 2 => cells ⟨2 + i.val, by omega⟩) ++ List.ofFn (fun i : Fin 4 => cells ⟨4 + i.val, by omega⟩) = List.ofFn cells := by
      simp only [List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append]
      rfl
    rw [allCells] at member
    exact HashWholeSpec.canonical 8 count inputs relation.1 x member
  · exact byteCount_literal certificate.count
  · change Output read outValue (sponge _ (some (16 * count.val)) (fun _ => 0))
    have allCells : List.ofFn (fun i : Fin 2 => cells ⟨i.val, by omega⟩) ++
        List.ofFn (fun i : Fin 2 => cells ⟨2 + i.val, by omega⟩) ++ List.ofFn (fun i : Fin 4 => cells ⟨4 + i.val, by omega⟩) = List.ofFn cells := by
      simp only [List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append]
      rfl
    rw [allCells, HashWholeSpec.sponge_eq 8 count (by have := certificate.count.isLt; exact Nat.le_of_lt_succ this) inputs padding,
      ← funext relation.2]
    exact sourceOutput

end LeanVmSecurity.Recursion.Translation.Dsl.HashTail
