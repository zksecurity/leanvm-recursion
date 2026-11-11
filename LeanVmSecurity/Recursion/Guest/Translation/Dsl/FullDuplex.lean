/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FullRate

/-! Full-rate duplex certificates retain every source input and the exact visible output. -/

set_option autoImplicit false
set_option maxHeartbeats 200000
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.FullDuplex
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Every explicit input, capacity word, omitted tail and visible output has its own equality derivation. -/
structure Certificate where
  /-- The first two source words retain their original expression. -/
  left : Fin 2 → EqualityProof
  /-- The second two source words retain their original expression. -/
  right : Fin 2 → EqualityProof
  /-- Only the five trailing capacity words are accessed. -/
  capacity : Fin 5 → EqualityProof
  /-- Every explicit tail word retains its exact source expression. -/
  tail : Fin 4 → EqualityProof
  /-- Each visible output uses the actual precompile output run. -/
  output : Nat → EqualityProof

/-- Full-rate input terms use the same exact instruction operand addressing. -/
abbrev inputTerms := Duplex.inputTerms

/-- Check a full-rate source duplex against exact actual input and output locations. -/
def check (ast : Ast) (map : FrameMap) (premises : List Equation) (a b tailExpression out capacity : Expr)
    (om : Fin 4 → K) (tail b8 cap output : K) (certificate : Certificate) : Option (Nat × Nat) := do
  let inputs := inputTerms om tail b8 cap
  guard (SourceWords.check ast map premises a 2 (fun i => inputs ⟨i.val, by omega⟩) certificate.left)
  guard (SourceWords.check ast map premises b 2 (fun i => inputs ⟨2 + i.val, by omega⟩) certificate.right)
  let capacitySize ← SourceSuffix.check ast map premises capacity 5
    (fun i => inputs ⟨8 + i.val, by omega⟩) certificate.capacity
  guard (capacitySize = 5 ∨ capacitySize = 13)
  guard (SourceWords.check ast map premises tailExpression 4 (fun i => inputs ⟨4 + i.val, by omega⟩) certificate.tail)
  let outputSize ← SourceWords.size ast map out
  guard (outputSize = 2 ∨ outputSize = 13)
  let actualOutputSize ← SourceSuffix.check ast map premises out outputSize
    (fun i => .local (output * gpow i.val)) (fun i => certificate.output i.val)
  guard (actualOutputSize = outputSize)
  pure (capacitySize, outputSize)

/-- Accepted full-rate duplex checking reconstructs the original source operands from the actual full permutation. -/
theorem sound (ast : Ast) (map : FrameMap) (premises : List Equation) (a b tailExpression out capacity : Expr)
    (om : Fin 4 → K) (tail b8 cap output : K) (certificate : Certificate) (capacitySize outputSize : Nat)
    (checked : check ast map premises a b tailExpression out capacity om tail b8 cap output certificate = some (capacitySize, outputSize))
    (read : K → Option E) (pc fp : K) (env : Env) (represented : map.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (next : Regs K)
    (executed : executeWith read ⟨pc, fp⟩ (.keccak om tail b8 cap output false false) = some next) :
    ∃ values, Args ast read env [a, b, out, .call "__kw_tail" [tailExpression], .call "__kw_cap" [capacity]] values ∧
      KeccakCall read "keccak" values := by
  unfold check at checked
  obtain ⟨leftChecked, tailCheck⟩ := guard_some checked
  obtain ⟨rightChecked, tailCheck⟩ := guard_some tailCheck
  obtain ⟨capSize, capChecked, tailCheck⟩ := Option.bind_eq_some_iff.mp tailCheck
  obtain ⟨capWidth, tailCheck⟩ := guard_some tailCheck
  obtain ⟨tailChecked, tailCheck⟩ := guard_some tailCheck
  obtain ⟨n, _, tailCheck⟩ := Option.bind_eq_some_iff.mp tailCheck
  obtain ⟨outWidth, tailCheck⟩ := guard_some tailCheck
  obtain ⟨actualSize, outChecked, tailCheck⟩ := Option.bind_eq_some_iff.mp tailCheck
  obtain ⟨sameSize, same⟩ := guard_some tailCheck
  cases same
  subst actualSize
  obtain ⟨inputs, outputs, inputReads, outputReads, relation, _⟩ :=
    KeccakFacts.instruction_sound read ⟨pc, fp⟩ next om tail b8 cap output false false executed
  have inputEval : ∀ i, (inputTerms om tail b8 cap i).eval read fp = some (inputs i) := inputReads
  obtain ⟨leftValue, leftEval, leftWords⟩ := SourceWords.sound ast map premises a 2 _ certificate.left
    leftChecked read fp env represented valid (fun i => inputs ⟨i.val, by omega⟩) (fun i => inputEval ⟨i.val, by omega⟩)
  obtain ⟨rightValue, rightEval, rightWords⟩ := SourceWords.sound ast map premises b 2 _ certificate.right
    rightChecked read fp env represented valid (fun i => inputs ⟨2 + i.val, by omega⟩) (fun i => inputEval ⟨2 + i.val, by omega⟩)
  obtain ⟨capValue, capEval, capShape, capWords, _⟩ := SourceSuffix.sound ast map premises capacity 5 _ _ certificate.capacity
    capChecked read fp env represented valid (fun i => inputs ⟨8 + i.val, by omega⟩) (fun i => inputEval ⟨8 + i.val, by omega⟩)
  obtain ⟨tailValue, tailEval, tailWords⟩ := SourceWords.sound ast map premises tailExpression 4 _ certificate.tail
    tailChecked read fp env represented valid (fun i => inputs ⟨4 + i.val, by omega⟩) (fun i => inputEval ⟨4 + i.val, by omega⟩)
  have outputBound : outputSize ≤ 13 := by omega
  obtain ⟨outValue, outEval, outShape, _, outReads⟩ := SourceSuffix.sound ast map premises out outputSize _ _ _ outChecked
    read fp env represented valid (fun i => outputs ⟨i.val, by omega⟩) (fun i => outputReads ⟨i.val, by omega⟩)
  have sourceOutput : Output read outValue outputs := Duplex.output_sound read outValue outputSize outputs outWidth outShape (by
    simpa only [Nat.sub_self, Nat.zero_add] using outReads)
  have capKeyword : Eval ast read env (.call "__kw_cap" [capacity]) (.keyword "cap" capValue) :=
    by
      have keyName : ("__kw_cap".drop 5).toString = "cap" := by
        rw [String.Slice.toString_eq]
        apply String.toList_injective
        rw [String.toList_copy_drop]
        decide
      simpa only [keyName] using (Eval.keyword (name := "__kw_cap") (by decide) capEval)
  have tailKeyword : Eval ast read env (.call "__kw_tail" [tailExpression]) (.keyword "tail" tailValue) := by
    have keyName : ("__kw_tail".drop 5).toString = "tail" := by
      rw [String.Slice.toString_eq]
      apply String.toList_injective
      rw [String.toList_copy_drop]
      decide
    simpa only [keyName] using (Eval.keyword (name := "__kw_tail") (by decide) tailEval)
  refine ⟨[leftValue, rightValue, outValue, .keyword "tail" tailValue, .keyword "cap" capValue],
    .cons leftEval (.cons rightEval (.cons outEval (.cons tailKeyword (.cons capKeyword .nil)))), ?_⟩
  exact FullRate.sound read leftValue rightValue tailValue outValue capValue inputs outputs leftWords rightWords tailWords capWords
    (capWidth.elim (fun equal => Or.inl (equal ▸ capShape)) (fun equal => Or.inr (equal ▸ capShape)))
    sourceOutput relation

end LeanVmSecurity.Recursion.Translation.Dsl.FullDuplex
