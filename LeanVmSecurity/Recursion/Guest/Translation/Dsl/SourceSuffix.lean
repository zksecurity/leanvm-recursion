/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceWords

/-! Capacity suffix certificates demand exactly the source cells consumed by overwrite duplexing. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.SourceSuffix
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A suffix certificate checks its exact source run and each actual capacity operand. -/
def check (ast : Ast) (map : FrameMap) (premises : List Equation) (expression : Expr)
    (count : Nat) (actual : Fin count → Term) (proofs : Fin count → EqualityProof) : Option Nat := do
  let term ← map.encode ast expression
  let n ← term.runSize
  guard (0 < count ∧ count ≤ n)
  guard ((List.finRange count).all fun i => match term.word (n - count + i.val) with
    | none => false
    | some word => checkTermEq premises word (actual i) (proofs i))
  pure n

/-- Accepted suffix checking preserves the source operand and supplies only its demanded trailing words. -/
theorem sound (ast : Ast) (map : FrameMap) (premises : List Equation) (expression : Expr)
    (count n : Nat) (actual : Fin count → Term) (proofs : Fin count → EqualityProof)
    (checked : check ast map premises expression count actual proofs = some n)
    (read : K → Option E) (fp : K) (env : Env) (represented : map.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (cells : Fin count → E)
    (reads : ∀ i, (actual i).eval read fp = some (cells i)) :
    ∃ value, Eval ast read env expression value ∧ RunSize value n ∧
      suffixWords read value count = some (List.ofFn cells) ∧
      (∀ i : Fin count, runWord read value (n - count + i.val) = some (cells i)) := by
  obtain ⟨term, encoded, tail⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨size, sized, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨bounds, tail⟩ := guard_some tail
  obtain ⟨accepted, same⟩ := guard_some tail
  cases same
  have selected : ∀ i : Fin count, ∃ word, term.word (n - count + i.val) = some word ∧
      word.eval read fp = some (cells i) := by
    intro i
    have checkWord := List.all_eq_true.mp accepted i (List.mem_finRange i)
    cases found : term.word (n - count + i.val) with
    | none => simp only [found] at checkWord; contradiction
    | some word =>
      rw [found] at checkWord
      obtain ⟨x, source, actual⟩ := checkTermEq_sound premises word (actual i) (proofs i) read fp valid checkWord
      have equal : x = cells i := Option.some.inj (actual.symm.trans (reads i))
      exact ⟨word, rfl, equal ▸ source⟩
  obtain ⟨first, firstSelected, firstRead⟩ := selected ⟨0, bounds.1⟩
  obtain ⟨value, valueEval, _⟩ := term.word_sound _ first firstSelected read fp _ firstRead
  have shape := term.runSize_sound n value sized read fp valueEval
  have pointwise : ∀ i : Fin count, runWord read value (n - count + i.val) = some (cells i) := by
    intro i
    obtain ⟨word, wordSelected, wordRead⟩ := selected i
    obtain ⟨actualValue, actualEval, actualRead⟩ := term.word_sound _ word wordSelected read fp _ wordRead
    have equal : actualValue = value := Option.some.inj (actualEval.symm.trans valueEval)
    exact equal ▸ actualRead
  exact ⟨value, map.encode_sound ast env read fp represented expression term value encoded valueEval, shape,
    suffixWords_of_runWord read value n count cells shape bounds.2 pointwise, pointwise⟩

end LeanVmSecurity.Recursion.Translation.Dsl.SourceSuffix
