/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RunWords
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RuntimeCalls

/-! Precompile word certificates retain source operand expressions and every actually demanded read. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.SourceWords
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A scalar operand retains the original source expression and its exact symbolic encoding. -/
def scalar (ast : Ast) (map : FrameMap) (expression : Expr) : Option Term := do
  let .scalar term ← map.encode ast expression | none
  pure term

/-- A scalar encoding reconstructs the same original source operand. -/
theorem scalar_sound (ast : Ast) (map : FrameMap) (expression : Expr) (term : Term)
    (encoded : scalar ast map expression = some term)
    (read : K → Option E) (fp : K) (env : Env) (represented : map.Represents env read fp)
    (x : E) (accessed : term.eval read fp = some x) : Eval ast read env expression (.scalar x) := by
  obtain ⟨value, source, rest⟩ := Option.bind_eq_some_iff.mp encoded
  cases value <;> try cases rest
  exact map.encode_sound ast env read fp represented expression _ _ source
    (congrArg (Option.map Value.scalar) accessed)

/-- A source word is a scalar list element or an exact physical run access. -/
def word (ast : Ast) (map : FrameMap) (expression : Expr) (index : Nat) : Option Term := do
  match expression with
  | .listLit es => es[index]?.bind (scalar ast map)
  | e => (← map.encode ast e).word index

/-- A nonlist source word uses the exact symbolic physical run. -/
theorem word_run (ast : Ast) (map : FrameMap) (expression : Expr) (index : Nat)
    (notList : ∀ es, expression ≠ .listLit es) :
    word ast map expression index = (map.encode ast expression).bind (fun run => run.word index) := by
  cases expression <;> try rfl
  rename_i es
  exact False.elim (notList es rfl)

/-- A source word operand has an exact list or physical-run length. -/
def size (ast : Ast) (map : FrameMap) (expression : Expr) : Option Nat :=
  match expression with
  | .listLit es => some es.length
  | e => (map.encode ast e).bind ValueTerm.runSize

/-- Every source operand word is independently equated to its actual instruction operand. -/
def check (ast : Ast) (map : FrameMap) (premises : List Equation) (expression : Expr)
    (n : Nat) (actual : Fin n → Term) (proofs : Fin n → EqualityProof) : Bool :=
  decide (size ast map expression = some n ∧ 0 < n) &&
    (List.finRange n).all fun i => match word ast map expression i.val with
      | none => false
      | some term => checkTermEq premises term (actual i) (proofs i)

/-- A checked word equality preserves the source read and the actual demanded instruction value. -/
theorem check_word (ast : Ast) (map : FrameMap) (premises : List Equation) (expression : Expr)
    (n : Nat) (actual : Fin n → Term) (proofs : Fin n → EqualityProof)
    (checked : check ast map premises expression n actual proofs = true)
    (read : K → Option E) (fp : K) (valid : ∀ eq ∈ premises, eq.Holds read fp)
    (cells : Fin n → E) (reads : ∀ i, (actual i).eval read fp = some (cells i)) (i : Fin n) :
    ∃ term, word ast map expression i.val = some term ∧ term.eval read fp = some (cells i) := by
  simp only [check, Bool.and_eq_true] at checked
  have all := checked.2
  have accepted := List.all_eq_true.mp all i (List.mem_finRange i)
  cases encoded : word ast map expression i.val with
  | none => simp only [encoded] at accepted; contradiction
  | some term =>
    rw [encoded] at accepted
    obtain ⟨x, left, right⟩ := checkTermEq_sound premises term (actual i) (proofs i) read fp valid accepted
    have same : x = cells i := Option.some.inj (right.symm.trans (reads i))
    exact ⟨term, rfl, same ▸ left⟩

/-- Exact scalar evaluation at every list position reconstructs the source list in order. -/
theorem scalars_of_index (ast : Ast) (read : K → Option E) (env : Env) (es : List Expr)
    (cells : Fin es.length → E)
    (evaluated : ∀ i : Fin es.length, Eval ast read env es[i.val] (.scalar (cells i))) :
    Scalars ast read env es (List.ofFn cells) := by
  induction es with
  | nil => exact .nil
  | cons e es ih =>
    rw [List.ofFn_succ]
    exact .cons (evaluated 0) (ih (fun i => cells i.succ) (fun i => evaluated i.succ))

/-- Accepted word operands evaluate to exactly the ordered values consumed by the actual precompile. -/
theorem sound (ast : Ast) (map : FrameMap) (premises : List Equation) (expression : Expr)
    (n : Nat) (actual : Fin n → Term) (proofs : Fin n → EqualityProof)
    (checked : check ast map premises expression n actual proofs = true)
    (read : K → Option E) (fp : K) (env : Env) (represented : map.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (cells : Fin n → E)
    (reads : ∀ i, (actual i).eval read fp = some (cells i)) :
    ∃ value, Eval ast read env expression value ∧ words read value = some (List.ofFn cells) := by
  have shape : size ast map expression = some n ∧ 0 < n := by
    have accepted := checked
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at accepted
    exact accepted.1
  have wordsRead := check_word ast map premises expression n actual proofs checked read fp valid cells reads
  by_cases isList : ∃ es, expression = .listLit es
  · obtain ⟨es, rfl⟩ := isList
    have length : es.length = n := Option.some.inj shape.1
    subst n
    have scalarValues : Scalars ast read env es (List.ofFn cells) := by
      apply scalars_of_index
      intro i
      obtain ⟨term, encoded, accessed⟩ := wordsRead i
      simp only [word, List.getElem?_eq_getElem i.isLt, Option.bind_some] at encoded
      exact scalar_sound ast map es[i.val] term encoded read fp env represented _ accessed
    exact ⟨.array (List.ofFn cells), .list scalarValues, rfl⟩
  · have notList : ∀ es, expression ≠ .listLit es := by
      intro es equal
      exact isList ⟨es, equal⟩
    have sized : (map.encode ast expression).bind ValueTerm.runSize = some n := by
      cases expression <;> try exact shape.1
      rename_i es
      exact False.elim (notList es rfl)
    obtain ⟨run, encoded, runSize⟩ := Option.bind_eq_some_iff.mp sized
    have selected : ∀ i : Fin n, ∃ term, run.word i.val = some term ∧ term.eval read fp = some (cells i) := by
      intro i
      obtain ⟨term, selected, accessed⟩ := wordsRead i
      have same : word ast map expression i.val = run.word i.val := by
        rw [word_run ast map expression i.val notList, encoded]
        rfl
      exact ⟨term, same ▸ selected, accessed⟩
    obtain ⟨first, firstSelected, firstRead⟩ := selected ⟨0, shape.2⟩
    obtain ⟨value, valueEval, _⟩ := run.word_sound 0 first firstSelected read fp _ firstRead
    refine ⟨value, map.encode_sound ast env read fp represented expression run value encoded valueEval, ?_⟩
    apply words_of_runWord read value n cells (run.runSize_sound n value runSize read fp valueEval)
    intro i
    obtain ⟨term, termSelected, termRead⟩ := selected i
    obtain ⟨actualValue, actualEval, actualRead⟩ := run.word_sound i.val term termSelected read fp _ termRead
    have same : actualValue = value := Option.some.inj (actualEval.symm.trans valueEval)
    exact same ▸ actualRead

end LeanVmSecurity.Recursion.Translation.Dsl.SourceWords
