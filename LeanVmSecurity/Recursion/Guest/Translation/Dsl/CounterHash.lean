/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.CounterCall

/-! Counter hash checking binds original source operands, byte counts and visible outputs to every actual permutation. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.CounterHash
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- The two deployed byte-counted forms preserve their original source argument boundaries. -/
inductive Input where
  /-- A cell-hash call supplies its complete ordered source message. -/
  | cells (message : Expr)
  /-- A short hash supplies two distinct two-cell operands. -/
  | short (left right : Expr)

/-- The source intrinsic name follows its original operand form. -/
def Input.name : Input → String
  | .cells _ => "keccak_cells"
  | .short _ _ => "keccak"

/-- Source argument lists retain their original operands and explicit byte-count keyword. -/
def Input.arguments (out length : Expr) : Input → List Expr
  | .cells message => [message, out, .call "__kw_len" [length]]
  | .short a b => [a, b, out, .call "__kw_len" [length]]

/-- Every message operand, permutation lane and output retains independent evidence. -/
structure Certificate where
  /-- The exact physical message and all its actual permutation lanes. -/
  permutation : CounterPermutation.Certificate
  /-- Every ordered source word is bound to its physical operand. -/
  words : Nat → EqualityProof
  /-- The source byte-count expression equals the consumed full cells and four counter bytes. -/
  length : EqualityProof
  /-- Every visible source output retains its exact physical result address. -/
  output : Nat → EqualityProof

/-- Every source operand must match its exact complete physical word sequence. -/
def Input.check (ast : Ast) (map : FrameMap) (premises : List Equation) (certificate : Certificate) : Input → Bool
  | .cells message => SourceWords.check ast map premises message (certificate.permutation.count + 1)
      certificate.permutation.terms (fun i => certificate.words i.val)
  | .short a b => if count : certificate.permutation.count = 3 then
      SourceWords.check ast map premises a 2
        (fun i => certificate.permutation.terms ⟨i.val, by omega⟩) (fun i => certificate.words i.val) &&
      SourceWords.check ast map premises b 2
        (fun i => certificate.permutation.terms ⟨2 + i.val, by omega⟩) (fun i => certificate.words (2 + i.val))
    else false

/-- Checked source operands reconstruct the original intrinsic from the exact byte-counted sponge result. -/
theorem Input.sound (ast : Ast) (map : FrameMap) (premises : List Equation) (certificate : Certificate)
    (input : Input) (out length : Expr) (checked : input.check ast map premises certificate = true)
    (read : K → Option E) (fp : K) (env : Env) (represented : map.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (cells : Fin (certificate.permutation.count + 1) → E)
    (accessed : ∀ i, (certificate.permutation.terms i).eval read fp = some (cells i))
    (canonical : ∀ i, IsCanonical128 (cells i))
    (representable : 16 * certificate.permutation.count + 4 < 2 ^ 64)
    (lengthEval : Eval ast read env length (.scalar (literal (16 * certificate.permutation.count + 4))))
    (outValue : Value) (outEval : Eval ast read env out outValue)
    (output : Output read outValue (sponge (List.ofFn cells) (some (16 * certificate.permutation.count + 4)) (fun _ => 0))) :
    ∃ values, Args ast read env (input.arguments out length) values ∧ KeccakCall read input.name values := by
  cases input with
  | cells message =>
    obtain ⟨messageValue, messageEval, sourceWords⟩ := SourceWords.sound ast map premises message _ _ _ checked
      read fp env represented valid cells accessed
    exact CounterCall.cells ast read env message out length _ representable messageValue outValue cells
      messageEval outEval sourceWords lengthEval canonical output
  | short a b =>
    by_cases count : certificate.permutation.count = 3
    · simp only [Input.check, count, ↓reduceDIte, Bool.and_eq_true] at checked
      obtain ⟨leftValue, leftEval, leftWords⟩ := SourceWords.sound ast map premises a 2 _ _ checked.1
        read fp env represented valid (fun i => cells ⟨i.val, by omega⟩) (fun i => accessed ⟨i.val, by omega⟩)
      obtain ⟨rightValue, rightEval, rightWords⟩ := SourceWords.sound ast map premises b 2 _ _ checked.2
        read fp env represented valid (fun i => cells ⟨2 + i.val, by omega⟩) (fun i => accessed ⟨2 + i.val, by omega⟩)
      let values : Fin 4 → E := fun i => cells ⟨i.val, by omega⟩
      have listSame : List.ofFn cells = List.ofFn values := by
        apply List.ext_getElem
        · simp only [List.length_ofFn, count]
        · intro i left right
          simp only [List.getElem_ofFn]
          rfl
      rw [listSame] at output
      apply CounterCall.short ast read env a b out length leftValue rightValue outValue values
        leftEval rightEval outEval leftWords rightWords
      · simpa only [count] using lengthEval
      · intro i; exact canonical ⟨i.val, by omega⟩
      · simpa only [count] using output
    · simp only [Input.check, count, ↓reduceDIte, Bool.false_eq_true] at checked

/-- Complete counter hashes require original source words, all unused zeros, every physical lane and the exact visible output. -/
def check (ast : Ast) (map : FrameMap) (premises : List Equation) (input : Input) (out length : Expr)
    (bindings : Array PermutationTrace.Binding) (certificate : Certificate) : Option Nat := do
  guard (CounterPermutation.check premises bindings certificate.permutation)
  guard (input.check ast map premises certificate)
  guard (16 * certificate.permutation.count + 4 < 2 ^ 64)
  let lengthTerm ← SourceWords.scalar ast map length
  guard (checkTermEq premises lengthTerm (.constant (literal (16 * certificate.permutation.count + 4))) certificate.length)
  let last ← bindings[bindings.size - 1]?
  guard (!last.outputOdd)
  let outputSize ← SourceWords.size ast map out
  guard (outputSize = 2 ∨ outputSize = 13)
  let actual ← SourceSuffix.check ast map premises out outputSize
    (fun i => .local (last.output * gpow i.val)) (fun i => certificate.output i.val)
  guard (actual = outputSize)
  pure outputSize

/-- Complete checked counter hashing yields the original source call on the identical committed image. -/
theorem sound (ast : Ast) (map : FrameMap) (premises : List Equation) (input : Input) (out length : Expr)
    (bindings : Array PermutationTrace.Binding) (certificate : Certificate) (outputSize : Nat)
    (checked : check ast map premises input out length bindings certificate = some outputSize)
    (read : K → Option E) (fp : K) (env : Env) (represented : map.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (permutations : ∀ b ∈ bindings.toList, b.Holds read fp) :
    ∃ values, Args ast read env (input.arguments out length) values ∧ KeccakCall read input.name values := by
  unfold check at checked
  obtain ⟨permutationChecked, checked⟩ := guard_some checked
  obtain ⟨wordsChecked, checked⟩ := guard_some checked
  obtain ⟨representable, checked⟩ := guard_some checked
  obtain ⟨lengthTerm, lengthEncoded, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨lengthChecked, checked⟩ := guard_some checked
  obtain ⟨last, selectedLast, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨evenLast, checked⟩ := guard_some checked
  obtain ⟨n, _, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨width, checked⟩ := guard_some checked
  obtain ⟨actual, outChecked, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨sameSize, same⟩ := guard_some checked
  cases same
  subst actual
  have count : bindings.size = 2 * certificate.permutation.count / 17 + 1 := by
    have shape := permutationChecked
    simp only [CounterPermutation.check, Bool.and_eq_true, beq_iff_eq] at shape
    exact shape.1.2
  have positive : 0 < bindings.size := by omega
  let final : Fin bindings.size := ⟨bindings.size - 1, by omega⟩
  have lastSame : last = bindings[final] := by
    rw [Array.getElem?_eq_getElem final.isLt] at selectedLast
    exact Option.some.inj selectedLast.symm
  subst last
  obtain ⟨cells, outputs, accessed, canonical, outputReads, result⟩ := CounterPermutation.sound premises bindings
    certificate.permutation permutationChecked read fp valid permutations final (by dsimp only [final]; omega)
      (by simpa only [Bool.not_eq_true'] using evenLast)
  obtain ⟨len, lenRead, lenLiteral⟩ := checkTermEq_sound premises _ _ certificate.length read fp valid lengthChecked
  have lenSame : len = literal (16 * certificate.permutation.count + 4) := Option.some.inj lenLiteral.symm
  subst len
  have lengthEval := SourceWords.scalar_sound ast map length lengthTerm lengthEncoded read fp env represented _ lenRead
  obtain ⟨outValue, outEval, outShape, _, outReads⟩ := SourceSuffix.sound ast map premises out outputSize _ _ _ outChecked
    read fp env represented valid (fun i => outputs ⟨i.val, by omega⟩) (fun i => outputReads ⟨i.val, by omega⟩)
  have sourceOutput : Output read outValue outputs := Duplex.output_sound read outValue outputSize outputs width outShape (by
    simpa only [Nat.sub_self, Nat.zero_add] using outReads)
  rw [result] at sourceOutput
  exact input.sound ast map premises certificate out length wordsChecked read fp env represented valid cells accessed canonical
    representable lengthEval outValue outEval sourceOutput

end LeanVmSecurity.Recursion.Translation.Dsl.CounterHash
