/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.String.Lemmas.TakeDrop
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Padded64
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Duplex
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceSuffix

/-! Four-word byte-hash certificates bind the exact source inputs, domain bytes, zero tail and visible outputs. -/

set_option autoImplicit false
set_option maxHeartbeats 200000
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.Hash64
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Four source words, nine fixed padding cells and every visible output are checked independently. -/
structure Certificate where
  /-- The first two source words retain their original expressions. -/
  left : Fin 2 → EqualityProof
  /-- The second two source words retain their original expressions. -/
  right : Fin 2 → EqualityProof
  /-- Every fixed domain, zero and final-bit cell is proved. -/
  padding : Fin 9 → EqualityProof
  /-- Every visible output retains its actual physical address. -/
  output : Nat → EqualityProof

/-- Padded input terms retain the exact fetched precompile operands. -/
abbrev inputTerms := Duplex.inputTerms

/-- Check a complete four-word byte hash against exact actual input and output locations. -/
def check (ast : Ast) (map : FrameMap) (premises : List Equation) (a b out : Expr)
    (om : Fin 4 → K) (tail b8 cap output : K) (certificate : Certificate) : Option Nat := do
  let inputs := inputTerms om tail b8 cap
  guard (SourceWords.check ast map premises a 2 (fun i => inputs ⟨i.val, by omega⟩) certificate.left)
  guard (SourceWords.check ast map premises b 2 (fun i => inputs ⟨2 + i.val, by omega⟩) certificate.right)
  guard ((List.finRange 9).all fun i => checkTermEq premises
    (inputs ⟨4 + i.val, by omega⟩) (.constant (Padded64.suffix i)) (certificate.padding i))
  let outputSize ← SourceWords.size ast map out
  guard (outputSize = 2 ∨ outputSize = 13)
  let actualOutputSize ← SourceSuffix.check ast map premises out outputSize
    (fun i => .local (output * gpow i.val)) (fun i => certificate.output i.val)
  guard (actualOutputSize = outputSize)
  pure outputSize

/-- Accepted padded-hash checking reconstructs the original source operands from the actual full permutation. -/
theorem sound (ast : Ast) (map : FrameMap) (premises : List Equation) (a b out : Expr)
    (om : Fin 4 → K) (tail b8 cap output : K) (certificate : Certificate) (outputSize : Nat)
    (checked : check ast map premises a b out om tail b8 cap output certificate = some outputSize)
    (read : K → Option E) (pc fp : K) (env : Env) (represented : map.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (next : Regs K)
    (executed : executeWith read ⟨pc, fp⟩ (.keccak om tail b8 cap output false false) = some next) :
    ∃ values, Args ast read env [a, b, out] values ∧
      KeccakCall read "keccak" values := by
  unfold check at checked
  obtain ⟨leftChecked, tailCheck⟩ := guard_some checked
  obtain ⟨rightChecked, tailCheck⟩ := guard_some tailCheck
  obtain ⟨paddingChecked, tailCheck⟩ := guard_some tailCheck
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
  have padding : ∀ i : Fin 9, inputs ⟨4 + i.val, by omega⟩ = Padded64.suffix i := by
    intro i
    have accepted := List.all_eq_true.mp paddingChecked i (List.mem_finRange i)
    obtain ⟨x, hx, hp⟩ := checkTermEq_sound premises _ _ (certificate.padding i) read fp valid accepted
    have sameInput : x = inputs ⟨4 + i.val, by omega⟩ := Option.some.inj (hx.symm.trans (inputEval _))
    have fixed : x = Padded64.suffix i := Option.some.inj hp.symm
    exact sameInput ▸ fixed
  have outputBound : outputSize ≤ 13 := by omega
  obtain ⟨outValue, outEval, outShape, _, outReads⟩ := SourceSuffix.sound ast map premises out outputSize _ _ _ outChecked
    read fp env represented valid (fun i => outputs ⟨i.val, by omega⟩) (fun i => outputReads ⟨i.val, by omega⟩)
  have sourceOutput : Output read outValue outputs := Duplex.output_sound read outValue outputSize outputs outWidth outShape (by
    simpa only [Nat.sub_self, Nat.zero_add] using outReads)
  refine ⟨[leftValue, rightValue, outValue], .cons leftEval (.cons rightEval (.cons outEval .nil)), ?_⟩
  exact Padded64.sound read leftValue rightValue outValue inputs outputs leftWords rightWords sourceOutput relation padding

end LeanVmSecurity.Recursion.Translation.Dsl.Hash64
