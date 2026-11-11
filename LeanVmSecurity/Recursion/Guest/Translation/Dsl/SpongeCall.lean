/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SpongeInitial

/-! Complete-word calls retain the original carried-state and finalization keywords. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.SpongeCall
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Nonfinal source hashing retains its explicit zero finalization keyword. -/
def arguments (message out : Expr) (state : Option Expr) (finalize : Bool) : List Expr :=
  SpongeInitial.arguments message out state ++ if finalize then [] else [.call "__kw_final" [.lit 0]]

/-- Decode only the original complete-word forms, preserving keyword order and every source operand. -/
def decode : List Expr → Option (Expr × Expr × Option Expr × Bool)
  | [message, out] => some (message, out, none, true)
  | [message, out, .call "__kw_state" [state]] => some (message, out, some state, true)
  | [message, out, .call "__kw_final" [.lit 0]] => some (message, out, none, false)
  | [message, out, .call "__kw_state" [state], .call "__kw_final" [.lit 0]] => some (message, out, some state, false)
  | _ => none

/-- Successful decoding preserves the exact complete source argument list. -/
theorem decode_sound (args : List Expr) (message out : Expr) (state : Option Expr) (finalize : Bool)
    (decoded : decode args = some (message, out, state, finalize)) :
    args = arguments message out state finalize := by
  unfold decode at decoded
  split at decoded <;> try contradiction
  all_goals cases decoded; rfl

/-- Exact initialization and absorption reconstruct the original finalized or nonfinal source intrinsic. -/
theorem sound (ast : Ast) (read : K → Option E) (env : Env) (message out : Expr) (state : Option Expr)
    (finalize : Bool) (initial : KeccakState) (initialized : SpongeInitial.Realizes ast read env state initial)
    (messageValue outValue : Value) (cells : List E)
    (messageEval : Eval ast read env message messageValue) (outEval : Eval ast read env out outValue)
    (messageWords : words read messageValue = some cells) (nonempty : cells ≠ [])
    (canonical : ∀ x ∈ cells, IsCanonical128 x)
    (output : Output read outValue (sponge cells (if finalize then some (16 * cells.length) else none) initial)) :
    ∃ values, Args ast read env (arguments message out state finalize) values ∧ KeccakCall read "keccak_cells" values := by
  cases finalize with
  | true =>
    simpa only [arguments, ↓reduceIte, List.append_nil] using SpongeInitial.call ast read env message out state
      initial initialized messageValue outValue cells messageEval outEval messageWords nonempty canonical output
  | false =>
    have finalEval : Eval ast read env (.call "__kw_final" [.lit 0]) (.keyword "final" (.scalar 0)) := by
      have keyName : ("__kw_final".drop 5).toString = "final" := by
        rw [String.Slice.toString_eq]
        apply String.ext
        rw [String.toList_copy_drop]
        rfl
      have zeroLiteral : literal 0 = (0 : E) := by decide
      simpa only [keyName, zeroLiteral] using (Eval.keyword (ast := ast) (read := read) (env := env)
        (name := "__kw_final") (by decide) (Eval.lit (n := 0) (by decide)))
    cases state with
    | none =>
      refine ⟨[messageValue, outValue, .keyword "final" (.scalar 0)],
        .cons messageEval (.cons outEval (.cons finalEval .nil)), ?_⟩
      simp only [KeccakCall, ↓reduceIte]
      exact ⟨messageValue, outValue, [.keyword "final" (.scalar 0)], cells, none, none, some (.scalar 0),
        rfl, messageWords, nonempty, canonical, rfl, rfl, rfl, initial, initialized, rfl, output⟩
    | some state =>
      obtain ⟨stateValue, previous, stateEval, stateWords, stateCanonical, same⟩ := initialized
      have stateKeyword : Eval ast read env (.call "__kw_state" [state]) (.keyword "state" stateValue) := by
        have keyName : ("__kw_state".drop 5).toString = "state" := by
          rw [String.Slice.toString_eq]
          apply String.ext
          rw [String.toList_copy_drop]
          rfl
        simpa only [keyName] using (Eval.keyword (name := "__kw_state") (by decide) stateEval)
      refine ⟨[messageValue, outValue, .keyword "state" stateValue, .keyword "final" (.scalar 0)],
        .cons messageEval (.cons outEval (.cons stateKeyword (.cons finalEval .nil))), ?_⟩
      simp only [KeccakCall, ↓reduceIte]
      refine ⟨messageValue, outValue, [.keyword "state" stateValue, .keyword "final" (.scalar 0)],
        cells, none, some stateValue, some (.scalar 0), rfl, messageWords, nonempty, canonical,
        rfl, rfl, rfl, initial, ?_, rfl, output⟩
      refine ⟨List.ofFn previous, stateWords, by simp only [List.length_ofFn], ?_, ?_⟩
      · intro x member
        obtain ⟨i, same⟩ := List.mem_ofFn.mp member
        exact same ▸ stateCanonical i
      · rw [same]
        congr 1
        funext i
        simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some]

end LeanVmSecurity.Recursion.Translation.Dsl.SpongeCall
