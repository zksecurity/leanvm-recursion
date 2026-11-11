/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SpongeWords
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SpongeLanes

/-! Sponge initialization retains the exact optional source state and all thirteen canonical words. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.SpongeInitial
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Source initialization is zero or the complete independently checked carried state. -/
inductive Certificate where
  /-- Omitted state starts with twenty-five zero lanes. -/
  | zero
  /-- A carried state retains all original words, accesses and canonicality checks. -/
  | state (terms : Fin 13 → Term) (words canonical : Fin 13 → EqualityProof)

/-- Every initial lane has its exact symbolic coefficient. -/
def lane : Certificate → Fin 25 → Term
  | .zero, _ => .constant 0
  | .state terms _ _, i => SpongeLanes.physical false terms i

/-- Source argument order retains its actual optional state keyword. -/
def arguments (message out : Expr) : Option Expr → List Expr
  | none => [message, out]
  | some state => [message, out, .call "__kw_state" [state]]

/-- Decode exactly the source's complete-word call forms and preserve keyword order. -/
def decode : List Expr → Option (Expr × Expr × Option Expr)
  | [message, out] => some (message, out, none)
  | [message, out, .call "__kw_state" [state]] => some (message, out, some state)
  | _ => none

/-- Decoding a call preserves every source argument without adding or dropping a keyword. -/
theorem decode_sound (args : List Expr) (message out : Expr) (state : Option Expr)
    (decoded : decode args = some (message, out, state)) : args = arguments message out state := by
  unfold decode at decoded
  split at decoded <;> try contradiction
  all_goals cases decoded; rfl

/-- Only the original source keyword selects a complete canonical carried state. -/
def check (ast : Ast) (map : FrameMap) (premises : List Equation) : Option Expr → Certificate → Bool
  | none, .zero => true
  | some state, .state terms words canonical =>
    SourceWords.check ast map premises state 13 terms words &&
      (List.finRange 13).all fun i => checkTermEq premises (.limb (terms i) 2) (.constant 0) (canonical i)
  | _, _ => false

/-- Initialization is the exact source state value rather than an unconstrained permutation input. -/
def Realizes (ast : Ast) (read : K → Option E) (env : Env) (source : Option Expr) (initial : KeccakState) : Prop :=
  match source with
  | none => initial = (fun _ => 0)
  | some state => ∃ value cells, Eval ast read env state value ∧ words read value = some (List.ofFn cells) ∧
      (∀ i, IsCanonical128 (cells i)) ∧ initial = cellsToState false cells

/-- Accepted initialization reconstructs every original state word and all twenty-five initial lanes. -/
theorem sound (ast : Ast) (map : FrameMap) (premises : List Equation) (source : Option Expr) (certificate : Certificate)
    (checked : check ast map premises source certificate = true)
    (read : K → Option E) (fp : K) (env : Env) (represented : map.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) :
    ∃ initial, Realizes ast read env source initial ∧
      ∀ i, (lane certificate i).eval read fp = some (SpongeLanes.value (initial i)) := by
  cases source with
  | none =>
    cases certificate with
    | zero => exact ⟨fun _ => 0, rfl, fun _ => rfl⟩
    | state => cases checked
  | some state =>
    cases certificate with
    | zero => cases checked
    | state terms accesses canonical =>
      simp only [check, Bool.and_eq_true] at checked
      have canonicalWords : ∀ i, ∃ x, (terms i).eval read fp = some x ∧ IsCanonical128 x := by
        intro i
        exact SpongeWords.canonical_sound premises _ _
          (List.all_eq_true.mp checked.2 i (List.mem_finRange i)) read fp valid
      choose cells accessed isCanonical using canonicalWords
      obtain ⟨value, evaluated, wordReads⟩ := SourceWords.sound ast map premises state 13 terms accesses
        checked.1 read fp env represented valid cells accessed
      exact ⟨cellsToState false cells, ⟨value, cells, evaluated, wordReads, isCanonical, rfl⟩,
        SpongeLanes.physical_sound false terms cells read fp accessed⟩

/-- Exact initialization and the final sponge value supply the original ordered source intrinsic arguments. -/
theorem call (ast : Ast) (read : K → Option E) (env : Env) (message out : Expr) (source : Option Expr)
    (initial : KeccakState) (initialized : Realizes ast read env source initial)
    (messageValue outValue : Value) (cells : List E)
    (messageEval : Eval ast read env message messageValue) (outEval : Eval ast read env out outValue)
    (messageWords : words read messageValue = some cells) (nonempty : cells ≠ [])
    (canonical : ∀ x ∈ cells, IsCanonical128 x)
    (output : Output read outValue (sponge cells (some (16 * cells.length)) initial)) :
    ∃ values, Args ast read env (arguments message out source) values ∧ KeccakCall read "keccak_cells" values := by
  cases source with
  | none =>
    refine ⟨[messageValue, outValue], .cons messageEval (.cons outEval .nil), ?_⟩
    simp only [KeccakCall, ↓reduceIte]
    exact ⟨messageValue, outValue, [], cells, none, none, none, rfl, messageWords, nonempty, canonical,
      rfl, rfl, rfl, initial, initialized, 16 * cells.length, rfl, output⟩
  | some state =>
    obtain ⟨stateValue, previous, stateEval, stateWords, stateCanonical, same⟩ := initialized
    have stateKeyword : Eval ast read env (.call "__kw_state" [state]) (.keyword "state" stateValue) := by
      have keyName : ("__kw_state".drop 5).toString = "state" := by
        rw [String.Slice.toString_eq]
        apply String.ext
        rw [String.toList_copy_drop]
        rfl
      simpa only [keyName] using (Eval.keyword (name := "__kw_state") (by decide) stateEval)
    refine ⟨[messageValue, outValue, .keyword "state" stateValue],
      .cons messageEval (.cons outEval (.cons stateKeyword .nil)), ?_⟩
    simp only [KeccakCall, ↓reduceIte]
    refine ⟨messageValue, outValue, [.keyword "state" stateValue], cells, none, some stateValue, none,
      rfl, messageWords, nonempty, canonical, rfl, rfl, rfl, initial, ?_, 16 * cells.length, rfl, output⟩
    refine ⟨List.ofFn previous, stateWords, by simp only [List.length_ofFn], ?_, ?_⟩
    · intro x member
      obtain ⟨i, same⟩ := List.mem_ofFn.mp member
      exact same ▸ stateCanonical i
    · rw [same]
      congr 1
      funext i
      simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some]

end LeanVmSecurity.Recursion.Translation.Dsl.SpongeInitial
