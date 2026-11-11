/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceWords
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.InlineInvocation

/-! Source message words retain complete inline evaluations and original comprehension bounds. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.ScalarMessage
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A scalar word is directly encoded or produced by a complete checked inline invocation. -/
inductive WordEvidence where
  /-- Exact original scalar source operands retain their defined equality. -/
  | encoded (proof : EqualityProof)
  /-- Original inline arguments, body and returned scalar retain their complete source proof. -/
  | inlineCall (parameters : List InlineParameterEvidence) (body : StaticCertificate) (proof : EqualityProof)

/-- Check one original scalar expression against its exact physical message word. -/
def checkWord (ast : Ast) (map : FrameMap) (premises : List Equation)
    (expression : Expr) (actual : Term) : WordEvidence → Bool
  | .encoded proof => match SourceWords.scalar ast map expression with
    | some term => checkTermEq premises term actual proof
    | none => false
  | .inlineCall parameters body proof => match expression with
    | .call name args => match checkInlineInvocation ast premises map name args parameters body with
      | some [.scalar term] => checkTermEq premises term actual proof
      | _ => false
    | _ => false

/-- A checked scalar word evaluates the unchanged source expression on the identical image. -/
theorem checkWord_sound (ast : Ast) (map : FrameMap) (premises : List Equation)
    (expression : Expr) (actual : Term) (evidence : WordEvidence)
    (checked : checkWord ast map premises expression actual evidence = true)
    (read : K → Option E) (fp : K) (env : Env) (represented : map.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (x : E) (accessed : actual.eval read fp = some x) :
    Eval ast read env expression (.scalar x) := by
  cases evidence with
  | encoded proof =>
    cases selected : SourceWords.scalar ast map expression with
    | none => simp only [checkWord, selected] at checked; contradiction
    | some term =>
      simp only [checkWord, selected] at checked
      obtain ⟨y, source, same⟩ := checkTermEq_sound premises term actual proof read fp valid checked
      have equal : y = x := Option.some.inj (same.symm.trans accessed)
      exact SourceWords.scalar_sound ast map expression term selected read fp env represented x (equal ▸ source)
  | inlineCall parameters body proof =>
    cases expression <;> try cases checked
    rename_i name args
    cases selected : checkInlineInvocation ast premises map name args parameters body with
    | none => simp only [checkWord, selected] at checked; contradiction
    | some terms =>
      cases terms with
      | nil => simp only [checkWord, selected] at checked; contradiction
      | cons first rest =>
        cases rest with
        | cons => cases first <;> simp only [checkWord, selected] at checked <;> contradiction
        | nil =>
          cases first <;> try (simp only [checkWord, selected] at checked; contradiction)
          rename_i term
          simp only [checkWord, selected] at checked
          obtain ⟨y, source, same⟩ := checkTermEq_sound premises term actual proof read fp valid checked
          have equal : y = x := Option.some.inj (same.symm.trans accessed)
          obtain ⟨values, invocation, tuple⟩ := checkInlineInvocation_sound ast premises map name args parameters body
            [.scalar term] selected read fp env represented valid
          have exactTuple : valueTuple read fp [.scalar term] = some [.scalar x] := by
            change ((term.eval read fp).map Value.scalar >>= fun v => some [v]) = _
            rw [← equal, source]
            rfl
          have sameValues : values = [.scalar x] := Option.some.inj (tuple.symm.trans exactTuple)
          exact .call (sameValues ▸ invocation)

/-- Every message uses ordinary source words or the complete original comprehension. -/
inductive Evidence (count : Nat) where
  /-- Ordinary runs and scalar lists retain the original word checker. -/
  | ordinary (proofs : Fin count → EqualityProof)
  /-- Every comprehension occurrence retains its own scalar source proof. -/
  | comprehension (proofs : Fin count → WordEvidence)

/-- Check the original message shape, all comprehension bounds and every original occurrence. -/
def check (ast : Ast) (map : FrameMap) (premises : List Equation) (expression : Expr)
    (count : Nat) (actual : Fin count → Term) : Evidence count → Bool
  | .ordinary proofs => SourceWords.check ast map premises expression count actual proofs
  | .comprehension proofs => match expression with
    | .listComp body name lo hi => match map.integer ast lo, map.integer ast hi with
      | some l, some h => decide (l ≤ h ∧ h - l = count ∧ 0 < count) &&
        (List.finRange count).all fun i => checkWord ast map premises
          (body.substitute name (.lit (l + i.val))) (actual i) (proofs i)
      | _, _ => false
    | _ => false

/-- Complete message checking rejects empty nonfinal source streams. -/
theorem positive (ast : Ast) (map : FrameMap) (premises : List Equation) (expression : Expr)
    (count : Nat) (actual : Fin count → Term) (evidence : Evidence count)
    (checked : check ast map premises expression count actual evidence = true) : 0 < count := by
  cases evidence with
  | ordinary proofs =>
    simp only [check, SourceWords.check, Bool.and_eq_true, decide_eq_true_eq] at checked
    exact checked.1.2
  | comprehension proofs =>
    cases expression <;> try cases checked
    rename_i body name lo hi
    cases lower : map.integer ast lo with
    | none => simp only [check, lower] at checked; contradiction
    | some l =>
      cases upper : map.integer ast hi with
      | none => simp only [check, lower, upper] at checked; contradiction
      | some h =>
        simp only [check, lower, upper, Bool.and_eq_true, decide_eq_true_eq] at checked
        exact checked.1.2.2

/-- Pointwise original source evaluations reconstruct the exact ordered comprehension. -/
theorem comprehension_of_index (ast : Ast) (read : K → Option E) (env : Env) (body : Expr) (name : String)
    (count start : Nat) (cells : Fin count → E)
    (evaluated : ∀ i, Eval ast read env (body.substitute name (.lit (start + i.val))) (.scalar (cells i))) :
    Comprehension ast read env name body start (start + count) (List.ofFn cells) := by
  induction count generalizing start with
  | zero => simpa only [Nat.add_zero, List.ofFn_zero] using (Comprehension.done (env := env) (name := name) (e := body) (h := start))
  | succ count ih =>
    rw [List.ofFn_succ]
    apply Comprehension.step (by omega) (by simpa only [Fin.val_zero, Nat.add_zero] using evaluated 0)
    have tail := ih (start + 1) (fun i => cells i.succ) (fun i => by
      simpa only [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 i.val] using evaluated i.succ)
    simpa only [Nat.add_assoc, Nat.add_comm 1 count] using tail

/-- Accepted comprehension checking preserves its bounds, order and all unchanged inline calls. -/
theorem sound (ast : Ast) (map : FrameMap) (premises : List Equation) (expression : Expr)
    (count : Nat) (actual : Fin count → Term) (evidence : Evidence count)
    (checked : check ast map premises expression count actual evidence = true)
    (read : K → Option E) (fp : K) (env : Env) (represented : map.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (cells : Fin count → E)
    (accessed : ∀ i, (actual i).eval read fp = some (cells i)) :
    ∃ value, Eval ast read env expression value ∧ words read value = some (List.ofFn cells) := by
  cases evidence with
  | ordinary proofs => exact SourceWords.sound ast map premises expression count actual proofs checked read fp env represented valid cells accessed
  | comprehension proofs =>
    cases expression <;> try cases checked
    rename_i body name lo hi
    cases lower : map.integer ast lo with
    | none => simp only [check, lower] at checked; contradiction
    | some l =>
      cases upper : map.integer ast hi with
      | none => simp only [check, lower, upper] at checked; contradiction
      | some h =>
        simp only [check, lower, upper, Bool.and_eq_true, decide_eq_true_eq] at checked
        have high : h = l + count := by omega
        have evaluated : ∀ i, Eval ast read env (body.substitute name (.lit (l + i.val))) (.scalar (cells i)) := by
          intro i
          exact checkWord_sound ast map premises _ _ _ (List.all_eq_true.mp checked.2 i (List.mem_finRange i))
            read fp env represented valid (cells i) (accessed i)
        refine ⟨.array (List.ofFn cells), .comprehension ?_ ?_ checked.1.1 ?_, rfl⟩
        · exact (map.integer_sound ast lo env read fp represented) ▸ lower
        · exact (map.integer_sound ast hi env read fp represented) ▸ upper
        · exact high ▸ comprehension_of_index ast read env body name count l cells evaluated

end LeanVmSecurity.Recursion.Translation.Dsl.ScalarMessage
