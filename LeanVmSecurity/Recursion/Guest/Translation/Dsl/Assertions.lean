/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Constraints

/-! Source equality assertions checked against symbolic instruction constraints. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A source variable map gives each scalar variable its current symbolic machine value. -/
abbrev VariableMap := List (String × Term)

/-- Look up the current symbolic value of a source scalar variable. -/
def VariableMap.lookup (vars : VariableMap) (name : String) : Option Term :=
  (vars.find? (fun p => p.1 == name)).map Prod.snd

/-- The variable map preserves every defined symbolic value in the source environment. -/
def VariableMap.Represents (vars : VariableMap) (env : Env) (read : K → Option E) (fp : K) : Prop :=
  ∀ name term, vars.lookup name = some term → ∀ x, term.eval read fp = some x →
    ∃ binding, LeanVmSecurity.Recursion.Translation.Dsl.lookup env name = some binding ∧ binding.value = .scalar x

/-- Encode the scalar arithmetic fragment, rejecting every unsupported source expression. -/
def encode (vars : VariableMap) : Expr → Option Term
  | .lit n => if n < 2 ^ 128 then some (.constant (literal n)) else none
  | .gen => some (.constant (ofK g))
  | .gpow n => some (.constant (ofK (gpow n)))
  | .var name => vars.lookup name
  | .add a b => do pure (.add (← encode vars a) (← encode vars b))
  | .mul a b => do pure (.mul (← encode vars a) (← encode vars b))
  | _ => none

/-- Encoding a scalar source expression preserves its value on the same fixed memory image. -/
theorem encode_sound (ast : Ast) (vars : VariableMap) (env : Env) (read : K → Option E) (fp : K)
    (represents : vars.Represents env read fp) (e : Expr) (term : Term) (x : E)
    (encoded : encode vars e = some term) (evaluated : term.eval read fp = some x) :
    Eval ast read env e (.scalar x) := by
  cases e with
  | lit n =>
    by_cases hn : n < 2 ^ 128
    · simp only [encode, hn, ↓reduceIte] at encoded
      cases encoded
      cases evaluated
      exact .lit hn
    · simp only [encode, hn, ↓reduceIte] at encoded
      contradiction
  | gen => cases encoded; cases evaluated; exact .gen
  | gpow n => cases encoded; cases evaluated; exact .gpow
  | var name =>
    obtain ⟨binding, hb, hv⟩ := represents name term encoded x evaluated
    exact hv ▸ Eval.var hb
  | add a b =>
    obtain ⟨ta, ha, rest⟩ := Option.bind_eq_some_iff.mp encoded
    obtain ⟨tb, hb, rest⟩ := Option.bind_eq_some_iff.mp rest
    cases rest
    obtain ⟨va, hva, rest⟩ := Option.bind_eq_some_iff.mp evaluated
    obtain ⟨vb, hvb, rest⟩ := Option.bind_eq_some_iff.mp rest
    cases rest
    exact .add (encode_sound ast vars env read fp represents a ta va ha hva)
      (encode_sound ast vars env read fp represents b tb vb hb hvb)
  | mul a b =>
    obtain ⟨ta, ha, rest⟩ := Option.bind_eq_some_iff.mp encoded
    obtain ⟨tb, hb, rest⟩ := Option.bind_eq_some_iff.mp rest
    cases rest
    obtain ⟨va, hva, rest⟩ := Option.bind_eq_some_iff.mp evaluated
    obtain ⟨vb, hvb, rest⟩ := Option.bind_eq_some_iff.mp rest
    cases rest
    exact .mul (encode_sound ast vars env read fp represents a ta va ha hva)
      (encode_sound ast vars env read fp represents b tb vb hb hvb)
  | genPow | pow | sub | div | mod | fieldDiv | call | heapBuf | heapBufDyn |
    stackBuf | index | slice | listLit | listComp => cases encoded
termination_by e

/-- Validate one source equality by exact encoding and a finite equality derivation. -/
def validateAssertion (vars : VariableMap) (premises : List Equation)
    (stmt : Stmt) (proof : EqualityProof) : Bool :=
  match stmt with
  | .assertEq _ a b =>
    match encode vars a, encode vars b, proof.check premises with
    | some left, some right, some eq => decide (eq.left = left ∧ eq.right = right)
    | _, _, _ => false
  | _ => false

/-- Accepted source assertions hold whenever their variable map and executed-instruction premises hold. -/
theorem validateAssertion_sound (ast : Ast) (vars : VariableMap) (env : Env)
    (read : K → Option E) (fp : K) (premises : List Equation) (stmt : Stmt) (proof : EqualityProof)
    (represents : vars.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp)
    (checked : validateAssertion vars premises stmt proof = true) :
    Statement ast read env stmt (.next env) := by
  cases stmt with
  | assertEq line a b =>
    simp only [validateAssertion] at checked
    cases ha : encode vars a with
    | none => simp only [ha] at checked; contradiction
    | some left =>
      cases hb : encode vars b with
      | none => simp only [ha, hb] at checked; contradiction
      | some right =>
        cases hp : proof.check premises with
        | none => simp only [ha, hb, hp] at checked; contradiction
        | some eq =>
          simp only [ha, hb, hp, decide_eq_true_eq] at checked
          obtain ⟨x, hl, hr⟩ := proof.check_sound premises read fp valid eq hp
          have el := encode_sound ast vars env read fp represents a left x ha (checked.1 ▸ hl)
          have er := encode_sound ast vars env read fp represents b right x hb (checked.2 ▸ hr)
          exact .assertEq el er rfl
  | let_ | letTuple | assertNe | assertLt | call | hintWitness | letHintWitness | print |
    if_ | match_ | store | for_ | unroll | return_ | callIfNe => cases checked

end LeanVmSecurity.Recursion.Translation.Dsl
