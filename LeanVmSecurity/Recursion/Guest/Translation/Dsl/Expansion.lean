/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FrameCheck

/-! Certified Const specialization and static-unroll expansion with lexical bindings preserved. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Specialization observes only caller-side integer readings and static shapes. -/
theorem specializeBody_congr (ast : Ast) (left right : Env) (same : StaticAgreement left right)
    (params : List Param) (args : List Expr) (body : List Stmt) :
    specializeBody ast left params args body = specializeBody ast right params args body := by
  induction params generalizing args body with
  | nil => cases args <;> rfl
  | cons param params ih =>
    cases args with
    | nil => rcases param with ⟨name, kind⟩; cases kind <;> rfl
    | cons arg args =>
      rcases param with ⟨name, kind⟩
      cases kind with
      | runtime shape => exact ih args body
      | const =>
        simp only [specializeBody, constArgument_congr ast left right same arg]
        cases constArgument ast right arg with
        | none => rfl
        | some replacement => exact ih args (substituteBlock name replacement body)

/-- Specialize from compiler descriptors without reading runtime cells or evaluating hint implementations. -/
def FrameMap.specialize (map : FrameMap) (ast : Ast) (params : List Param) (args : List Expr)
    (body : List Stmt) : Option (List Stmt) :=
  specializeBody ast (map.environment (fun _ => none) 1) params args body

/-- Computable specialization is the specialization used by the actual source invocation. -/
theorem FrameMap.specialize_sound (map : FrameMap) (ast : Ast) (params : List Param) (args : List Expr)
    (body : List Stmt) (env : Env) (read : K → Option E) (fp : K)
    (represents : map.Represents env read fp) :
    map.specialize ast params args body = specializeBody ast env params args body := by
  apply specializeBody_congr
  have same := map.staticAgreement (fun _ => none) read 1 fp
  constructor
  · intro name
    rw [represents name, ← map.lookup_environment]
    exact same.1 name
  · intro name
    rw [represents name, ← map.lookup_environment]
    exact same.2 name

/-- A block firstRun either falls through to the restRun or returns before that restRun executes. -/
theorem Block.append_cases {ast : Ast} {read : K → Option E} {env : Env}
    (first rest : List Stmt) (out : Outcome) (execution : Block ast read env (first ++ rest) out) :
    (∃ middle, Block ast read env first (.next middle) ∧ Block ast read middle rest out) ∨
      (∃ values, out = .returned values ∧ Block ast read env first (.returned values)) := by
  induction first generalizing env with
  | nil => exact .inl ⟨env, .nil, execution⟩
  | cons stmt first ih =>
    cases execution with
    | next step tail =>
      rcases ih tail with ⟨middle, firstRun, restRun⟩ | ⟨values, same, firstRun⟩
      · exact .inl ⟨middle, .next step firstRun, restRun⟩
      · exact .inr ⟨values, same, .next step firstRun⟩
    | returned step => exact .inr ⟨_, rfl, .returned step⟩

/-- A successful fallthrough prefix composes with the exact remaining source block. -/
theorem Block.append_next {ast : Ast} {read : K → Option E} {env middle : Env}
    {first rest : List Stmt} {out : Outcome} (firstRun : Block ast read env first (.next middle))
    (suffix : Block ast read middle rest out) : Block ast read env (first ++ rest) out := by
  induction first generalizing env with
  | nil => cases firstRun; exact suffix
  | cons statement first ih =>
    cases firstRun with
    | next step tail => exact .next step (ih tail)

/-- Expand a static unroll by textual counter substitution, preserving statement order and bindings. -/
def unrollBody (name : String) (body : List Stmt) : Nat → Nat → List Stmt
  | _, 0 => []
  | lo, count + 1 => substituteBlock name (.lit lo) body ++ unrollBody name body (lo + 1) count

/-- Executing an expanded unroll proves the source unroll, including returns from an iteration. -/
theorem unrollBody_sound (ast : Ast) (read : K → Option E) (name : String) (body : List Stmt)
    (lo count : Nat) (env : Env) (out : Outcome)
    (execution : Block ast read env (unrollBody name body lo count) out) :
    Unroll ast read env name body lo (lo + count) out := by
  induction count generalizing lo env with
  | zero =>
    cases execution
    exact .done
  | succ count ih =>
    rcases Block.append_cases _ _ out execution with ⟨middle, firstRun, restRun⟩ | ⟨values, same, firstRun⟩
    · have next := ih (lo + 1) middle restRun
      have bound : lo < lo + (count + 1) := by omega
      have high : lo + 1 + count = lo + (count + 1) := by omega
      rw [high] at next
      exact Unroll.step bound firstRun next
    · subst out
      exact .returned (by omega) firstRun

/-- Check a statically bounded unroll's expanded block using exact compiler frame maps. -/
def checkFrameUnroll (ast : Ast) (premises : List Equation) (map : FrameMap)
    (name : String) (lo hi : Expr) (body : List Stmt) (clauses : List FrameClause) : Option FrameMap := do
  let l ← map.integer ast lo
  let h ← map.integer ast hi
  guard (l ≤ h)
  checkFrameBlock ast premises map (unrollBody name body l (h - l)) clauses

/-- Accepted unroll checking executes each substituted body and exports its exact final bindings. -/
theorem checkFrameUnroll_sound (ast : Ast) (premises : List Equation) (map : FrameMap)
    (read : K → Option E) (fp : K) (env : Env) (represents : map.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (line : Nat) (name : String)
    (lo hi : Expr) (body : List Stmt) (clauses : List FrameClause) (result : FrameMap)
    (checked : checkFrameUnroll ast premises map name lo hi body clauses = some result) :
    ∃ next, Statement ast read env (.unroll line name lo hi body) (.next next) ∧
      result.Represents next read fp := by
  obtain ⟨l, hl, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨h, hh, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨order, checked⟩ := guard_some rest
  obtain ⟨next, expanded, final⟩ := checkFrameBlock_sound ast premises read fp valid _ clauses map result env represents checked
  have unrolled := unrollBody_sound ast read name body l (h - l) env (.next next) expanded
  have high : l + (h - l) = h := Nat.add_sub_of_le order
  rw [high] at unrolled
  exact ⟨next, .unroll ((map.integer_sound ast lo env read fp represents) ▸ hl)
    ((map.integer_sound ast hi env read fp represents) ▸ hh) order unrolled, final⟩

end LeanVmSecurity.Recursion.Translation.Dsl
