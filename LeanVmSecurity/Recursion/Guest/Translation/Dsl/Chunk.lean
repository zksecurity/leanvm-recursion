/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Jumps

/-! Source fallthrough blocks expose exact VM join cutpoints without exporting arm-local bindings. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.Chunk
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A fallthrough certificate checks every source operation and reaches one exact join in the same frame. -/
inductive Certificate where
  /-- The current PC is already the checked join and the source block is empty. -/
  | done
  /-- An unconditional checked edge reaches the join after the source block finishes. -/
  | jump (certificate : JoinCertificate)
  /-- Check one source operation with a bound nonjump VM prefix. -/
  | step (code : List Instr) (clause : FrameClause) (rest : Certificate)
  /-- Check an ordinary source call and its actual return before continuing the arm. -/
  | call (certificate : RuntimeCallCertificate) (rest : Certificate)

/-- Validate a fallthrough source block and export its exact final frame-map interpretation. -/
def check (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (start target : Nat)
    (map : FrameMap) (premises : List Equation) (bases : List Term) (body : List Stmt) :
    Certificate → Option FrameMap
  | .done => do
    guard (start = target ∧ body.isEmpty)
    pure map
  | .jump certificate => do
    guard body.isEmpty
    guard (checkJoin raw start target premises bases certificate)
    pure map
  | .step code clause certificate => do
    guard (checkInterval (Range.program raw) start code)
    match body with
    | stmt :: rest =>
      let next ← checkFrameStep ast map (extendFacts start code premises bases).1 stmt clause
      check ast raw (start + code.length) target next
        (extendFacts start code premises bases).1 (extendFacts start code premises bases).2 rest certificate
    | _ => none
  | .call call certificate => match body with
    | .call _ name args :: rest => do
      let _ ← checkRuntimeCall ast raw start map premises bases name args call
      check ast raw (start + call.code.length + 1) target map
        (call.facts start premises bases).1 (call.facts start premises bases).2 rest certificate
    | _ => none

/-- A checked source arm reaches its precise VM join and supplies its scoped source outcome. -/
theorem check_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (certificate : Certificate)
    (start target : Nat) (map result : FrameMap) (premises : List Equation) (bases : List Term) (body : List Stmt)
    (checked : check ast raw start target map premises bases body certificate = some result)
    {κ : Nat} (image : MemImage κ) (steps : Nat) (fp : K) (env : Env)
    (represents : map.Represents env image.read fp)
    (valid : ∀ eq ∈ premises, eq.Holds image.read fp) (baseValid : ∀ term ∈ bases, BaseFact image.read fp term)
    (execution : run (Range.program raw) image steps ⟨gpow start, fp⟩ = some (Regs.final (Range.program raw))) :
    ∃ middle remaining, Block ast image.read env body (.next middle) ∧ result.Represents middle image.read fp ∧
      remaining ≤ steps ∧ run (Range.program raw) image remaining ⟨gpow target, fp⟩ = some (Regs.final (Range.program raw)) := by
  induction certificate generalizing start map premises bases body steps env with
  | done =>
    simp only [check] at checked
    obtain ⟨⟨same, empty⟩, selected⟩ := guard_some checked
    have nil : body = [] := List.isEmpty_iff.mp empty
    subst body
    subst target
    cases selected
    exact ⟨env, steps, .nil, represents, Nat.le_refl _, execution⟩
  | jump certificate =>
    simp only [check] at checked
    obtain ⟨empty, rest⟩ := guard_some checked
    obtain ⟨edge, selected⟩ := guard_some rest
    have nil : body = [] := List.isEmpty_iff.mp empty
    subst body
    cases selected
    obtain ⟨remaining, count, continuation⟩ := checkJoin_sound raw start target premises bases certificate edge
      image fp steps valid baseValid execution
    exact ⟨env, remaining, .nil, represents, by omega, continuation⟩
  | step code clause certificate ih =>
    cases body with
    | nil =>
      cases h : checkInterval (Range.program raw) start code <;>
        simp only [check, h] at checked <;> cases checked
    | cons stmt rest =>
      obtain ⟨interval, restChecked⟩ := guard_some checked
      obtain ⟨next, stepChecked, tailChecked⟩ := Option.bind_eq_some_iff.mp restChecked
      have established := extendFacts_sound raw image start steps fp code premises bases valid baseValid interval execution
      obtain ⟨middle, sourceStep, represented⟩ := checkFrameStep_sound ast map _ image.read fp env represents
        established.1 stmt clause next stepChecked
      obtain ⟨before, fetched⟩ := checkInterval_sound (Range.program raw) start code interval
      obtain ⟨restSteps, count, _, suffix⟩ := linearPrefix_split (Range.program raw) image code start steps fp before fetched execution
      obtain ⟨finalEnv, remaining, source, finalMap, decrease, continuation⟩ := ih (start + code.length) next _ _ rest
        tailChecked restSteps middle represented established.1 established.2 suffix
      exact ⟨finalEnv, remaining, .next sourceStep source, finalMap, by omega, continuation⟩
  | call call certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      cases stmt <;> try cases checked
      rename_i line name args
      simp only [check] at checked
      obtain ⟨calleeResult, callChecked, tailChecked⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨callee, values, restSteps, invocation, pointer, tuple, count, suffix⟩ :=
        checkRuntimeCall_sound ast raw start map premises bases name args call calleeResult.1 calleeResult.2 callChecked
          image fp env represents valid baseValid steps execution
      have interval : checkInterval (Range.program raw) start call.code = true := by
        obtain ⟨interval, _⟩ := guard_some callChecked
        exact interval
      have established := extendFacts_sound raw image start steps fp call.code premises bases valid baseValid interval execution
      obtain ⟨finalEnv, remaining, source, finalMap, decrease, continuation⟩ := ih (start + call.code.length + 1) map _ _ rest
        tailChecked restSteps env represents established.1 established.2 suffix
      exact ⟨finalEnv, remaining, .next (.call invocation) source, finalMap, by omega, continuation⟩

end LeanVmSecurity.Recursion.Translation.Dsl.Chunk
