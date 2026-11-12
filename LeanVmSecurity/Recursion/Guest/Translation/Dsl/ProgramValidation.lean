/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractRegistry

/-! Whole-program validation composes checked contracts with main's exact source trace from the initial registers. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.ProgramValidation
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- The initial VM registers fix main's exact frame independently of all memory advice. -/
def initialFacts : List Equation := [⟨.frame 1, .constant 1⟩]

/-- The initial frame-origin equation holds at the actual initial register pair. -/
theorem initialFacts_sound (read : K → Option E) : ∀ equation ∈ initialFacts, equation.Holds read 1 := by
  intro equation member
  obtain rfl := List.mem_singleton.mp member
  refine ⟨1, ?_, rfl⟩
  change some (ofK (1 * 1)) = some (1 : E)
  rw [one_mul]
  exact congrArg some CompPoly.Extension.Ext.ofBase_one

/-- A complete program certificate supplies ordered contracts and main's exact final allocation environment. -/
structure Certificate where
  /-- Every ordinary and recursive helper is checked before its callers. -/
  contracts : List ContractRegistry.Entry
  /-- Every original main statement preceding its final bare return. -/
  statements : List Stmt
  /-- The original final return's source identity. -/
  returnLine : Nat
  /-- The source trace includes main's actual initialization at frame one. -/
  main : SourceTrace.Certificate

/-- Checked main execution retains its final source environment, exact physical frame and public-input cells. -/
def BoundMain (ast : Ast) (read : K → Option E) (input : PublicInput) (map : FrameMap) : Prop :=
  ∃ main statements line env, ast.function "main" = some main ∧ main.params = [] ∧ main.returns = [] ∧
    main.body = statements ++ [.return_ line []] ∧ Block ast read [] statements (.next env) ∧
    map.Represents env read 1 ∧ read (gpow 0) = some input.word0 ∧ read (gpow 1) = some input.word1

/-- Exact final bindings reconstruct the original source main without changing the source execution relation. -/
theorem BoundMain.main (ast : Ast) (read : K → Option E) (input : PublicInput) (map : FrameMap)
    (bound : BoundMain ast read input map) : Main ast read := by
  obtain ⟨main, statements, line, env, found, parameters, returns, body, source, _, _, _⟩ := bound
  have complete : Block ast read [] main.body (.returned []) := by
    rw [body]
    exact Block.append_next source (.returned (.return_ .nil))
  refine Invoke.body found ?_ ?_ complete ?_ ?_ ?_
  · rw [parameters]
    exact .nil
  · rw [parameters]
    rfl
  · rw [returns]
    split <;> first | rfl | exact .nil
  · rw [returns]
    rfl
  · rw [returns]
    rfl

/-- Check initialization and complete contracts before retaining main's exact allocation map and demanded-read facts. -/
def checkDetailed (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (certificate : Certificate) :
    Option (FrameMap × List Equation) := do
  let main ← ast.function "main"
  guard (main.params.isEmpty && main.returns.isEmpty)
  guard (SyntaxEquality.statements main.body (certificate.statements ++ [.return_ certificate.returnLine []]))
  guard (checkInterval (Range.program raw) 0 (GlobalInitialization.initialCode raw))
  let state ← ContractRegistry.check ast raw ⟨#[], #[]⟩ certificate.contracts
  let result ← SourceTrace.check ast raw state.functions state.loops 0 [] initialFacts [] certificate.statements certificate.main
  guard (result.terms.isEmpty)
  let map ← result.finalMap
  pure (map, result.equations)

/-- Whole-program acceptance exports the original exact frame-one allocation map. -/
def check (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (certificate : Certificate) : Option FrameMap := do
  pure (← checkDetailed ast raw certificate).1

/-- Whole-program acceptance retains a successful checked source environment rather than an unbound image witness. -/
def validate (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (certificate : Certificate) : Bool :=
  (check ast raw certificate).isSome

/-- Both the final environment and retained read equations hold on the original public-input execution. -/
theorem checkDetailed_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (certificate : Certificate)
    (detail : FrameMap × List Equation) (checked : checkDetailed ast raw certificate = some detail)
    (input : PublicInput) (trace : Trace (Range.program raw))
    (valid : ValidExecution (Range.program raw) input trace) : BoundMain ast trace.image.read input detail.1 ∧
      ∀ equation ∈ detail.2, equation.Holds trace.image.read 1 := by
  obtain ⟨main, found, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨signature, checked⟩ := guard_some checked
  have signature : main.params = [] ∧ main.returns = [] := by
    simpa only [Bool.and_eq_true, List.isEmpty_iff] using signature
  obtain ⟨body, checked⟩ := guard_some checked
  have body := (SyntaxEquality.statements_iff _ _).mp body
  obtain ⟨initialized, checked⟩ := guard_some checked
  obtain ⟨state, registered, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨result, sourceChecked, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨_, checked⟩ := guard_some checked
  obtain ⟨map, finalMap, finished⟩ := Option.bind_eq_some_iff.mp checked
  cases finished
  have sound := ContractRegistry.check_sound ast raw certificate.contracts ⟨#[], #[]⟩ state
    (by constructor <;> intro contract member <;> cases member) registered
  have execution : run (Range.program raw) trace.image trace.steps ⟨gpow 0, 1⟩ =
      some (Regs.final (Range.program raw)) := valid.2
  have globals := GlobalInitialization.established raw initialized trace.image trace.steps execution
  obtain ⟨outcome, _, source, matched, _, equations, _⟩ :=
    SourceTrace.check_sound ast raw state.functions state.loops sound.1 sound.2 certificate.main
      0 [] initialFacts [] certificate.statements result sourceChecked trace.image valid.1.2.1 globals trace.steps 1 []
      (by intro name; rfl) (initialFacts_sound trace.image.read) (by intro term member; cases member) execution
  obtain ⟨env, rfl, represented⟩ : ∃ env, outcome = .next env ∧ map.Represents env trace.image.read 1 := by
    simpa only [SourceTrace.Result.Holds, finalMap] using matched
  exact ⟨⟨main, certificate.statements, certificate.returnLine, env, found, signature.1, signature.2, body,
    source, represented, valid.1.2.2.1, valid.1.2.2.2⟩, equations⟩

/-- Every checked final environment belongs to the original main execution at the actual public-input run. -/
theorem check_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (certificate : Certificate)
    (map : FrameMap) (checked : check ast raw certificate = some map)
    (input : PublicInput) (trace : Trace (Range.program raw))
    (valid : ValidExecution (Range.program raw) input trace) : BoundMain ast trace.image.read input map := by
  obtain ⟨detail, accepted, checked⟩ := Option.bind_eq_some_iff.mp checked
  cases checked
  exact (checkDetailed_sound ast raw certificate detail accepted input trace valid).1

/-- Accepted whole-program checking reconstructs main on the same image for every valid public-input execution. -/
theorem validate_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (certificate : Certificate)
    (checked : validate ast raw certificate = true) (input : PublicInput) (trace : Trace (Range.program raw))
    (valid : ValidExecution (Range.program raw) input trace) : Main ast trace.image.read := by
  obtain ⟨map, accepted⟩ := Option.isSome_iff_exists.mp checked
  exact BoundMain.main ast trace.image.read input map (check_sound ast raw certificate map accepted input trace valid)

end LeanVmSecurity.Recursion.Translation.Dsl.ProgramValidation
