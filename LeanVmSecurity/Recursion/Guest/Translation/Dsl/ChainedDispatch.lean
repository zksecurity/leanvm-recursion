/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.InlineDispatch

/-! Chained inline dispatch checks every arm once and retains the original next-table footer. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.ChainedDispatch
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A returned inline arm exports its exact cursor, values and established fixed-image facts. -/
structure Returned where
  /-- The first instruction after the complete inline body. -/
  stop : Nat
  /-- Every original returned value, in order. -/
  terms : List ValueTerm
  /-- Exact established equations at the returned cursor. -/
  equations : List Equation
  /-- Exact established base-field facts at the returned cursor. -/
  bases : List Term

/-- A footer either joins after the whole chain or directly selects the next original table. -/
inductive Footer where
  /-- The final dispatch reaches an exact common physical successor. -/
  | join (edge : InlineDispatch.Edge)
  /-- An intermediate dispatch retains its original next-table jump. -/
  | dispatch (copies : List Instr) (setup : InlineDispatch.Certificate)

/-- Every footer retains the complete original result-copy prefix. -/
def Footer.code : Footer → List Instr
  | .join edge => edge.code
  | .dispatch code _ => code

/-- One arm retains its original inline parameters, returned bindings and physical footer. -/
structure Arm where
  /-- Original inline parameters are independently checked in the current caller scope. -/
  parameters : List InlineParameterEvidence
  /-- Every returned result agrees with its common source destination. -/
  results : List ValueEvidence
  /-- The actual footer reaches the next table or the final exact join. -/
  footer : Footer

/-- Each source match has one finite family of checked original inline arms. -/
structure Stage where
  /-- Every original arm begins at this exact compiler-exported cursor. -/
  target : Nat → Nat
  /-- Common result destinations retain their original physical cells. -/
  bindings : List Compiler.FrameBinding
  /-- All original arms must produce this same symbolic caller scope. -/
  next : FrameMap
  /-- Each original arm has independent parameter, result and footer evidence. -/
  arm : Nat → Arm

/-- Final chain facts retain only common checked result reads and the exact caller scope. -/
structure Result where
  /-- The final symbolic caller environment. -/
  map : FrameMap
  /-- Established common equations after the entire chain. -/
  equations : List Equation

/-- A body checker is indexed by the source stage and original arm without duplicating later stages. -/
abbrev BodyChecker := Nat → Nat → Nat → FrameMap → List Equation → List Term → List Stmt → Option Returned

/-- An intermediate footer checks the exact next selector, original table and unchanged caller frame. -/
def Footer.check (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (join : Nat)
    (start : Nat) (map : FrameMap) (premises : List Equation) (bases : List Term)
    (stages : List Stage) (statements : List Stmt) : Footer → Bool
  | .join edge => stages.isEmpty && statements.isEmpty && edge.check raw start join premises bases
  | .dispatch code setup => match stages, statements with
    | next :: _, .match_ _ _ expression arms :: _ =>
      checkInterval (Range.program raw) start code &&
        InlineDispatch.check ast raw (start + code.length) map
          (extendFacts start code premises bases).1 expression arms.length setup &&
        (List.range arms.length).all (fun i => setup.target i == next.target i)
    | _, _ => false

/-- Check all original arms before exposing the common next source stage. -/
def check (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (body : BodyChecker) (join : Nat) :
    Nat → FrameMap → List Equation → List Term → List Stage → List Stmt → Option Result
  | _, map, premises, _, [], [] => some ⟨map, premises⟩
  | index, map, premises, bases, stage :: stages, .match_ _ selected _ arms :: statements => do
    let names ← InlineDispatch.names selected
    guard (arms.zipIdx.all fun (arm, i) => (do
      let .call name args := arm | none
      let f ← ast.function name
      guard f.inline
      let formal ← checkInlineParameters ast map premises f.params args (stage.arm i).parameters
      let specialized ← map.specialize ast f.params args f.body
      let actual ← body index i (stage.target i) formal premises bases specialized
      guard (actual.terms.length = f.returns.length)
      guard ((stage.arm i).footer.check ast raw join actual.stop stage.next actual.equations actual.bases stages statements)
      let facts := extendFacts actual.stop (stage.arm i).footer.code actual.equations actual.bases
      let next ← checkInlineResults facts.1 map names actual.terms stage.bindings (stage.arm i).results
      guard (next = stage.next)
      pure () : Option Unit).isSome)
    check ast raw body join (index + 1) stage.next (premises ++ inlineResultFacts stage.bindings) bases stages statements
  | _, _, _, _, _, _ => none

/-- Entry to a stage has already selected an original arm using the exact source selector. -/
def Entry (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) {κ : Nat} (image : MemImage κ)
    (fp : K) (env : Env) (steps join : Nat) : List Stage → List Stmt → Prop
  | [], [] => run (Range.program raw) image steps ⟨gpow join, fp⟩ = some (Regs.final (Range.program raw))
  | stage :: _, .match_ _ _ expression arms :: _ => ∃ i, i < arms.length ∧
      Eval ast image.read env expression (.scalar (ofK (gpow i))) ∧
      run (Range.program raw) image steps ⟨gpow (stage.target i), fp⟩ = some (Regs.final (Range.program raw))
  | _, _ => False

/-- Returned-body correctness retains every source assertion and the exact same-frame suffix. -/
def BodySound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (body : BodyChecker) : Prop :=
  ∀ index arm start map premises bases statements actual,
    body index arm start map premises bases statements = some actual →
    ∀ {κ : Nat} (image : MemImage κ), κ ≤ maxLogMem → GlobalInitialization.Facts raw image.read →
    ∀ steps fp env, map.Represents env image.read fp →
    (∀ equation ∈ premises, equation.Holds image.read fp) →
    (∀ term ∈ bases, BaseFact image.read fp term) →
    run (Range.program raw) image steps ⟨gpow start, fp⟩ = some (Regs.final (Range.program raw)) →
    ∃ values remaining, Block ast image.read env statements (.returned values) ∧
      valueTuple image.read fp actual.terms = some values ∧ remaining ≤ steps ∧
      (∀ equation ∈ actual.equations, equation.Holds image.read fp) ∧
      (∀ term ∈ actual.bases, BaseFact image.read fp term) ∧
      run (Range.program raw) image remaining ⟨gpow actual.stop, fp⟩ = some (Regs.final (Range.program raw))

/-- Every accepted footer checks its complete original nonjump result-copy prefix. -/
theorem Footer.interval (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (join start : Nat)
    (map : FrameMap) (premises : List Equation) (bases : List Term) (stages : List Stage)
    (statements : List Stmt) (footer : Footer)
    (checked : footer.check ast raw join start map premises bases stages statements = true) :
    checkInterval (Range.program raw) start footer.code = true := by
  cases footer with
  | join edge =>
    simp only [Footer.check, Bool.and_eq_true] at checked
    exact edge.interval raw start join premises bases checked.2
  | dispatch code setup =>
    cases stages with
    | nil => cases checked
    | cons stage stages =>
      cases statements with
      | nil => cases checked
      | cons statement statements =>
        cases statement <;> try cases checked
        simp only [Footer.check, Bool.and_eq_true] at checked
        exact checked.1.1

/-- A checked footer enters the next selected original arm or the final exact common successor. -/
theorem Footer.sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (join start : Nat)
    (map : FrameMap) (premises : List Equation) (bases : List Term) (stages : List Stage)
    (statements : List Stmt) (footer : Footer)
    (checked : footer.check ast raw join start map premises bases stages statements = true)
    {κ : Nat} (image : MemImage κ) (memoryBound : κ ≤ maxLogMem)
    (initialized : GlobalInitialization.Facts raw image.read) (steps : Nat) (fp : K) (env : Env)
    (represented : map.Represents env image.read fp)
    (valid : ∀ equation ∈ premises, equation.Holds image.read fp)
    (baseValid : ∀ term ∈ bases, BaseFact image.read fp term)
    (execution : run (Range.program raw) image steps ⟨gpow start, fp⟩ = some (Regs.final (Range.program raw))) :
    ∃ remaining, remaining ≤ steps ∧ Entry ast raw image fp env remaining join stages statements := by
  cases footer with
  | join edge =>
    simp only [Footer.check, Bool.and_eq_true] at checked
    have hs := List.isEmpty_iff.mp checked.1.1
    have hb := List.isEmpty_iff.mp checked.1.2
    subst stages
    subst statements
    exact edge.sound raw start join premises bases checked.2 image fp steps valid baseValid execution
  | dispatch code setup =>
    cases stages with
    | nil => cases checked
    | cons stage stages =>
      cases statements with
      | nil => cases checked
      | cons statement statements =>
        cases statement <;> try cases checked
        rename_i line selected expression arms
        simp only [Footer.check, Bool.and_eq_true] at checked
        obtain ⟨⟨interval, dispatchChecked⟩, targets⟩ := checked
        have facts := extendFacts_sound raw image start steps fp code premises bases valid baseValid interval execution
        obtain ⟨before, fetched⟩ := checkInterval_sound (Range.program raw) start code interval
        obtain ⟨atFooter, count, _, suffix⟩ := linearPrefix_split (Range.program raw) image code start steps fp before fetched execution
        obtain ⟨i, remaining, inside, selector, jumpCount, continuation⟩ :=
          InlineDispatch.sound ast raw (start + code.length) map (extendFacts start code premises bases).1
            expression arms.length setup dispatchChecked image memoryBound initialized atFooter fp env represented facts.1 suffix
        have same : setup.target i = stage.target i := by
          exact beq_iff_eq.mp (List.all_eq_true.mp targets i (List.mem_range.mpr inside))
        refine ⟨remaining, by omega, i, inside, selector, ?_⟩
        simpa only [same] using continuation

/-- Every accepted finite dispatch chain executes its original source matches on the identical memory image. -/
theorem sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (body : BodyChecker)
    (bodySound : BodySound ast raw body) (join index : Nat) (map : FrameMap)
    (premises : List Equation) (bases : List Term) (stages : List Stage) (statements : List Stmt)
    (result : Result) (checked : check ast raw body join index map premises bases stages statements = some result)
    {κ : Nat} (image : MemImage κ) (memoryBound : κ ≤ maxLogMem)
    (initialized : GlobalInitialization.Facts raw image.read) (steps : Nat) (fp : K) (env : Env)
    (represented : map.Represents env image.read fp)
    (valid : ∀ equation ∈ premises, equation.Holds image.read fp)
    (baseValid : ∀ term ∈ bases, BaseFact image.read fp term)
    (entry : Entry ast raw image fp env steps join stages statements) :
    ∃ final remaining, Block ast image.read env statements (.next final) ∧
      result.map.Represents final image.read fp ∧ remaining ≤ steps ∧
      (∀ equation ∈ result.equations, equation.Holds image.read fp) ∧
      run (Range.program raw) image remaining ⟨gpow join, fp⟩ = some (Regs.final (Range.program raw)) := by
  induction stages generalizing index map premises statements env steps result with
  | nil =>
    cases statements <;> cases checked
    exact ⟨env, steps, .nil, represented, Nat.le_refl _, valid, entry⟩
  | cons stage stages ih =>
    cases statements with
    | nil => cases checked
    | cons statement statements =>
      cases statement <;> try cases checked
      rename_i line selected expression arms
      obtain ⟨names, namesChecked, tail⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨armsChecked, restChecked⟩ := guard_some tail
      obtain ⟨i, inside, selector, execution⟩ := entry
      let arm := arms[i]
      have foundArm : arms[i]? = some arm := List.getElem?_eq_some_iff.mpr ⟨inside, rfl⟩
      have selectedChecked := List.all_eq_true.mp armsChecked (arm, i) (List.mem_zipIdx_iff_getElem?.mpr foundArm)
      obtain ⟨token, armChecked⟩ := Option.isSome_iff_exists.mp selectedChecked
      cases token
      dsimp only at armChecked
      cases armShape : arm <;> rw [armShape] at armChecked <;> try cases armChecked
      rename_i name args
      rw [armShape] at foundArm
      obtain ⟨f, found, tail⟩ := Option.bind_eq_some_iff.mp armChecked
      obtain ⟨inline, tail⟩ := guard_some tail
      obtain ⟨formal, parametersChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨specialized, specializedChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨actual, bodyChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨width, tail⟩ := guard_some tail
      obtain ⟨footerChecked, tail⟩ := guard_some tail
      obtain ⟨boundMap, resultsChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨sameMap, _⟩ := guard_some tail
      subst boundMap
      obtain ⟨formalEnv, parametersSource, formalRepresented⟩ := checkInlineParameters_sound ast map premises
        image.read fp env represented valid f.params args (stage.arm i).parameters formal parametersChecked
      obtain ⟨values, returnedSteps, source, tuple, decrease, equations, memberships, suffix⟩ :=
        bodySound index i (stage.target i) formal premises bases specialized actual bodyChecked
          image memoryBound initialized steps fp formalEnv formalRepresented valid baseValid execution
      have valuesWidth : values.length = f.returns.length :=
        (valueTuple_length image.read fp actual.terms values tuple).trans width
      have invocation : Invoke ast image.read env name args values := .body found (inline ▸ parametersSource)
        ((map.specialize_sound ast f.params args f.body env image.read fp represented) ▸ specializedChecked)
        source (by simp only [inline, ↓reduceIte]) valuesWidth valuesWidth
      have interval := (stage.arm i).footer.interval ast raw join actual.stop stage.next actual.equations actual.bases stages statements footerChecked
      have copied := extendFacts_sound raw image actual.stop returnedSteps fp (stage.arm i).footer.code
        actual.equations actual.bases equations memberships interval suffix
      obtain ⟨_, middle, bindings, nextRepresents⟩ := checkInlineResults_sound ast _ image.read fp copied.1 names
        actual.terms stage.bindings (stage.arm i).results map stage.next env represented values tuple resultsChecked
      obtain ⟨nextSteps, footerCount, nextEntry⟩ := (stage.arm i).footer.sound ast raw join actual.stop
        stage.next actual.equations actual.bases stages statements footerChecked image memoryBound initialized
        returnedSteps fp middle nextRepresents equations memberships suffix
      have joinedFacts : ∀ equation ∈ premises ++ inlineResultFacts stage.bindings, equation.Holds image.read fp := by
        intro equation member
        rcases List.mem_append.mp member with old | current
        · exact valid equation old
        · exact inlineResultFacts_sound _ map names actual.terms stage.bindings (stage.arm i).results stage.next resultsChecked
            image.read fp copied.1 equation current
      have step : Statement ast image.read env (.match_ line selected expression arms) (.next middle) :=
        .match_ selector foundArm (.call invocation)
          (InlineDispatch.targets_sound ast image.read selected names namesChecked env middle values bindings)
      obtain ⟨final, remaining, restSource, finalRepresented, count, finalFacts, continuation⟩ :=
        ih (index + 1) stage.next _ statements result restChecked nextSteps middle nextRepresents joinedFacts nextEntry
      exact ⟨final, remaining, .next step restSource, finalRepresented, by omega, finalFacts, continuation⟩

end LeanVmSecurity.Recursion.Translation.Dsl.ChainedDispatch
