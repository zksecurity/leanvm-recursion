/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Branches
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Membership

/-! Compositional complete source-body validation across actual VM prefixes and checked ordinary calls. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.Flow
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A finite source-flow certificate consumes actual instructions and returns through the exact ABI. -/
inductive Certificate where
  /-- Validate the remaining static source block and the complete final ABI-return fragment. -/
  | finish (size : Nat) (certificate : Range.Certificate)
  /-- Consume a nonjump bytecode prefix and check one source statement with its exact successor map. -/
  | step (code : List Instr) (clause : FrameClause) (rest : Certificate)
  /-- Execute an ordinary source call through its checked VM setup, callee and return. -/
  | call (certificate : RuntimeCallCertificate) (rest : Certificate)
  /-- Execute an untaken membership jump and preserve both exact source operands. -/
  | membership (certificate : MembershipCertificate) (rest : Certificate)
  /-- Select a statically determined branch without changing its lexical environment. -/
  | branch (rest : Certificate)
  /-- Check both runtime arms at their exact same-frame join, then restore the enclosing source environment. -/
  | runtimeBranch (setup : BranchCertificate) (join : Nat) (zeroArm nonzeroArm : Chunk.Certificate) (rest : Certificate)
  /-- Expand a complete static unroll with checked integer bounds. -/
  | unroll (rest : Certificate)

/-- A final source fragment retains the function's exact ABI and frame metadata. -/
def fragment (home : Compiler.Function) (start size : Nat) (body : List Stmt) : Compiler.Function :=
  { home with entry := start, size := size, source := { home.source with body := body } }

/-- Check a complete source continuation, retaining the exact caller frame across every ordinary call. -/
def check (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (home : Compiler.Function)
    (start : Nat) (map : FrameMap) (premises : List Equation) (bases : List Term) (body : List Stmt) :
    Certificate → Bool
  | .finish size certificate => Range.validateAt ast raw (fragment home start size body) map certificate
  | .step code clause certificate =>
    checkInterval (Range.program raw) start code && match body with
    | stmt :: rest => match checkFrameStep ast map (extendFacts start code premises bases).1 stmt clause with
      | none => false
      | some next => check ast raw home (start + code.length) next
          (extendFacts start code premises bases).1 (extendFacts start code premises bases).2 rest certificate
    | _ => false
  | .call call certificate => match body with
    | .call _ name args :: rest =>
      match checkRuntimeCall ast raw start map premises bases name args call with
      | none => false
      | some _ => check ast raw home (start + call.code.length + 1) map
          (call.facts start premises bases).1 (call.facts start premises bases).2 rest certificate
    | _ => false
  | .membership membership certificate => match body with
    | stmt :: rest => checkMembership ast raw start map premises bases stmt membership &&
        check ast raw home (start + membership.code.length + 1) map
          (membership.facts start premises bases).1 (membership.facts start premises bases).2 rest certificate
    | _ => false
  | .branch certificate => match body with
    | .if_ _ eq a b yes no _ :: rest => match map.integer ast a, map.integer ast b with
      | some x, some y => check ast raw home start map premises bases
          ((if (x == y) == eq then yes else no) ++ rest) certificate
      | _, _ => false
    | _ => false
  | .runtimeBranch setup join zeroCertificate nonzeroCertificate certificate => match body with
    | .if_ _ eq a b yes no false :: rest =>
      let established := setup.facts start premises bases
      match checkBranch ast raw start map premises bases a b setup with
      | none => false
      | some _ =>
        match Chunk.check ast raw (start + setup.code.length + 1) join map established.1 established.2
          (if eq then yes else no) zeroCertificate,
            Chunk.check ast raw setup.target join map established.1 established.2
          (if eq then no else yes) nonzeroCertificate with
        | some _, some _ => check ast raw home join map established.1 established.2 rest certificate
        | _, _ => false
    | _ => false
  | .unroll certificate => match body with
    | .unroll _ name lo hi inner :: rest => match map.integer ast lo, map.integer ast hi with
      | some l, some h => decide (l ≤ h) && check ast raw home start map premises bases
          (unrollBody name inner l (h - l) ++ rest) certificate
      | _, _ => false
    | _ => false

/-- Complete flow simulation exports source execution, every returned ABI value and the shorter exact caller continuation. -/
def Correct (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (home : Compiler.Function)
    (start : Nat) (map : FrameMap) (body : List Stmt) (premises : List Equation) (bases : List Term) : Prop :=
  ∀ {κ : Nat} (image : MemImage κ) (steps : Nat) (fp pc caller : K) (env : Env),
    map.Represents env image.read fp →
    (∀ eq ∈ premises, eq.Holds image.read fp) → (∀ term ∈ bases, BaseFact image.read fp term) →
    image.read fp = some (ofK pc) → image.read (fp * g) = some (ofK caller) →
    run (Range.program raw) image steps ⟨gpow start, fp⟩ = some (Regs.final (Range.program raw)) →
    ∃ actual output remaining, Block ast image.read env body (.returned actual) ∧
      valueTuple image.read fp (Range.results (2 + home.argumentCells) home.source.returns) = some output ∧
      List.Forall₂ (fun shape pair => Transfer image.read shape pair.1 pair.2) home.source.returns (actual.zip output) ∧
      actual.length = home.source.returns.length ∧ output.length = home.source.returns.length ∧ remaining < steps ∧
      run (Range.program raw) image remaining ⟨pc, caller⟩ = some (Regs.final (Range.program raw))

/-- Successful flow checking constructs source execution and the exact return continuation across checked calls. -/
theorem check_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (home : Compiler.Function)
    (certificate : Certificate) (start : Nat) (map : FrameMap) (premises : List Equation) (bases : List Term)
    (body : List Stmt) (checked : check ast raw home start map premises bases body certificate = true) :
    Correct ast raw home start map body premises bases := by
  induction certificate generalizing start map premises bases body with
  | finish size certificate =>
    intro κ image steps fp pc caller env represents valid baseValid savedPc savedFp execution
    obtain ⟨actual, output, source, tuple, transfers, widthX, widthY⟩ :=
      Range.validateAt_sound ast raw (fragment home start size body) map certificate checked
        image steps fp execution env represents
    obtain ⟨remaining, count, continuation⟩ := Range.exit_sound ast raw (fragment home start size body) map
      certificate checked image steps fp pc caller savedPc savedFp execution
    change steps = size + remaining at count
    have positive : 0 < size := by
      simp only [check, Range.validateAt, Bool.and_eq_true] at checked
      have length : (Range.linearCode raw (fragment home start size body)).length + 1 = size := by
        simpa only [fragment, beq_iff_eq] using checked.1.1.1.1.2
      omega
    exact ⟨actual, output, remaining, source, tuple, transfers, widthX, widthY, by omega, continuation⟩
  | step code clause certificate ih =>
    simp only [check, Bool.and_eq_true] at checked
    cases body with
    | nil => cases checked.2
    | cons stmt rest =>
      cases hs : checkFrameStep ast map (extendFacts start code premises bases).1 stmt clause with
      | none => simp only [hs] at checked; cases checked.2
      | some next =>
        simp only [hs] at checked
        intro κ image steps fp pc caller env represents valid baseValid savedPc savedFp execution
        have established := extendFacts_sound raw image start steps fp code premises bases valid baseValid checked.1 execution
        obtain ⟨middle, sourceStep, represented⟩ := checkFrameStep_sound ast map _ image.read fp env represents
          established.1 stmt clause next hs
        obtain ⟨before, fetched⟩ := checkInterval_sound (Range.program raw) start code checked.1
        obtain ⟨restSteps, count, _, suffix⟩ := linearPrefix_split (Range.program raw) image code start steps fp before fetched execution
        obtain ⟨actual, output, remaining, source, tuple, transfers, widthX, widthY, decrease, continuation⟩ :=
          ih (start + code.length) next _ _ rest checked.2 image restSteps fp pc caller middle represented
            established.1 established.2 savedPc savedFp suffix
        exact ⟨actual, output, remaining, .next sourceStep source, tuple, transfers, widthX, widthY, by omega, continuation⟩
  | call call certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      cases stmt <;> try cases checked
      rename_i line name args
      cases hc : checkRuntimeCall ast raw start map premises bases name args call with
      | none => simp only [check, hc] at checked; contradiction
      | some result =>
        simp only [check, hc] at checked
        intro κ image steps fp pc caller env represents valid baseValid savedPc savedFp execution
        obtain ⟨callee, values, restSteps, invocation, pointer, tuple, count, suffix⟩ :=
          checkRuntimeCall_sound ast raw start map premises bases name args call result.1 result.2 hc
            image fp env represents valid baseValid steps execution
        have interval : checkInterval (Range.program raw) start call.code = true := by
          obtain ⟨interval, _⟩ := guard_some hc
          exact interval
        have established := extendFacts_sound raw image start steps fp call.code premises bases valid baseValid interval execution
        obtain ⟨actual, output, remaining, source, tuple, transfers, widthX, widthY, decrease, continuation⟩ :=
          ih (start + call.code.length + 1) map _ _ rest checked image restSteps fp pc caller env represents
            established.1 established.2 savedPc savedFp suffix
        exact ⟨actual, output, remaining, .next (.call invocation) source, tuple, transfers, widthX, widthY, by omega, continuation⟩
  | membership membership certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      simp only [check, Bool.and_eq_true] at checked
      intro κ image steps fp pc caller env represents valid baseValid savedPc savedFp execution
      obtain ⟨equations, memberships, sourceStep, restSteps, count, suffix⟩ :=
        checkMembership_sound ast raw start map premises bases stmt membership checked.1
          image steps fp env represents valid baseValid execution
      obtain ⟨actual, output, remaining, source, tuple, transfers, widthX, widthY, decrease, continuation⟩ :=
        ih (start + membership.code.length + 1) map _ _ rest checked.2 image restSteps fp pc caller env represents
          equations memberships savedPc savedFp suffix
      exact ⟨actual, output, remaining, .next sourceStep source, tuple, transfers, widthX, widthY, by omega, continuation⟩
  | branch certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      cases stmt <;> try cases checked
      rename_i line eq a b yes no force
      cases hx : map.integer ast a <;> cases hy : map.integer ast b <;>
        try (simp only [check, hx, hy] at checked; contradiction)
      rename_i x y
      simp only [check, hx, hy] at checked
      intro κ image steps fp pc caller env represents valid baseValid savedPc savedFp execution
      have left := (map.integer_sound ast a env image.read fp represents) ▸ hx
      have right := (map.integer_sound ast b env image.read fp represents) ▸ hy
      obtain ⟨actual, output, remaining, source, tuple, transfers, widthX, widthY, decrease, continuation⟩ :=
        ih start map premises bases _ checked image steps fp pc caller env represents valid baseValid savedPc savedFp execution
      refine ⟨actual, output, remaining, ?_, tuple, transfers, widthX, widthY, decrease, continuation⟩
      rcases Block.append_cases _ rest (.returned actual) source with ⟨middle, arm, tail⟩ | ⟨values, same, arm⟩
      · exact .next (.ifConst left right arm) tail
      · cases same; exact .returned (.ifConst left right arm)
  | runtimeBranch setup join zeroCertificate nonzeroCertificate certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      cases stmt <;> try cases checked
      rename_i line eq a b yes no force
      cases force with
      | true => cases checked
      | false =>
        cases hb : checkBranch ast raw start map premises bases a b setup with
        | none => simp only [check, hb] at checked; contradiction
        | some comparison =>
          cases hz : Chunk.check ast raw (start + setup.code.length + 1) join map
              (setup.facts start premises bases).1 (setup.facts start premises bases).2
              (if eq then yes else no) zeroCertificate with
          | none => simp only [check, hb, hz] at checked; contradiction
          | some zeroMap =>
            cases hn : Chunk.check ast raw setup.target join map
                (setup.facts start premises bases).1 (setup.facts start premises bases).2
                (if eq then no else yes) nonzeroCertificate with
            | none => simp only [check, hb, hz, hn] at checked; contradiction
            | some nonzeroMap =>
              simp only [check, hb, hz, hn] at checked
              intro κ image steps fp pc caller env represents valid baseValid savedPc savedFp execution
              obtain ⟨equations, memberships, x, y, branchSteps, runtime, left, right, _, count, branchRun⟩ :=
                checkBranch_sound ast raw start map premises bases a b setup comparison.1 comparison.2 hb
                  image steps fp env represents valid baseValid execution
              have selected : ∃ middle armSteps,
                  Block ast image.read env (if decide (x = y) == eq then yes else no) (.next middle) ∧
                  armSteps ≤ branchSteps ∧
                  run (Range.program raw) image armSteps ⟨gpow join, fp⟩ = some (Regs.final (Range.program raw)) := by
                by_cases same : x = y
                · rw [ite_eq_left same] at branchRun
                  obtain ⟨middle, armSteps, source, _, decrease, continuation⟩ := Chunk.check_sound ast raw zeroCertificate
                    (start + setup.code.length + 1) join map zeroMap _ _ _ hz image branchSteps fp env represents equations memberships branchRun
                  refine ⟨middle, armSteps, ?_, decrease, continuation⟩
                  cases eq <;> simpa [same] using source
                · rw [ite_eq_right same] at branchRun
                  obtain ⟨middle, armSteps, source, _, decrease, continuation⟩ := Chunk.check_sound ast raw nonzeroCertificate
                    setup.target join map nonzeroMap _ _ _ hn image branchSteps fp env represents equations memberships branchRun
                  refine ⟨middle, armSteps, ?_, decrease, continuation⟩
                  cases eq <;> simpa [same] using source
              obtain ⟨middle, armSteps, arm, armCount, atJoin⟩ := selected
              obtain ⟨actual, output, remaining, source, tuple, transfers, widthX, widthY, decrease, continuation⟩ :=
                ih join map _ _ rest checked image armSteps fp pc caller env represents equations memberships savedPc savedFp atJoin
              exact ⟨actual, output, remaining, .next (.ifRuntime runtime left right arm) source,
                tuple, transfers, widthX, widthY, by omega, continuation⟩
  | unroll certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      cases stmt <;> try cases checked
      rename_i line name lo hi inner
      cases hl : map.integer ast lo <;> cases hh : map.integer ast hi <;>
        try (simp only [check, hl, hh] at checked; contradiction)
      rename_i l h
      simp only [check, hl, hh, Bool.and_eq_true, decide_eq_true_eq] at checked
      intro κ image steps fp pc caller env represents valid baseValid savedPc savedFp execution
      have low := (map.integer_sound ast lo env image.read fp represents) ▸ hl
      have high := (map.integer_sound ast hi env image.read fp represents) ▸ hh
      have width : l + (h - l) = h := Nat.add_sub_of_le checked.1
      obtain ⟨actual, output, remaining, source, tuple, transfers, widthX, widthY, decrease, continuation⟩ :=
        ih start map premises bases _ checked.2 image steps fp pc caller env represents valid baseValid savedPc savedFp execution
      refine ⟨actual, output, remaining, ?_, tuple, transfers, widthX, widthY, decrease, continuation⟩
      rcases Block.append_cases _ rest (.returned actual) source with ⟨middle, iterations, tail⟩ | ⟨values, same, iterations⟩
      · have loop := unrollBody_sound ast image.read name inner l (h - l) env (.next middle) iterations
        rw [width] at loop
        exact .next (.unroll low high checked.1 loop) tail
      · cases same
        have loop := unrollBody_sound ast image.read name inner l (h - l) env (.returned actual) iterations
        rw [width] at loop
        exact .returned (.unroll low high checked.1 loop)

end LeanVmSecurity.Recursion.Translation.Dsl.Flow
