/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.ChildSplitCall

/-! The actual encoding branch and calls preserve the original coverage pointer and split counts. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option smartUnfolding false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.ChildEncoding
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The three selector instructions immediately precede the actual encoding branch. -/
def selector : List Instr := (ChildSplitCall.resultsRaw.toList.drop 3 |>.take 3).map (·.instruction)

/-- Every selector instruction has its exact physical nonjump fetch. -/
theorem selector_fetched (index : Nat) (instruction : Instr) (found : selector[index]? = some instruction) :
    Pinned.program.fetch (gpow (58504 + index)) = some instruction ∧ instruction.opcode ≠ .jump := by
  have bound : index < 3 := (List.getElem?_eq_some_iff.mp found).1
  have alternatives : index = 0 ∨ index = 1 ∨ index = 2 := by omega
  rcases alternatives with rfl | rfl | rfl
  · cases found
    exact ⟨ChildPath.control_fetch _ _ ChildSplitCall.results_member 3 (.set 40 2 0 0) rfl, by decide⟩
  · cases found
    exact ⟨ChildPath.control_fetch _ _ ChildSplitCall.results_member 4 (.xor 39 40 41) rfl, by decide⟩
  · cases found
    exact ⟨ChildPath.control_fetch _ _ ChildSplitCall.results_member 5 (.set 42 1396388724405431612 0 0) rfl, by decide⟩

/-- An actual zero-condition jump consumes one transition and retains its successful fallthrough. -/
theorem untaken_split {κ : Nat} (prog : Program) (image : MemImage κ) (pc fp : K) (steps : Nat)
    (c d f : K) (notFinal : (⟨pc, fp⟩ : Regs K) ≠ Regs.final prog)
    (fetched : prog.fetch pc = some (.jump c d f))
    (condition : image.read (fp * c) = some 0)
    (execution : run prog image steps ⟨pc, fp⟩ = some (Regs.final prog)) :
    ∃ remaining, steps = remaining + 1 ∧
      run prog image remaining (Regs.next ⟨pc, fp⟩) = some (Regs.final prog) := by
  cases steps with
  | zero => exact False.elim (notFinal (Option.some.inj execution))
  | succ steps =>
    rw [run_succ_of_ne notFinal] at execution
    obtain ⟨next, head, tail⟩ := Option.bind_eq_some_iff.mp execution
    have entered := executeJump_untaken image.read ⟨pc, fp⟩ next c d f condition (execute_of_step fetched head)
    subst next
    exact ⟨steps, rfl, tail⟩

/-- The actual selector reaches one of the two encoding calls after exactly four transitions. -/
theorem select_of_run {κ : Nat} (image : MemImage κ) (steps : Nat) (fp : K)
    (frame : image.read (fp * gpow 25) = some (ofK fp))
    (execution : run Pinned.program image steps ⟨gpow 58504, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ remaining, steps = 4 + remaining ∧
      (run Pinned.program image remaining ⟨gpow 58508, fp⟩ = some (Regs.final Pinned.program) ∨
       run Pinned.program image remaining ⟨gpow 58525, fp⟩ = some (Regs.final Pinned.program)) := by
  have before : 58504 + selector.length < 2 ^ 19 - 1 := by decide +kernel
  have equations := (prefixFacts_sound Pinned.program image selector 58504 steps fp before selector_fetched execution).1
  obtain ⟨value, condition, _⟩ := equations
    ⟨.local (gpow 41), .add (.local (gpow 39)) (.local (gpow 40))⟩
    (List.mem_of_getElem? (show (prefixFacts 58504 selector).1[1]? = some _ from rfl))
  obtain ⟨targetValue, targetRead, targetLiteral⟩ := equations
    ⟨.local (gpow 42), .constant (ofK (gpow 58525))⟩ (by
      have literal : E.ofLimbs (K.ofBits 1396388724405431612) 0 0 = ofK (gpow 58525) := by decide +kernel
      exact List.mem_of_getElem? (show (prefixFacts 58504 selector).1[2]? = some _ from by
        change some (Equation.mk (.local (gpow 42)) (.constant (E.ofLimbs (K.ofBits 1396388724405431612) 0 0))) = _
        rw [literal]))
  have target : image.read (fp * gpow 42) = some (ofK (gpow 58525)) := targetRead.trans targetLiteral.symm
  obtain ⟨atJump, width, _, suffix⟩ := linearPrefix_split Pinned.program image selector 58504 steps fp before selector_fetched execution
  have fetched : Pinned.program.fetch (gpow 58507) = some (.jump (gpow 41) (gpow 42) (gpow 25)) :=
    ChildPath.control_fetch _ _ ChildSplitCall.results_member 6 (.jump 41 42 25) rfl
  by_cases zero : value = 0
  · have zeroRead : image.read (fp * gpow 41) = some 0 := zero ▸ condition
    obtain ⟨remaining, jumpWidth, reached⟩ := untaken_split Pinned.program image (gpow 58507) fp atJump
      (gpow 41) (gpow 42) (gpow 25) (beforeSentinel Pinned.program 58507 fp (by decide)) fetched zeroRead suffix
    refine ⟨remaining, by change steps = 3 + atJump at width; omega, Or.inl ?_⟩
    have next : Regs.next ⟨gpow 58507, fp⟩ = ⟨gpow 58508, fp⟩ := by
      simp only [Regs.next, ← gpow_succ]
    exact next ▸ reached
  · obtain ⟨remaining, jumpWidth, reached⟩ := BranchStep.jump_split Pinned.program image (gpow 58507) fp atJump
      (gpow 41) (gpow 42) (gpow 25) (gpow 58525) fp value
      (beforeSentinel Pinned.program 58507 fp (by decide)) fetched condition zero target frame suffix
    exact ⟨remaining, by change steps = 3 + atJump at width; omega, Or.inr reached⟩

/-- The two encoding arms have their fixed physical call-setup positions. -/
def armStart (mono : Bool) : Nat := if mono then 58508 else 58525

/-- The two actual encoding callees have their fixed physical entry positions. -/
def armTarget (mono : Bool) : Nat := if mono then 58633 else 58543

/-- Each encoding call uses its actual advised frame cell. -/
def armFrame (mono : Bool) : Nat := if mono then 45 else 50

/-- Exact encoding call instructions transfer both the region pointer and all split outputs. -/
def armRaw (mono : Bool) : Array Pinned.RawInstruction :=
  let frame := armFrame mono
  let literal := if mono then 15625026024210242257 else 16183115918832198317
  #[.set (frame + 1) literal 0 0,
    .deref frame 2 2 .cell, .deref frame 3 3 .cell, .deref frame 4 4 .cell, .deref frame 5 5 .cell,
    .deref frame 6 34 .cell, .deref frame 7 35 .cell, .deref frame 8 36 .cell,
    .deref frame 1 0 .fp, .deref frame 0 0 .pc, .jump 22 (frame + 1) frame]

/-- Both encoding calls are bound to their exact imported slices. -/
theorem arm_member (mono : Bool) : (armStart mono, armRaw mono) ∈ Pinned.childControlWindows := by
  cases mono <;> decide +kernel

/-- Both encoding setups fetch their exact ten nonjump instructions. -/
theorem arm_fetched (mono : Bool) (index : Nat) (instruction : Instr)
    (found : (((armRaw mono).toList.take 10).map (·.instruction))[index]? = some instruction) :
    Pinned.program.fetch (gpow (armStart mono + index)) = some instruction ∧ instruction.opcode ≠ .jump :=
  ChildPath.control_prefix_fetched _ _ (arm_member mono) 10 (by cases mono <;> decide)
    (by cases mono <;> simp only [← Array.all_toList] <;> decide +kernel) index instruction found

/-- An actual encoding call transfers the same region pointer and all three split counts to its callee. -/
theorem arm_of_run {κ : Nat} (image : MemImage κ) (mono : Bool) (steps : Nat) (fp : K)
    (bigs groups rest : E)
    (one : image.read (fp * gpow 22) = some 1)
    (bigsAt : image.read (fp * gpow 34) = some bigs)
    (groupsAt : image.read (fp * gpow 35) = some groups)
    (restAt : image.read (fp * gpow 36) = some rest)
    (execution : run Pinned.program image steps ⟨gpow (armStart mono), fp⟩ = some (Regs.final Pinned.program)) :
    ∃ remaining callee region, steps = 11 + remaining ∧
      image.read (fp * gpow 3) = some region ∧
      image.read (callee * gpow 3) = some region ∧
      image.read (callee * gpow 6) = some bigs ∧
      image.read (callee * gpow 7) = some groups ∧
      image.read (callee * gpow 8) = some rest ∧
      run Pinned.program image remaining ⟨gpow (armTarget mono), callee⟩ = some (Regs.final Pinned.program) := by
  let code := ((armRaw mono).toList.take 10).map (·.instruction)
  have before : armStart mono + code.length < 2 ^ 19 - 1 := by cases mono <;> decide +kernel
  have equations := (prefixFacts_sound Pinned.program image code (armStart mono) steps fp before (arm_fetched mono) execution).1
  obtain ⟨saved, savedRead, _⟩ := equations
    ⟨.load (.local (gpow (armFrame mono))) (gpow 1), .frame 1⟩
    (List.mem_of_getElem? (show (prefixFacts (armStart mono) code).1[8]? = some _ from by cases mono <;> rfl))
  obtain ⟨callee, frame, _⟩ := ChildSplitCall.load_address image.read fp _ _ _ savedRead
  have loadAt (offset : K) :
      (Term.load (.local (gpow (armFrame mono))) offset).eval image.read fp = image.read (callee * offset) :=
    Term.inFrame_sound (.local (gpow (armFrame mono))) (.local offset) image.read fp callee frame
  obtain ⟨region, regionTransferred, regionRead⟩ := equations
    ⟨.load (.local (gpow (armFrame mono))) (gpow 3), .local (gpow 3)⟩
    (List.mem_of_getElem? (show (prefixFacts (armStart mono) code).1[2]? = some _ from by cases mono <;> rfl))
  rw [loadAt] at regionTransferred
  have copy (source destination index : Nat) (value : E)
      (selected : (prefixFacts (armStart mono) code).1[index]? =
        some ⟨.load (.local (gpow (armFrame mono))) (gpow destination), .local (gpow source)⟩)
      (input : image.read (fp * gpow source) = some value) :
      image.read (callee * gpow destination) = some value := by
    obtain ⟨actual, readAt, readFrom⟩ := equations _ (List.mem_of_getElem? selected)
    rw [loadAt] at readAt
    exact readAt.trans (readFrom.symm.trans input)
  have bigsRead := copy 34 6 5 bigs (by cases mono <;> rfl) bigsAt
  have groupsRead := copy 35 7 6 groups (by cases mono <;> rfl) groupsAt
  have restRead := copy 36 8 7 rest (by cases mono <;> rfl) restAt
  obtain ⟨targetValue, targetRead, targetLiteral⟩ := equations
    ⟨.local (gpow (armFrame mono + 1)), .constant (ofK (gpow (armTarget mono)))⟩ (by
      have literal : E.ofLimbs (K.ofBits (if mono then 15625026024210242257 else 16183115918832198317)) 0 0 =
          ofK (gpow (armTarget mono)) := by cases mono <;> decide +kernel
      exact List.mem_of_getElem? (show (prefixFacts (armStart mono) code).1[0]? = some _ from by
        change some (Equation.mk (.local (gpow (armFrame mono + 1)))
          (.constant (E.ofLimbs (K.ofBits (if mono then 15625026024210242257 else 16183115918832198317)) 0 0))) = _
        rw [literal]))
  have target : image.read (fp * gpow (armFrame mono + 1)) = some (ofK (gpow (armTarget mono))) :=
    targetRead.trans targetLiteral.symm
  obtain ⟨atJump, width, _, suffix⟩ := linearPrefix_split Pinned.program image code (armStart mono) steps fp before (arm_fetched mono) execution
  have fetched : Pinned.program.fetch (gpow (armStart mono + 10)) =
      some (.jump (gpow 22) (gpow (armFrame mono + 1)) (gpow (armFrame mono))) :=
    ChildPath.control_fetch _ _ (arm_member mono) 10 (.jump 22 (armFrame mono + 1) (armFrame mono)) (by cases mono <;> rfl)
  have notFinal := beforeSentinel Pinned.program (armStart mono + 10) fp (by cases mono <;> decide)
  obtain ⟨remaining, jumpWidth, reached⟩ := Dsl.jump_split Pinned.program image (gpow (armStart mono + 10)) fp atJump
    (gpow 22) (gpow (armFrame mono + 1)) (gpow (armFrame mono)) (gpow (armTarget mono)) callee
    notFinal fetched one target frame (by simpa only [show code.length = 10 from by cases mono <;> rfl] using suffix)
  have codeLength : code.length = 10 := by cases mono <;> rfl
  exact ⟨remaining, callee, region, by rw [codeLength] at width; omega,
    regionRead, regionTransferred, bigsRead, groupsRead, restRead, reached⟩

/-- Every actual nonempty digest selects a real encoding callee with its original pointer and nonempty split outputs. -/
theorem nonempty_arm {κ : Nat} (image : MemImage κ) (memoryBound : κ ≤ maxLogMem) (steps : Nat) (fp : K) (count : E)
    (input : image.read (fp * gpow 6) = some count) (nonempty : count ≠ 1)
    (execution : run Pinned.program image steps ⟨gpow 58481, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ (mono : Bool) (remaining : Nat) (callee : K) (region bigs groups rest : E),
      steps = 62 + remaining ∧
      image.read (fp * gpow 3) = some region ∧
      image.read (callee * gpow 3) = some region ∧
      image.read (callee * gpow 6) = some bigs ∧
      image.read (callee * gpow 7) = some groups ∧
      image.read (callee * gpow 8) = some rest ∧
      bigs ^ 136 * groups ^ 17 * rest = count ∧
      (bigs ≠ 1 ∨ groups ≠ 1 ∨ rest ≠ 1) ∧
      (∃ residual, residual < 17 ∧ rest = ofK (gpow residual)) ∧
      run Pinned.program image remaining ⟨gpow (armTarget mono), callee⟩ = some (Regs.final Pinned.program) := by
  obtain ⟨atSelector, bigs, groups, rest, splitWidth, one, frame, bigsAt, groupsAt, restAt,
    reconstruction, nonemptyOutputs, residualBound, selectorRun⟩ := ChildSplitCall.nonempty_split image memoryBound steps fp count input nonempty execution
  obtain ⟨atCall, selectorWidth, selected⟩ := select_of_run image atSelector fp frame selectorRun
  have arm (mono : Bool)
      (call : run Pinned.program image atCall ⟨gpow (armStart mono), fp⟩ = some (Regs.final Pinned.program)) :
      ∃ remaining callee region, steps = 62 + remaining ∧
        image.read (fp * gpow 3) = some region ∧
        image.read (callee * gpow 3) = some region ∧
        image.read (callee * gpow 6) = some bigs ∧
        image.read (callee * gpow 7) = some groups ∧
        image.read (callee * gpow 8) = some rest ∧
        run Pinned.program image remaining ⟨gpow (armTarget mono), callee⟩ = some (Regs.final Pinned.program) := by
    obtain ⟨remaining, callee, region, callWidth, regionAt, calleeRegion, calleeBigs, calleeGroups, calleeRest, reached⟩ :=
      arm_of_run image mono atCall fp bigs groups rest one bigsAt groupsAt restAt call
    exact ⟨remaining, callee, region, by omega, regionAt, calleeRegion, calleeBigs, calleeGroups, calleeRest, reached⟩
  rcases selected with mono | any
  · obtain ⟨remaining, callee, region, width, regionAt, calleeRegion, calleeBigs, calleeGroups, calleeRest, reached⟩ := arm true mono
    exact ⟨true, remaining, callee, region, bigs, groups, rest, width, regionAt,
      calleeRegion, calleeBigs, calleeGroups, calleeRest, reconstruction, nonemptyOutputs, residualBound, reached⟩
  · obtain ⟨remaining, callee, region, width, regionAt, calleeRegion, calleeBigs, calleeGroups, calleeRest, reached⟩ := arm false any
    exact ⟨false, remaining, callee, region, bigs, groups, rest, width, regionAt,
      calleeRegion, calleeBigs, calleeGroups, calleeRest, reconstruction, nonemptyOutputs, residualBound, reached⟩

end LeanVmSecurity.Recursion.GuestReader.ChildEncoding
