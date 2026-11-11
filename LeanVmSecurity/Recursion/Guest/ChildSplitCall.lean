/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.ChildPath

/-! The child-list split call transfers its actual count and returns to the original caller. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option smartUnfolding false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.ChildSplitCall
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open LeanVmSecurity.Recursion.Translation.Dsl

/-- A successful indirect access supplies the actual base-field pointer and the identical memory read. -/
theorem load_address (read : K → Option E) (fp : K) (pointer : Term) (offset : K) (value : E)
    (accessed : (Term.load pointer offset).eval read fp = some value) :
    ∃ address, pointer.eval read fp = some (ofK address) ∧ read (address * offset) = some value := by
  obtain ⟨word, pointerRead, rest⟩ := Option.bind_eq_some_iff.mp accessed
  have inside : IsInK word := by
    by_contra absent
    simp only [guard, absent, ↓reduceIte] at rest
    contradiction
  obtain ⟨address, rfl⟩ := (isInK_iff _).mp inside
  have allowed : (guard (IsInK (ofK address)) : Option Unit) = some () := by
    simp only [guard, inside, ↓reduceIte, pure]
  rw [allowed] at rest
  exact ⟨address, pointerRead, rest⟩

/-- The concrete split call saves both registers and transfers the original count into local two. -/
def callRaw : Array Pinned.RawInstruction := #[
  .set 38 13745292851003887406 0 0, .deref 37 2 6 .cell,
  .deref 37 1 0 .fp, .deref 37 0 0 .pc, .jump 22 38 37]

/-- The split call is bound to its exact imported control slice. -/
theorem call_member : (58496, callRaw) ∈ Pinned.childControlWindows := by decide +kernel

/-- Each split setup instruction has its exact physical fetch and falls through. -/
theorem call_fetched (index : Nat) (instruction : Instr)
    (found : ((callRaw.toList.take 4).map (·.instruction))[index]? = some instruction) :
    Pinned.program.fetch (gpow (58496 + index)) = some instruction ∧ instruction.opcode ≠ .jump :=
  ChildPath.control_prefix_fetched 58496 callRaw call_member 4 (by decide)
    (by simp only [← Array.all_toList]; decide +kernel) index instruction found

/-- Actual execution reaches the split with its exact advised frame, count and saved continuation. -/
theorem call_of_run {κ : Nat} (image : MemImage κ) (steps : Nat) (fp : K) (count : E)
    (one : image.read (fp * gpow 22) = some 1)
    (input : image.read (fp * gpow 6) = some count)
    (execution : run Pinned.program image steps ⟨gpow 58496, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ remaining callee, steps = 5 + remaining ∧
      image.read (fp * gpow 37) = some (ofK callee) ∧
      image.read (callee * gpow 2) = some count ∧
      image.read (callee * gpow 0) = some (ofK (gpow 58501)) ∧
      image.read (callee * gpow 1) = some (ofK fp) ∧
      run Pinned.program image remaining ⟨gpow 58340, callee⟩ = some (Regs.final Pinned.program) := by
  have before : 58496 + ((callRaw.toList.take 4).map (·.instruction)).length < 2 ^ 19 - 1 := by decide +kernel
  have equations := (prefixFacts_sound Pinned.program image _ 58496 steps fp before call_fetched execution).1
  obtain ⟨saved, savedRead, savedValue⟩ := equations
    ⟨.load (.local (gpow 37)) (gpow 1), .frame 1⟩
    (List.mem_of_getElem? (show (prefixFacts 58496 ((callRaw.toList.take 4).map (·.instruction))).1[2]? = some _ from rfl))
  have savedExact : (Term.load (.local (gpow 37)) (gpow 1)).eval image.read fp = some (ofK fp) := by
    change some (ofK (fp * 1)) = some saved at savedValue
    rw [mul_one] at savedValue
    exact savedRead.trans savedValue.symm
  obtain ⟨callee, frame, savedCaller⟩ := load_address image.read fp _ _ _ savedExact
  have loadAt (offset : K) :
      (Term.load (.local (gpow 37)) offset).eval image.read fp = image.read (callee * offset) :=
    Term.inFrame_sound (.local (gpow 37)) (.local offset) image.read fp callee frame
  obtain ⟨transferred, transferredRead, countRead⟩ := equations
    ⟨.load (.local (gpow 37)) (gpow 2), .local (gpow 6)⟩
    (List.mem_of_getElem? (show (prefixFacts 58496 ((callRaw.toList.take 4).map (·.instruction))).1[1]? = some _ from rfl))
  have calleeInput : image.read (callee * gpow 2) = some count := by
    rw [loadAt] at transferredRead
    exact transferredRead.trans (countRead.symm.trans input)
  obtain ⟨returnValue, returnRead, returnLiteral⟩ := equations
    ⟨.load (.local (gpow 37)) 1, .constant (ofK (g ^ 2 * gpow 58499))⟩
    (List.mem_of_getElem? (show (prefixFacts 58496 ((callRaw.toList.take 4).map (·.instruction))).1[3]? = some _ from rfl))
  have returnAddress : g ^ 2 * gpow 58499 = gpow 58501 := by
    change g ^ 2 * g ^ 58499 = g ^ 58501
    rw [← pow_add]
  have savedReturn : image.read (callee * gpow 0) = some (ofK (gpow 58501)) := by
    rw [loadAt] at returnRead
    change some (ofK (g ^ 2 * gpow 58499)) = some returnValue at returnLiteral
    rw [returnAddress] at returnLiteral
    exact returnRead.trans returnLiteral.symm
  obtain ⟨destination, destinationRead, destinationValue⟩ := equations
    ⟨.local (gpow 38), .constant (ofK (gpow 58340))⟩ (by
      have literal : E.ofLimbs (K.ofBits 13745292851003887406) 0 0 = ofK (gpow 58340) := by decide +kernel
      exact List.mem_of_getElem? (show (prefixFacts 58496 ((callRaw.toList.take 4).map (·.instruction))).1[0]? = some _ from by
        change some (Equation.mk (.local (gpow 38)) (.constant (E.ofLimbs (K.ofBits 13745292851003887406) 0 0))) = _
        rw [literal]))
  have target : image.read (fp * gpow 38) = some (ofK (gpow 58340)) := destinationRead.trans destinationValue.symm
  obtain ⟨afterPrefix, width, _, suffix⟩ := linearPrefix_split Pinned.program image _ 58496 steps fp before call_fetched execution
  obtain ⟨remaining, jumpWidth, reached⟩ := Dsl.jump_split Pinned.program image (gpow 58500) fp afterPrefix
    (gpow 22) (gpow 38) (gpow 37) (gpow 58340) callee
    (beforeSentinel Pinned.program 58500 fp (by decide))
    (ChildPath.control_fetch _ _ call_member 4 (.jump 22 38 37) rfl) one target frame suffix
  exact ⟨remaining, callee, by change steps = 4 + afterPrefix at width; omega,
    frame, calleeInput, savedReturn, savedCaller, reached⟩

/-- The split returns to the actual saved caller after its thirty-two arithmetic instructions. -/
theorem return_of_run {κ : Nat} (image : MemImage κ) (steps : Nat) (callee fp : K)
    (returnPC : image.read (callee * gpow 0) = some (ofK (gpow 58501)))
    (returnFrame : image.read (callee * gpow 1) = some (ofK fp))
    (execution : run Pinned.program image steps ⟨gpow 58340, callee⟩ = some (Regs.final Pinned.program)) :
    ∃ remaining, steps = 33 + remaining ∧
      run Pinned.program image remaining ⟨gpow 58501, fp⟩ = some (Regs.final Pinned.program) := by
  have equations := ChildSplit.equations_of_run image steps callee execution
  obtain ⟨value, stored, literal⟩ := equations ⟨.local (gpow 36), .constant 1⟩
    (List.mem_filterMap.mpr ⟨.setConstant (gpow 36) 1, by decide +kernel, rfl⟩)
  have one : image.read (callee * gpow 36) = some 1 := stored.trans literal.symm
  obtain ⟨afterPrefix, width, _, suffix⟩ := linearPrefix_split Pinned.program image
    (Pinned.childSplitRaw.toList.map (·.instruction)) 58340 steps callee (by change 58340 + 32 < 2 ^ 19 - 1; decide +kernel)
    (ChildRegionPinned.slice_fetched 58340 Pinned.childSplitRaw ChildSplit.raw_split ChildSplit.split_shape) execution
  have fetched : Pinned.program.fetch (gpow 58372) = some (.jump (gpow 36) (gpow 0) (gpow 1)) :=
    ChildPath.control_fetch 58372 #[.jump 36 0 1] (by decide +kernel) 0 (.jump 36 0 1) rfl
  obtain ⟨remaining, jumpWidth, reached⟩ := Dsl.jump_split Pinned.program image (gpow 58372) callee afterPrefix
    (gpow 36) (gpow 0) (gpow 1) (gpow 58501) fp
    (beforeSentinel Pinned.program 58372 callee (by decide)) fetched one returnPC returnFrame suffix
  exact ⟨remaining, by change steps = 32 + afterPrefix at width; omega, reached⟩

/-- The split result copies retain the caller's actual output locations before encoding selection. -/
def resultsRaw : Array Pinned.RawInstruction := #[
  .deref 37 3 34 .cell, .deref 37 4 35 .cell, .deref 37 5 36 .cell,
  .set 40 2 0 0, .xor 39 40 41, .set 42 1396388724405431612 0 0, .jump 41 42 25]

/-- The split result copies and encoding branch have their exact imported control slice. -/
theorem results_member : (58501, resultsRaw) ∈ Pinned.childControlWindows := by decide +kernel

/-- The first three returned-result instructions fetch their exact nonjump copies. -/
theorem results_fetched (index : Nat) (instruction : Instr)
    (found : ((resultsRaw.toList.take 3).map (·.instruction))[index]? = some instruction) :
    Pinned.program.fetch (gpow (58501 + index)) = some instruction ∧ instruction.opcode ≠ .jump :=
  ChildPath.control_prefix_fetched 58501 resultsRaw results_member 3 (by decide)
    (by simp only [← Array.all_toList]; decide +kernel) index instruction found

/-- Returning from the actual split exposes all three exact values at the caller's result cells. -/
theorem results_of_run {κ : Nat} (image : MemImage κ) (steps : Nat) (fp callee : K)
    (bigs groups rest : E)
    (frame : image.read (fp * gpow 37) = some (ofK callee))
    (bigsAt : image.read (callee * gpow 3) = some bigs)
    (groupsAt : image.read (callee * gpow 4) = some groups)
    (restAt : image.read (callee * gpow 5) = some rest)
    (execution : run Pinned.program image steps ⟨gpow 58501, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ remaining, steps = 3 + remaining ∧
      image.read (fp * gpow 34) = some bigs ∧
      image.read (fp * gpow 35) = some groups ∧
      image.read (fp * gpow 36) = some rest ∧
      run Pinned.program image remaining ⟨gpow 58504, fp⟩ = some (Regs.final Pinned.program) := by
  have before : 58501 + ((resultsRaw.toList.take 3).map (·.instruction)).length < 2 ^ 19 - 1 := by decide +kernel
  have equations := (prefixFacts_sound Pinned.program image _ 58501 steps fp before results_fetched execution).1
  have loadAt (offset : K) :
      (Term.load (.local (gpow 37)) offset).eval image.read fp = image.read (callee * offset) :=
    Term.inFrame_sound (.local (gpow 37)) (.local offset) image.read fp callee frame
  obtain ⟨b, bRead, bCopy⟩ := equations
    ⟨.load (.local (gpow 37)) (gpow 3), .local (gpow 34)⟩
    (List.mem_of_getElem? (show (prefixFacts 58501 ((resultsRaw.toList.take 3).map (·.instruction))).1[0]? = some _ from rfl))
  obtain ⟨g, gRead, gCopy⟩ := equations
    ⟨.load (.local (gpow 37)) (gpow 4), .local (gpow 35)⟩
    (List.mem_of_getElem? (show (prefixFacts 58501 ((resultsRaw.toList.take 3).map (·.instruction))).1[1]? = some _ from rfl))
  obtain ⟨r, rRead, rCopy⟩ := equations
    ⟨.load (.local (gpow 37)) (gpow 5), .local (gpow 36)⟩
    (List.mem_of_getElem? (show (prefixFacts 58501 ((resultsRaw.toList.take 3).map (·.instruction))).1[2]? = some _ from rfl))
  rw [loadAt] at bRead gRead rRead
  obtain ⟨remaining, width, _, suffix⟩ := linearPrefix_split Pinned.program image _ 58501 steps fp before results_fetched execution
  exact ⟨remaining, width, bCopy.trans (bRead.symm.trans bigsAt),
    gCopy.trans (gRead.symm.trans groupsAt), rCopy.trans (rRead.symm.trans restAt), suffix⟩

/-- The actual nonempty digest path calls and returns from the split with nonempty exact caller outputs. -/
theorem nonempty_split {κ : Nat} (image : MemImage κ) (memoryBound : κ ≤ maxLogMem) (steps : Nat) (fp : K) (count : E)
    (input : image.read (fp * gpow 6) = some count) (nonempty : count ≠ 1)
    (execution : run Pinned.program image steps ⟨gpow 58481, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ remaining bigs groups rest, steps = 47 + remaining ∧
      image.read (fp * gpow 22) = some 1 ∧
      image.read (fp * gpow 25) = some (ofK fp) ∧
      image.read (fp * gpow 34) = some bigs ∧
      image.read (fp * gpow 35) = some groups ∧
      image.read (fp * gpow 36) = some rest ∧
      bigs ^ 136 * groups ^ 17 * rest = count ∧
      (bigs ≠ 1 ∨ groups ≠ 1 ∨ rest ≠ 1) ∧
      (∃ residual, residual < 17 ∧ rest = ofK (gpow residual)) ∧
      run Pinned.program image remaining ⟨gpow 58504, fp⟩ = some (Regs.final Pinned.program) := by
  obtain ⟨atCall, entryWidth, one, savedFrame, entrySuffix⟩ :=
    ChildPath.nonempty_entry image steps fp count input nonempty execution
  obtain ⟨atSplit, callee, callWidth, frame, calleeInput, returnPC, returnFrame, callSuffix⟩ :=
    call_of_run image atCall fp count one input entrySuffix
  obtain ⟨bigs, groups, rest, bigsAt, groupsAt, restAt, reconstruction, nonemptyOutputs⟩ :=
    ChildSplit.nonempty_of_run image atSplit callee count calleeInput nonempty callSuffix
  obtain ⟨residual, residualBound, residualRead⟩ :=
    ChildSplit.rest_bound_of_run image memoryBound atSplit callee callSuffix
  have residualExact : rest = ofK (gpow residual) := Option.some.inj (restAt.symm.trans residualRead)
  obtain ⟨atResults, returnWidth, returnSuffix⟩ :=
    return_of_run image atSplit callee fp returnPC returnFrame callSuffix
  obtain ⟨remaining, resultsWidth, bigsRead, groupsRead, restRead, reached⟩ :=
    results_of_run image atResults fp callee bigs groups rest frame bigsAt groupsAt restAt returnSuffix
  exact ⟨remaining, bigs, groups, rest, by omega, one, savedFrame,
    bigsRead, groupsRead, restRead, reconstruction, nonemptyOutputs,
    ⟨residual, residualBound, residualExact⟩, reached⟩

end LeanVmSecurity.Recursion.GuestReader.ChildSplitCall
