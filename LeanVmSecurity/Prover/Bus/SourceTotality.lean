/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.TableTotality
public import LeanVmSecurity.Prover.Bus.NativeBounds
/-! Total source-opening traversal for capped native inputs. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Arithmetization
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- Every capped boundary buffer has a successful packed opening. -/
theorem baseOpening_succeeds (values : Array BF64.Word) (point : Array CompStark.Sumcheck.Prepared)
    (fits : 8 * values.size < USize.size) : Succeeds (baseOpening values point) := by
  unfold Succeeds
  simp only [baseOpening, dite_eq_left fits]
  exact ⟨_, rfl⟩

/-- The three memory-limb openings cannot fail when the memory domain fits. -/
theorem memoryOpenings_succeeds {prog : Semantics.Program} (input : Input prog)
    (point : Array CompStark.Sumcheck.Prepared) (writer : Writer) (seen : Array Nat)
    (fits : 8 * input.memory.size < USize.size) :
    Succeeds (forIn (List.range' 0 3) (writer, seen) fun c state => do
      if !(state.2.contains c) then
        let column := input.memory.map fun value => if c == 0 then value.c0 else if c == 1 then value.c1 else value.c2
        let value ← baseOpening column point
        return ForInStep.yield (state.1.write value, state.2.push c)
      else return ForInStep.yield state) := by
  apply forIn_succeeds
  intro c state
  by_cases fresh : state.2.contains c = false
  · obtain ⟨value, opened⟩ := baseOpening_succeeds
      (input.memory.map fun value => if c == 0 then value.c0 else if c == 1 then value.c1 else value.c2)
      point (by simpa only [Array.size_map] using fits)
    unfold Succeeds
    simp only [fresh, Bool.not_false, ↓reduceIte, opened, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl⟩
  · have old : state.2.contains c = true := Bool.eq_true_of_not_eq_false fresh
    exact ⟨ForInStep.yield state, by simp only [old, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]⟩

/-- Every scheduled source opens successfully when all boundary domains fit. -/
theorem sourceOpenings_succeeds (prog : Semantics.Program) (input : Input prog)
    (point : Array CompStark.Sumcheck.Prepared) (source : Source) (writer : Writer) (seen : Array Nat)
    (memoryFit : 8 * input.memory.size < USize.size)
    (memoryFinalizeFit : 8 * input.memoryFinalize.size < USize.size)
    (bytecodeFit : 8 * input.bytecodeFinalize.size < USize.size) :
    Succeeds (sourceOpenings prog input point source writer seen) := by
  cases source with
  | state _ | table _ _ | count _ _ => exact ⟨_, rfl⟩
  | bytecode push =>
    simp only [sourceOpenings]
    by_cases fresh : (!push && !(seen.contains 4)) = true
    · obtain ⟨value, opened⟩ := baseOpening_succeeds input.bytecodeFinalize (point.extract 0 (Source.height input.layout prog (.bytecode push))) bytecodeFit
      unfold Succeeds
      simp only [fresh, ↓reduceIte, opened, bind, Except.bind, pure, Except.pure]
      exact ⟨_, rfl⟩
    · exact ⟨(writer, seen), by simp only [fresh, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]⟩
  | memory push =>
    simp only [sourceOpenings, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
    by_cases fresh : (!push && !(seen.contains 3)) = true
    · obtain ⟨value, opened⟩ := baseOpening_succeeds input.memoryFinalize (point.extract 0 (Source.height input.layout prog (.memory push))) memoryFinalizeFit
      simp only [fresh, ↓reduceIte, opened, bind, Except.bind, pure, Except.pure]
      obtain ⟨result, loop⟩ := memoryOpenings_succeeds input
        (point.extract 0 (Source.height input.layout prog (.memory push))) (writer.write value) (seen.push 3) memoryFit
      simp only [bind, Except.bind, pure, Except.pure] at loop
      exact ⟨result, by rw [loop]⟩
    · simp only [fresh, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      obtain ⟨result, loop⟩ := memoryOpenings_succeeds input
        (point.extract 0 (Source.height input.layout prog (.memory push))) writer seen memoryFit
      simp only [bind, Except.bind, pure, Except.pure] at loop
      exact ⟨result, by rw [loop]⟩

/-- One source update always succeeds on a refined capped input. -/
theorem collectSource_succeeds (prog : Semantics.Program) (input : Input prog) (depth : Nat)
    (point : Array Scalar) (prepared : Array CompStark.Sumcheck.Prepared) (weights : Array Scalar)
    (beta : Scalar) (side : Fin 3) (state : SourceCollection) (source : Source)
    (memoryFit : 8 * input.memory.size < USize.size)
    (memoryFinalizeFit : 8 * input.memoryFinalize.size < USize.size)
    (bytecodeFit : 8 * input.bytecodeFinalize.size < USize.size) :
    Succeeds (collectSource prog input depth point prepared weights beta side state source) := by
  obtain ⟨opened, success⟩ := sourceOpenings_succeeds prog input prepared source state.writer state.seen
    memoryFit memoryFinalizeFit bytecodeFit
  unfold Succeeds
  simp only [collectSource, success, bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩

/-- The sorted source schedule succeeds for every side. -/
theorem collectSide_succeeds (prog : Semantics.Program) (input : Input prog) (depth : Nat)
    (point : Array Scalar) (prepared : Array CompStark.Sumcheck.Prepared) (weights : Array Scalar)
    (beta : Scalar) (state : SourceCollection) (side : Fin 3)
    (memoryFit : 8 * input.memory.size < USize.size)
    (memoryFinalizeFit : 8 * input.memoryFinalize.size < USize.size)
    (bytecodeFit : 8 * input.bytecodeFinalize.size < USize.size) :
    Succeeds (collectSide prog input depth point prepared weights beta state side) := by
  apply foldlM_succeeds
  intro state source
  exact collectSource_succeeds prog input depth point prepared _ _ side state source memoryFit memoryFinalizeFit bytecodeFit

/-- All boundary openings and table-form collection succeed on every refined capped witness. -/
theorem collectSources_succeeds (prog : Semantics.Program) (input : Input prog) (w : Witness prog)
    (refines : input.Refines w) (caps : Caps w) (native : 8 * 2 ^ 40 < USize.size)
    (depth : Nat) (point weights : Array Scalar) (beta : Scalar) (writer : Writer) :
    Succeeds (collectSources prog input depth point weights beta writer) := by
  obtain ⟨memory, finalize, bytecode⟩ := refines.boundaries_fit input w caps native
  apply foldlM_succeeds
  intro state side
  exact collectSide_succeeds prog input depth point _ weights beta state side memory finalize bytecode

end
end LeanVmSecurity.Prover.Bus
