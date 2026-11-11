/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Duplex
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PrefixFacts

/-! Whole sponge lowerings retain every actual permutation and both physical lane alignments. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.PermutationTrace
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- One physical permutation retains every independent operand address and both lane layouts. -/
structure Binding where
  /-- The four independent rate offsets. -/
  message : Fin 4 → K
  /-- The consecutive second four rate cells. -/
  tail : K
  /-- The cell shared by the rate boundary and its unused half. -/
  boundary : K
  /-- The final four capacity cells. -/
  capacity : K
  /-- The thirteen-cell output run. -/
  output : K
  /-- The actual source lane alignment. -/
  inputOdd : Bool
  /-- The actual destination lane alignment. -/
  outputOdd : Bool

/-- Identify exactly the precompiles present in the consumed instruction sequence. -/
def binding : Instr → Option Binding
  | .keccak message tail boundary capacity output inputOdd outputOdd =>
    some ⟨message, tail, boundary, capacity, output, inputOdd, outputOdd⟩
  | _ => none

/-- The original physical input and output runs satisfy the complete permutation relation. -/
def Binding.Holds (selected : Binding) (read : K → Option E) (fp : K) : Prop :=
  ∃ inputs outputs : Fin 13 → E,
    (∀ i, (Duplex.inputTerms selected.message selected.tail selected.boundary selected.capacity i).eval read fp = some (inputs i)) ∧
    (∀ i, read (fp * (selected.output * gpow i.val)) = some (outputs i)) ∧
    KeccakCells selected.inputOdd selected.outputOdd inputs outputs

/-- A successful actual instruction proves its exact physical permutation binding. -/
theorem instruction_sound (read : K → Option E) (regs next : Regs K) (instruction : Instr)
    (selected : Binding) (found : binding instruction = some selected)
    (executed : executeWith read regs instruction = some next) : selected.Holds read regs.fp := by
  cases instruction with
  | xor | mulNative | setConstant | deref | jump => cases found
  | keccak message tail boundary capacity output inputOdd outputOdd =>
    cases found
    obtain ⟨inputs, outputs, inputReads, outputReads, relation, _⟩ :=
      KeccakFacts.instruction_sound read regs next message tail boundary capacity output inputOdd outputOdd executed
    exact ⟨inputs, outputs, inputReads, outputReads, relation⟩

/-- All actual precompile reads and canonicality equations remain available to later blocks. -/
def Binding.facts (selected : Binding) : List Equation :=
  Duplex.readFacts selected.message selected.tail selected.boundary selected.capacity selected.output

/-- Complete physical permutation evidence proves every exported read and canonicality equation. -/
theorem Binding.facts_sound (selected : Binding) (read : K → Option E) (fp : K)
    (holds : selected.Holds read fp) : ∀ eq ∈ selected.facts, eq.Holds read fp := by
  obtain ⟨inputs, outputs, inputReads, outputReads, relation⟩ := holds
  intro eq member
  rcases List.mem_append.mp member with reads | coefficients
  · rcases List.mem_append.mp reads with input | output
    · obtain ⟨i, same⟩ := List.mem_ofFn.mp input
      subst eq
      exact ⟨inputs i, inputReads i, inputReads i⟩
    · obtain ⟨i, same⟩ := List.mem_ofFn.mp output
      subst eq
      exact ⟨outputs i, outputReads i, outputReads i⟩
  · rcases List.mem_append.mp coefficients with input | output
    · obtain ⟨i, same⟩ := List.mem_ofFn.mp input
      subst eq
      refine ⟨0, ?_, rfl⟩
      change ((Duplex.inputTerms _ _ _ _ i).eval read fp).map (fun x => ofK (x.limb 2)) = some 0
      rw [inputReads i, Option.map_some, relation.1 i]
      rfl
    · obtain ⟨i, same⟩ := List.mem_ofFn.mp output
      subst eq
      refine ⟨0, ?_, rfl⟩
      change (read (fp * (selected.output * gpow i.val))).map (fun x => ofK (x.limb 2)) = some 0
      rw [outputReads i, Option.map_some, relation.2 i, stateToCells_canonical]
      rfl

/-- Every retained precompile belongs to the original nonjump prefix and uses its actual frame. -/
theorem sound {κ : Nat} (prog : Program) (image : MemImage κ)
    (code : List Instr) (start steps : Nat) (fp : K)
    (before : start + code.length < 2 ^ prog.logSize - 1)
    (fetched : ∀ i ins, code[i]? = some ins →
      prog.fetch (gpow (start + i)) = some ins ∧ ins.opcode ≠ .jump)
    (execution : run prog image steps ⟨gpow start, fp⟩ = some (Regs.final prog)) :
    ∀ selected ∈ code.filterMap binding, selected.Holds image.read fp := by
  induction code generalizing start steps with
  | nil => intro selected member; cases member
  | cons ins rest ih =>
    have hs : start < 2 ^ prog.logSize - 1 := by simp only [List.length_cons] at before; omega
    have hn := beforeSentinel prog start fp hs
    cases steps with
    | zero => exact False.elim (hn (Option.some.inj execution))
    | succ steps =>
      rw [run_succ_of_ne hn] at execution
      obtain ⟨next, step, tail⟩ := Option.bind_eq_some_iff.mp execution
      have head := fetched 0 ins (by rfl)
      simp only [Nat.add_zero] at head
      have executed := execute_of_step head.1 step
      have hnext := executeWith_fallthrough image.read _ next ins head.2 executed
      have hregs : next = ⟨gpow (start + 1), fp⟩ := by
        rw [hnext]; simp only [Regs.next, gpow_succ]
      rw [hregs] at tail
      have restBefore : start + 1 + rest.length < 2 ^ prog.logSize - 1 := by
        simp only [List.length_cons] at before; omega
      have restFetched : ∀ i chosen, rest[i]? = some chosen →
          prog.fetch (gpow (start + 1 + i)) = some chosen ∧ chosen.opcode ≠ .jump := by
        intro i chosen hi
        have h := fetched (i + 1) chosen hi
        simpa only [Nat.add_assoc, Nat.add_comm 1 i] using h
      intro selected member
      obtain ⟨chosen, present, found⟩ := List.mem_filterMap.mp member
      rcases List.mem_cons.mp present with rfl | later
      · exact instruction_sound image.read ⟨gpow start, fp⟩ next chosen selected found executed
      · exact ih (start + 1) steps restBefore restFetched tail selected (List.mem_filterMap.mpr ⟨chosen, later, found⟩)

end LeanVmSecurity.Recursion.Translation.Dsl.PermutationTrace
