/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Counts
public import LeanVmSecurity.Recursion.Guest.ReplayFacts

/-! Serialized execution images recover the exact semantic memory without host-size premises. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation

/-- Byte decoding recovers every cell of the serialized semantic image. -/
theorem memory_image_imageBytes {κ : Nat} (image : MemImage κ) :
    (Memory.mk (imageBytes image) κ).image = image := by
  funext i
  have cell := memory_cell_imageBytes image i
  simpa only [Memory.image, Memory.cell, Memory.size, i.isLt, ↓reduceIte, bind, Except.bind,
    pure, Except.pure, Except.ok.injEq] using cell

/-- Every pre-state of a checked replay has a genuine program-counter address. -/
theorem replay_pc {κ : Nat} (prog : Program) (image : MemImage κ)
    (fuel : Nat) (regs : Regs K) (states : List (Regs K))
    (checked : replay prog image fuel regs = .ok states) :
    ∀ state ∈ states, ∃ pc, (addressTable prog.logSize)[addressKey state.pc]? = some pc := by
  induction fuel generalizing regs states with
  | zero =>
      rw [replay] at checked
      split at checked
      · cases checked; intro state member; cases member
      · cases checked
  | succ fuel ih =>
      rw [replay] at checked
      split at checked
      · cases checked; intro state member; cases member
      · cases advanced : stepIndexed prog image regs with
        | none => rw [advanced] at checked; cases checked
        | some next =>
            rw [advanced] at checked
            dsimp only at checked
            cases tail : replay prog image fuel next with
            | error message => rw [tail] at checked; cases checked
            | ok rest =>
                rw [tail] at checked
                have same : regs :: rest = states := Except.ok.inj checked
                subst states
                intro state member
                rcases List.mem_cons.mp member with equal | member
                · subst state
                  unfold stepIndexed at advanced
                  cases pc : (addressTable prog.logSize)[addressKey regs.pc]? with
                  | none => rw [pc] at advanced; cases advanced
                  | some index => exact ⟨index, rfl⟩
                · exact ih next rest tail state member

/-- Event recovery cannot reject genuine replay pre-states and does not read their advice cells. -/
theorem eventList_exists (memory : Memory) (metadata : Std.HashMap Nat (List Site))
    (codeLog : Nat) (states : List (Regs K))
    (pcs : ∀ state ∈ states, ∃ pc, (addressTable codeLog)[addressKey state.pc]? = some pc) :
    ∃ recovered, eventList memory metadata codeLog states = .ok recovered := by
  induction states with
  | nil => exact ⟨[], rfl⟩
  | cons regs rest ih =>
      obtain ⟨pc, found⟩ := pcs regs (List.mem_cons_self ..)
      obtain ⟨tail, recovered⟩ := ih (fun state member => pcs state (List.mem_cons_of_mem _ member))
      refine ⟨instructionEvents memory metadata pc.val regs.fp ++ tail, ?_⟩
      simp only [eventList, found, recovered, bind, Except.bind, pure, Except.pure]

/-- Checked chronological replay always admits lazy event recovery for any compiler site table. -/
theorem eventsAt_of_replay {κ : Nat} (prog : Program) (image : MemImage κ)
    (fuel : Nat) (regs : Regs K) (states : List (Regs K))
    (checked : replay prog image fuel regs = .ok states)
    (memory : Memory) (metadata : Std.HashMap Nat (List Site)) :
    ∃ recovered, eventsAt memory metadata prog.logSize states = .ok recovered := by
  obtain ⟨recovered, found⟩ := eventList_exists memory metadata prog.logSize states
    (replay_pc prog image fuel regs states checked)
  exact ⟨recovered.toArray, by rw [eventsAt, found]; rfl⟩

/-- The reader's replay consumes exactly the represented logical image and succeeds on every valid run. -/
theorem image_replay_of_valid (prog : Program) (input : PublicInput) (trace : Trace prog)
    (valid : ValidExecution prog input trace) (fuel : Nat) (enough : trace.steps ≤ fuel) :
    ∃ states, replay prog (Memory.mk (imageBytes trace.image) trace.κ).image fuel Regs.initial = .ok states ∧
      states.length = trace.steps := by
  rw [memory_image_imageBytes]
  exact replay_of_valid prog input trace valid fuel enough

/-- Valid execution fixes both actual public cells of the reader's serialized image. -/
theorem memory_public_cells (prog : Program) (input : PublicInput) (trace : Trace prog)
    (valid : ValidExecution prog input trace) :
    (Memory.mk (imageBytes trace.image) trace.κ).cell 0 = .ok input.word0 ∧
    (Memory.mk (imageBytes trace.image) trace.κ).cell 1 = .ok input.word1 := by
  have small : trace.κ < 64 := lt_of_le_of_lt valid.1.2.1 (by decide)
  have space : 1 < 2 ^ trace.κ := by
    have lower : 2 ^ minLogMem ≤ 2 ^ trace.κ := Nat.pow_le_pow_right (by decide) valid.1.1
    change 65536 ≤ 2 ^ trace.κ at lower
    omega
  let zero : Fin (2 ^ trace.κ) := ⟨0, by omega⟩
  let one : Fin (2 ^ trace.κ) := ⟨1, space⟩
  have first : trace.image zero = input.word0 :=
    Option.some.inj ((MemImage.read_gpow small trace.image zero).symm.trans valid.1.2.2.1)
  have second : trace.image one = input.word1 :=
    Option.some.inj ((MemImage.read_gpow small trace.image one).symm.trans valid.1.2.2.2)
  exact ⟨(memory_cell_imageBytes trace.image zero).trans (congrArg Except.ok first),
    (memory_cell_imageBytes trace.image one).trans (congrArg Except.ok second)⟩

/-- Every valid execution passes the complete chronological event-recovery boundary. -/
theorem events_of_valid (prog : Program) (input : PublicInput) (trace : Trace prog)
    (valid : ValidExecution prog input trace) (fuel : Nat) (enough : trace.steps ≤ fuel) :
    ∃ recovered, events prog trace.κ fuel input (imageBytes trace.image) =
      .ok (Memory.mk (imageBytes trace.image) trace.κ, recovered) := by
  obtain ⟨states, replayed, _⟩ := image_replay_of_valid prog input trace valid fuel enough
  obtain ⟨recovered, found⟩ := eventsAt_of_replay prog _ fuel Regs.initial states replayed
    (Memory.mk (imageBytes trace.image) trace.κ) sites
  obtain ⟨first, second⟩ := memory_public_cells prog input trace valid
  refine ⟨recovered, ?_⟩
  simp only [events, imageBytes_size, first, second, beq_self_eq_true, Bool.and_self,
    ↓reduceIte, replayed, found, bind, Except.bind, pure, Except.pure, Except.mapError]

/-- Assignment representation supplies the exact bytes, public input and sufficient budget for event recovery. -/
theorem represented_events (setup : Setup) (input : PublicInput) (stack : Protocol.Stack setup.program)
    (trace : Trace setup.program) (valid : ValidExecution setup.program input trace)
    (represented : Arithmetization.AssignmentRepresents stack.execution trace) :
    ∃ recovered, events setup.program (Arithmetization.imageOf stack.execution.data).1
      (stack.execution.occurrences.length + 1) (imageInput (stackImage stack)) (stackImage stack) =
      .ok (Memory.mk (imageBytes trace.image) trace.κ, recovered) := by
  have logarithm := congrArg Sigma.fst represented.image_eq
  rw [represented_imageInput input stack trace valid represented, logarithm,
    represented_stackImage stack trace represented]
  exact events_of_valid setup.program input trace valid _
    (Nat.le_of_lt (represented_replay_fuel stack trace represented))

/-- The actual valid execution image accepts each claim count established by its source assertion. -/
theorem source_meta_count_in_trace (prog : Program) (input : PublicInput) (trace : Trace prog)
    (valid : ValidExecution prog input trace)
    (ast : Dsl.Ast) (env : Dsl.Env) (name : String) (binding : Dsl.Binding) (value : E) (line : Nat)
    (found : Dsl.lookup env name = some binding) (scalar : binding.value = .scalar value)
    (assertion : Dsl.Statement ast trace.image.read env
      (.assertLt line (.var name) (.const GuestLayout.maxClaims)) (.next env)) :
    ∃ count, count < GuestLayout.maxClaims ∧ value = ofK (gpow count) ∧
      (Memory.mk (imageBytes trace.image) trace.κ).count value GuestLayout.maxClaims = .ok count := by
  have small : trace.κ < 64 := lt_of_le_of_lt valid.1.2.1 (by decide)
  have minimum : 2 ^ minLogMem ≤ 2 ^ trace.κ :=
    Nat.pow_le_pow_right (by decide) valid.1.1
  exact source_meta_count ast trace.image.read env name binding value line
    (Memory.mk (imageBytes trace.image) trace.κ) small minimum found scalar assertion

end LeanVmSecurity.Recursion.GuestReader
