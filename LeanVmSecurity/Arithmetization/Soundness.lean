/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Arithmetization.Statement

/-! Constraints-to-execution theorem interfaces. The selected execution stops at the first complete halting pair. Closed walks allowed by state balance remain padding, not extra execution steps. -/

@[expose] public section

namespace LeanVmSecurity.Arithmetization

open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Memory balance, nonzero counters, and the read cap bind every instruction read to one word of the committed write-once image. -/
theorem memory_channel_sound {prog : Program} {input : PublicInput} {w : Witness prog}
    (h : SatisfiedBy prog input w) :
    ∀ m ∈ w.messages MemPull .pull,
      (imageOf w.data).2.read m.addr = some (E.ofLimbs m.v[0] m.v[1] m.v[2]) := by
  sorry

/-- Two reads at the same address, including target/output accesses, must carry exactly the same word. -/
theorem memory_write_once {prog : Program} {input : PublicInput} {w : Witness prog}
    (h : SatisfiedBy prog input w) :
    ∀ a ∈ w.messages MemPull .pull, ∀ b ∈ w.messages MemPull .pull,
      a.addr = b.addr → a.v = b.v := by
  sorry

/-- Bytecode balance binds every instruction-row tuple, including all ten operands and layout flags, to the public program at its program counter. -/
theorem bytecode_channel_sound {prog : Program} {input : PublicInput} {w : Witness prog}
    (h : SatisfiedBy prog input w) :
    ∀ b ∈ w.messages BytecodePull .pull,
      ∃ ins, prog.fetch b.pc = some ins ∧ #v[b.opcode] ++ b.op = entry ins := by
  sorry

/-- Every row is a real program step over the committed image; lookup guarantees are conclusions of the balanced bus rather than assumptions of the global theorem. -/
theorem row_step_sound {prog : Program} {input : PublicInput} {w : Witness prog}
    (h : SatisfiedBy prog input w) (occ : RowOccurrence w) :
    ∃ source target,
      w.rowStates occ .pull = [source] ∧ w.rowStates occ .push = [target] ∧
      step prog (imageOf w.data).2 source = some target := by
  sorry

/-- A non-JUMP sentinel would fall through to a bytecode address with no incoming row; natural-multiplicity state balance forbids any row at that counter, including an outgoing row at the full halting pair. -/
theorem no_row_at_sentinel {prog : Program} {input : PublicInput} {w : Witness prog}
    (hwf : WellFormedBytecode prog) (h : SatisfiedBy prog input w) :
    ∀ occ : RowOccurrence w, ∀ source ∈ w.rowStates occ .pull, source.pc ≠ prog.finalPc := by
  sorry

/-- Row-local constraints, natural-multiplicity bus balance, count/read caps, the separate Keccak permutation relation, and public boundaries recover a valid halting execution with exactly the committed memory image. The represented execution selects a first-hit path and omits closed walks. -/
theorem constraints_to_execution {prog : Program} {input : PublicInput} {w : Witness prog}
    (hwf : WellFormedBytecode prog) (h : SatisfiedBy prog input w) :
    ∃ trace : Trace prog, ValidExecution prog input trace ∧ AssignmentRepresents w trace := by
  sorry

end LeanVmSecurity.Arithmetization
