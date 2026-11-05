/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Arithmetization.Rows
public import LeanVmSecurity.Arithmetization.State

/-! Constraints-to-execution theorem interfaces. The selected execution stops at the first complete halting pair. Closed walks allowed by state balance remain padding, not extra execution steps. -/

@[expose] public section

namespace LeanVmSecurity.Arithmetization

open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Memory balance, nonzero counters, and the read cap bind every instruction read to one word of the committed write-once image. -/
theorem memory_channel_sound {prog : Program} {input : PublicInput} {w : Witness prog}
    (h : SatisfiedBy prog input w) :
    ∀ m ∈ w.messages MemPull .pull,
      (imageOf w.data).2.read m.addr = some (E.ofLimbs m.v[0] m.v[1] m.v[2]) := by
  intro m hm
  have hl := lookup_sound _ _ _ (w.memory_lookup_balanced h.balanced.2.1)
    ⟨?_, ?_⟩ (MemMsg.lookup m) (List.mem_map.mpr ⟨m, hm, rfl⟩)
  · obtain ⟨i, hi, hv⟩ := hl
    apply (MemImage.read_eq_some_iff (by
      have := h.caps.memory_size.2
      change (imageOf w.data).1 ≤ 32 at this
      omega) _).mpr
    refine ⟨i, hi, ?_⟩
    have he := congrArg (fun v : Vector K 3 ↦ E.ofLimbs v[0] v[1] v[2]) hv
    simpa only [MemMsg.lookup, Vector.getElem_mk, List.getElem_toArray,
      List.getElem_cons_zero, List.getElem_cons_succ, ofLimbs_limb] using he.symm
  · intro r hr
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
    exact h.counts.1 m hm
  · simp only [List.length_map]
    have := h.caps.read_cap
    unfold Witness.readCount at this
    omega

/-- Two reads at the same address, including target/output accesses, must carry exactly the same word. -/
theorem memory_write_once {prog : Program} {input : PublicInput} {w : Witness prog}
    (h : SatisfiedBy prog input w) :
    ∀ a ∈ w.messages MemPull .pull, ∀ b ∈ w.messages MemPull .pull,
      a.addr = b.addr → a.v = b.v := by
  intro a ha b hb hab
  have ha' := memory_channel_sound h a ha
  have hb' := memory_channel_sound h b hb
  rw [hab, hb'] at ha'
  have he := Option.some.inj ha'
  apply Vector.ext
  intro i hi
  have hl := congrArg (fun x : E ↦ x.limb ⟨i, hi⟩) he
  interval_cases i <;> simpa [limb_ofLimbs] using hl.symm

/-- Bytecode balance binds every instruction-row tuple, including all ten operands and layout flags, to the public program at its program counter. -/
theorem bytecode_channel_sound {prog : Program} {input : PublicInput} {w : Witness prog}
    (h : SatisfiedBy prog input w) :
    ∀ b ∈ w.messages BytecodePull .pull,
      ∃ ins, prog.fetch b.pc = some ins ∧ #v[b.opcode] ++ b.op = entry ins := by
  intro b hb
  have hl := lookup_sound _ _ _ (w.bytecode_lookup_balanced h.balanced.2.2)
    ⟨?_, ?_⟩ (BytecodeMsg.lookup b) (List.mem_map.mpr ⟨b, hb, rfl⟩)
  · obtain ⟨i, hi, hv⟩ := hl
    exact ⟨prog.code i, (prog.fetch_eq_some_iff).mpr ⟨i, hi, rfl⟩, hv⟩
  · intro r hr
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
    exact h.counts.2 b hb
  · simp only [List.length_map]
    have := h.caps.read_cap
    unfold Witness.readCount at this
    omega

/-- Balanced lookups supply every guarantee consumed by the local table soundness proofs. -/
theorem Witness.row_fullGuarantees {prog : Program} {input : PublicInput} {w : Witness prog}
    (h : SatisfiedBy prog input w) (op : Opcode) {row : Array K} (hr : row ∈ w.rows op) :
    (opcodeOperations op).FullGuarantees (w.environment op row) := by
  intro i hi
  have hc := opcode_interaction_channel op i hi
  rcases hc with hd | hc | hc | hc
  · intro hp
    cases hd.symm.trans hp
  · rcases i with ⟨channel, direction, mult, msg⟩
    dsimp only at hc
    subst channel
    intro _ _
    trivial
  · have hm := w.message_of_interaction op hr i hi MemPull hc .pull
    rcases i with ⟨channel, direction, mult, msg⟩
    dsimp only at hc
    subst channel
    intro hd _
    have hread := memory_channel_sound h _ (hm hd)
    simpa only [AbstractInteraction.eval, interactionMessage_vector, MemPull, w.environment_data] using hread
  · have hm := w.message_of_interaction op hr i hi BytecodePull hc .pull
    rcases i with ⟨channel, direction, mult, msg⟩
    dsimp only at hc
    subst channel
    intro hd _
    obtain ⟨ins, _, he⟩ := bytecode_channel_sound h _ (hm hd)
    have hdec := decode_eq_some_iff.mpr he
    refine ⟨ins, ?_⟩
    simpa only [AbstractInteraction.eval, interactionMessage_vector] using hdec

/-- A row's local semantic instruction is exactly the instruction fetched from the public program. -/
theorem row_instruction_sound {prog : Program} {input : PublicInput} {w : Witness prog}
    (h : SatisfiedBy prog input w) (occ : RowOccurrence w) :
    ∃ source target ins,
      w.rowStates occ .pull = [source] ∧ w.rowStates occ .push = [target] ∧
      prog.fetch source.pc = some ins ∧
      execute (imageOf w.data).2 source ins = some target := by
  rcases occ with ⟨op, j⟩
  have hr := List.getElem_mem j.isLt (l := w.rows op)
  obtain ⟨source, target, b, ins, hp, hq, hb, hpc, he, hexec⟩ :=
    opcode_row_sound op (w.environment op (w.rows op)[j])
      (Circuit.can_replace_soundness (h.constraints op _ hr).2 (w.row_fullGuarantees h op hr))
      (by intro hop; subst op; exact h.keccak _ hr)
  have hbrow : w.rowMessages op (w.rows op)[j.val] BytecodePull .pull = [b] := by
    simpa only [Witness.rowMessages, Fin.getElem_fin] using hb
  have hb' : b ∈ w.messages BytecodePull .pull :=
    w.rowMessages_subset op hr BytecodePull .pull (by rw [hbrow]; exact List.mem_cons_self)
  obtain ⟨actual, hf, he'⟩ := bytecode_channel_sound h b hb'
  have ha : actual = ins := entry_injective (he'.symm.trans he)
  subst actual
  rw [hpc] at hf
  rw [w.environment_data] at hexec
  exact ⟨source, target, ins, hp, hq, hf, hexec⟩

/-- Every row is a real program step over the committed image; lookup guarantees are conclusions of the balanced bus rather than assumptions of the global theorem. -/
theorem row_step_sound {prog : Program} {input : PublicInput} {w : Witness prog}
    (h : SatisfiedBy prog input w) (occ : RowOccurrence w) :
    ∃ source target,
      w.rowStates occ .pull = [source] ∧ w.rowStates occ .push = [target] ∧
      step prog (imageOf w.data).2 source = some target := by
  obtain ⟨source, target, ins, hp, hq, hf, hexec⟩ := row_instruction_sound h occ
  exact ⟨source, target, hp, hq, (step_of_fetch_eq_some hf).trans hexec⟩

/-- Every state pull belongs to a row whose program counter fetches a public instruction. -/
theorem state_pull_fetch_sound {prog : Program} {input : PublicInput} {w : Witness prog}
    (h : SatisfiedBy prog input w) {source : Regs K}
    (hm : source ∈ w.messages StatePull .pull) : ∃ ins, prog.fetch source.pc = some ins := by
  have he := w.state_messages .pull
  simp only [ite_true] at he
  rw [he] at hm
  obtain ⟨occ, _, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨s, t, ins, hp, _, hf, _⟩ := row_instruction_sound h occ
  rw [hp, List.mem_singleton] at hm
  subst source
  exact ⟨ins, hf⟩

/-- Every successful non-JUMP instruction falls through to the next program counter. -/
theorem execute_nonjump_next {κ : ℕ} {mem : MemImage κ} {source target : Regs K}
    {ins : Instr} (hn : ins.opcode ≠ .jump) (he : execute mem source ins = some target) :
    target = source.next := by
  cases ins <;> simp only [Instr.opcode] at hn
  case jump => exact (hn rfl).elim
  all_goals
    simp only [execute, executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at he
    aesop

/-- A non-JUMP sentinel would fall through to a bytecode address with no incoming row; natural-multiplicity state balance forbids any row at that counter, including an outgoing row at the full halting pair. -/
theorem no_row_at_sentinel {prog : Program} {input : PublicInput} {w : Witness prog}
    (hwf : WellFormedBytecode prog) (h : SatisfiedBy prog input w) :
    ∀ occ : RowOccurrence w, ∀ source ∈ w.rowStates occ .pull, source.pc ≠ prog.finalPc := by
  intro occ source hm hpc
  obtain ⟨s, target, ins, hp, hq, hf, hexec⟩ := row_instruction_sound h occ
  rw [hp, List.mem_singleton] at hm
  subst source
  let last : Fin (2 ^ prog.logSize) :=
    ⟨2 ^ prog.logSize - 1, Nat.sub_lt (Nat.two_pow_pos _) (by decide)⟩
  have hlast : prog.fetch s.pc = some (prog.code last) := by
    rw [hpc]
    exact prog.fetch_gpow last
  have hins : ins = prog.code last := Option.some.inj (hf.symm.trans hlast)
  have hn : ins.opcode ≠ .jump := by rw [hins]; exact hwf.1
  have ht := execute_nonjump_next hn hexec
  have hbound : 2 ^ prog.logSize ≤ 2 ^ 32 :=
    Nat.pow_le_pow_right (by decide) prog.logSize_le
  have hsucc : g * prog.finalPc = gpow (2 ^ prog.logSize) := by
    unfold Program.finalPc
    rw [← gpow_succ, Nat.sub_add_cancel (Nat.one_le_two_pow)]
  have htpc : target.pc = gpow (2 ^ prog.logSize) := by
    rw [ht, Regs.next, hpc, hsucc]
  have hbad : prog.fetch target.pc = none := by
    rw [htpc, Program.fetch, gLog?_gpow_eq_none le_rfl (by omega), Option.map_none]
  have hnotfinal : target ≠ Regs.final prog := by
    intro heq
    have he := congrArg Regs.pc heq
    rw [htpc] at he
    have hidx := gpow_injOn (by omega : 2 ^ prog.logSize < 2 ^ 64 - 1)
      (by have := Nat.two_pow_pos prog.logSize; omega : 2 ^ prog.logSize - 1 < 2 ^ 64 - 1) he
    have := Nat.two_pow_pos prog.logSize
    omega
  have hpush : target ∈ w.messages StatePush .push := by
    have he := w.state_messages .push
    simp only [reduceCtorEq, ite_false] at he
    rw [he]
    exact List.mem_flatMap.mpr ⟨occ, w.mem_occurrences occ, hq ▸ List.mem_cons_self⟩
  have hb := h.balanced.1
  change (Regs.initial :: w.messages StatePush .push).Perm
    (Regs.final prog :: w.messages StatePull .pull) at hb
  have hpull := hb.mem_iff.mp (List.mem_cons_of_mem _ hpush)
  rcases List.mem_cons.mp hpull with heq | hpull
  · exact hnotfinal heq
  · obtain ⟨actual, ha⟩ := state_pull_fetch_sound h hpull
    rw [hbad] at ha
    cases ha

/-- Row-local constraints, natural-multiplicity bus balance, count/read caps, the separate Keccak permutation relation, and public boundaries recover a valid halting execution with exactly the committed memory image. The represented execution selects a first-hit path and omits closed walks. -/
theorem constraints_to_execution {prog : Program} {input : PublicInput} {w : Witness prog}
    (hwf : WellFormedBytecode prog) (h : SatisfiedBy prog input w) :
    ∃ trace : Trace prog, ValidExecution prog input trace ∧ AssignmentRepresents w trace := by
  classical
  choose source target hp hq hstep using row_step_sound h
  have hpush : w.messages StatePush .push = w.occurrences.map target := by
    simpa only [reduceCtorEq, ite_false, hq, ← List.map_eq_flatMap] using
      w.state_messages .push
  have hpull : w.messages StatePull .pull = w.occurrences.map source := by
    simpa only [ite_true, hp, ← List.map_eq_flatMap] using w.state_messages .pull
  have hb := h.balanced.1
  change (Regs.initial :: w.messages StatePush .push).Perm
    (Regs.final prog :: w.messages StatePull .pull) at hb
  rw [hpush, hpull] at hb
  obtain ⟨path, hw, hn, _, _, _⟩ := balanced_walk_decomposition source target
    w.occurrences w.occurrences_nodup Regs.initial (Regs.final prog) hb
  have hnonfinal (occ : RowOccurrence w) : source occ ≠ Regs.final prog := by
    intro heq
    exact no_row_at_sentinel hwf h occ (source occ) (by rw [hp]; simp)
      (congrArg Regs.pc heq)
  let trace : Trace prog := ⟨(imageOf w.data).1, (imageOf w.data).2, path.length⟩
  refine ⟨trace, ⟨h.boundary, hw.execution (fun e _ ↦ hstep e) (fun e _ ↦ hnonfinal e)⟩,
    rfl, ?_⟩
  refine ⟨(fun j ↦ path[j.val]), ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    exact (List.Nodup.getElem_inj_iff hn).mp hij
  · intro j
    obtain ⟨h₁, h₂⟩ := hw.run_prefixes (fun e _ ↦ hstep e) (fun e _ ↦ hnonfinal e) j.val j.isLt
    exact ⟨source path[j.val], target path[j.val], h₁, h₂, hp _, hq _⟩

end LeanVmSecurity.Arithmetization
