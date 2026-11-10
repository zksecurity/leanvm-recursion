/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FrameTransfers

/-! Exact VM prefix decomposition and register-save constraints for source call boundaries. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Register-save dereferences expose the actual frame and the VM's two-instruction return address. -/
def instructionEquationAt (pc : K) (ins : Instr) : Option Equation :=
  match ins with
  | .deref a b _ .fp => some ⟨.load (.local a) b, .frame 1⟩
  | .deref a b _ .pc => some ⟨.load (.local a) b, .constant (ofK (g ^ 2 * pc))⟩
  | _ => instructionEquation ins

/-- Every dereference constrains its indirect destination to the source selected by its register mode. -/
theorem derefEquation_sound (read : K → Option E) (r next : Regs K) (a b c : K)
    (mode : DerefMode) (source : Term)
    (sourceSound : ∀ value, source.eval read r.fp = some (derefSource mode r value))
    (execution : executeWith read r (.deref a b c mode) = some next) :
    (Equation.mk (.load (.local a) b) source).Holds read r.fp := by
  have vc : instructionVC read r (.deref a b c mode)
      (fun _ => (Equation.mk (.load (.local a) b) source).Holds read r.fp) := by
    intro p hp hk v3 _ v2 hv2 equation
    refine ⟨v2, ?_, equation ▸ sourceSound v3⟩
    simp only [Term.eval, hp]
    change ((guard (IsInK p) : Option Unit) >>= fun _ => read (p.limb 0 * b)) = some v2
    have hg : (guard (IsInK p) : Option Unit) = some () := by
      simp only [guard, hk, ↓reduceIte, pure]
    rw [hg]
    exact hv2
  exact (instructionVC_iff _ _ _ _).mp vc next execution

/-- Register-save equations follow from the exact reference instruction, including all required reads. -/
theorem instructionEquationAt_sound (read : K → Option E) (r next : Regs K) (ins : Instr)
    (eq : Equation) (extracted : instructionEquationAt r.pc ins = some eq)
    (execution : executeWith read r ins = some next) : eq.Holds read r.fp := by
  cases ins with
  | xor | mulNative | setConstant | jump | keccak =>
    apply instructionEquation_sound read r next _ eq _ execution
    exact extracted
  | deref a b c mode =>
    cases mode with
    | cell => exact instructionEquation_sound read r next (.deref a b c .cell) eq extracted execution
    | fp =>
      cases extracted
      exact derefEquation_sound read r next a b c .fp (.frame 1)
        (by intro value; simp only [Term.eval, derefSource, mul_one]) execution
    | pc =>
      cases extracted
      exact derefEquation_sound read r next a b c .pc (.constant (ofK (g ^ 2 * r.pc)))
        (by intro value; rfl) execution

/-- A prefix's fact set retains exact PCs for saves and all operand base-field checks. -/
def prefixFacts (start : Nat) (code : List Instr) : List Equation × List Term :=
  ((code.zipIdx).filterMap fun (ins, i) => instructionEquationAt (gpow (start + i)) ins,
    code.flatMap instructionBaseFacts)

/-- Successful runs through a checked nonjump prefix execute its exact length and leave the exact fallthrough registers. -/
theorem linearPrefix_split {κ : Nat} (prog : Program) (image : MemImage κ)
    (code : List Instr) (start steps : Nat) (fp : K)
    (before : start + code.length < 2 ^ prog.logSize - 1)
    (fetched : ∀ i ins, code[i]? = some ins →
      prog.fetch (gpow (start + i)) = some ins ∧ ins.opcode ≠ .jump)
    (execution : run prog image steps ⟨gpow start, fp⟩ = some (Regs.final prog)) :
    ∃ remaining, steps = code.length + remaining ∧
      run prog image code.length ⟨gpow start, fp⟩ = some ⟨gpow (start + code.length), fp⟩ ∧
      run prog image remaining ⟨gpow (start + code.length), fp⟩ = some (Regs.final prog) := by
  induction code generalizing start steps with
  | nil => exact ⟨steps, (Nat.zero_add steps).symm, rfl, execution⟩
  | cons ins rest ih =>
    have hs : start < 2 ^ prog.logSize - 1 := by simp only [List.length_cons] at before; omega
    have hn := beforeSentinel prog start fp hs
    cases steps with
    | zero => exact False.elim (hn (Option.some.inj execution))
    | succ steps =>
      rw [run_succ_of_ne hn] at execution
      obtain ⟨next, step, tail⟩ := Option.bind_eq_some_iff.mp execution
      have head := fetched 0 ins (by simp only [List.getElem?_cons_zero])
      simp only [Nat.add_zero] at head
      have he := execute_of_step head.1 step
      have hnext := executeWith_fallthrough image.read _ next ins head.2 he
      have hregs : next = ⟨gpow (start + 1), fp⟩ := by
        rw [hnext]; simp only [Regs.next, gpow_succ]
      rw [hregs] at tail step
      have restBefore : start + 1 + rest.length < 2 ^ prog.logSize - 1 := by
        simp only [List.length_cons] at before; omega
      have restFetched : ∀ i chosen, rest[i]? = some chosen →
          prog.fetch (gpow (start + 1 + i)) = some chosen ∧ chosen.opcode ≠ .jump := by
        intro i chosen hi
        have h := fetched (i + 1) chosen hi
        simpa only [Nat.add_assoc, Nat.add_comm 1 i] using h
      obtain ⟨remaining, width, firstRun, suffix⟩ := ih (start + 1) steps restBefore restFetched tail
      refine ⟨remaining, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · rw [List.length_cons, run_succ_of_ne hn, step]
        change run prog image rest.length ⟨gpow (start + 1), fp⟩ = _
        simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length] using firstRun
      · simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length] using suffix

/-- Every fact extracted from a nonjump prefix is established by the actual instructions in any successful continuation. -/
theorem prefixFacts_sound {κ : Nat} (prog : Program) (image : MemImage κ)
    (code : List Instr) (start steps : Nat) (fp : K)
    (before : start + code.length < 2 ^ prog.logSize - 1)
    (fetched : ∀ i ins, code[i]? = some ins →
      prog.fetch (gpow (start + i)) = some ins ∧ ins.opcode ≠ .jump)
    (execution : run prog image steps ⟨gpow start, fp⟩ = some (Regs.final prog)) :
    (∀ eq ∈ (prefixFacts start code).1, eq.Holds image.read fp) ∧
    (∀ term ∈ (prefixFacts start code).2, BaseFact image.read fp term) := by
  induction code generalizing start steps with
  | nil =>
    constructor
    · intro eq member; cases member
    · intro term member; cases member
  | cons ins rest ih =>
    have hs : start < 2 ^ prog.logSize - 1 := by simp only [List.length_cons] at before; omega
    have hn := beforeSentinel prog start fp hs
    cases steps with
    | zero => exact False.elim (hn (Option.some.inj execution))
    | succ steps =>
      rw [run_succ_of_ne hn] at execution
      obtain ⟨next, step, tail⟩ := Option.bind_eq_some_iff.mp execution
      have head := fetched 0 ins (by simp only [List.getElem?_cons_zero])
      simp only [Nat.add_zero] at head
      have he := execute_of_step head.1 step
      have hnext := executeWith_fallthrough image.read _ next ins head.2 he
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
      have ht := ih (start + 1) steps restBefore restFetched tail
      constructor
      · intro eq member
        obtain ⟨⟨chosen, index⟩, present, extracted⟩ := List.mem_filterMap.mp member
        have selected := List.mem_zipIdx_iff_getElem?.mp present
        cases index with
        | zero =>
          have same : chosen = ins := Option.some.inj selected.symm
          subst chosen
          simp only [Nat.add_zero] at extracted
          exact instructionEquationAt_sound image.read ⟨gpow start, fp⟩ next ins eq extracted he
        | succ index =>
          apply ht.1 eq
          apply List.mem_filterMap.mpr
          refine ⟨(chosen, index), List.mem_zipIdx_iff_getElem?.mpr selected, ?_⟩
          simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1 index] using extracted
      · intro term member
        rcases List.mem_append.mp member with first | later
        · exact instructionBaseFacts_sound image.read _ next ins he term first
        · exact ht.2 term later

/-- A taken jump uses the actual base-field destination and frame values read by the VM. -/
theorem executeJump_taken (read : K → Option E) (r next : Regs K) (c d f target frame : K)
    (condition : read (r.fp * c) = some 1)
    (destination : read (r.fp * d) = some (ofK target))
    (pointer : read (r.fp * f) = some (ofK frame))
    (execution : executeWith read r (.jump c d f) = some next) : next = ⟨target, frame⟩ := by
  have vc : instructionVC read r (.jump c d f) (fun result => result = ⟨target, frame⟩) := by
    intro x hx y hy z hz _
    rw [condition] at hx
    rw [destination] at hy
    rw [pointer] at hz
    cases hx; cases hy; cases hz
    simp only [one_ne_zero, ↓reduceIte, limb_ofK]
    rfl
  exact (instructionVC_iff _ _ _ _).mp vc next execution

/-- An untaken jump still checks every operand but preserves the caller frame at fallthrough. -/
theorem executeJump_untaken (read : K → Option E) (r next : Regs K) (c d f : K)
    (condition : read (r.fp * c) = some 0)
    (execution : executeWith read r (.jump c d f) = some next) : next = r.next := by
  have vc : instructionVC read r (.jump c d f) (fun result => result = r.next) := by
    intro x hx _ _ _ _ _
    rw [condition] at hx
    cases hx
    rfl
  exact (instructionVC_iff _ _ _ _).mp vc next execution

/-- A forced jump consumes one actual transition and exports the shorter successful continuation. -/
theorem jump_split {κ : Nat} (prog : Program) (image : MemImage κ) (pc fp : K) (steps : Nat)
    (c d f target frame : K) (notFinal : (⟨pc, fp⟩ : Regs K) ≠ Regs.final prog)
    (fetched : prog.fetch pc = some (.jump c d f))
    (condition : image.read (fp * c) = some 1)
    (destination : image.read (fp * d) = some (ofK target))
    (pointer : image.read (fp * f) = some (ofK frame))
    (execution : run prog image steps ⟨pc, fp⟩ = some (Regs.final prog)) :
    ∃ remaining, steps = remaining + 1 ∧
      run prog image remaining ⟨target, frame⟩ = some (Regs.final prog) := by
  cases steps with
  | zero => exact False.elim (notFinal (Option.some.inj execution))
  | succ steps =>
    rw [run_succ_of_ne notFinal] at execution
    obtain ⟨next, head, tail⟩ := Option.bind_eq_some_iff.mp execution
    have entered := executeJump_taken image.read ⟨pc, fp⟩ next c d f target frame
      condition destination pointer (execute_of_step fetched head)
    subst next
    exact ⟨steps, rfl, tail⟩

end LeanVmSecurity.Recursion.Translation.Dsl
