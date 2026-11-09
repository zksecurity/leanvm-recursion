/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Semantics.Execution

/-! Weakest liberal verification conditions over committed memory and exact VM runs. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A successful optional computation must satisfy its continuation. -/
def readVC {α : Type} (value : Option α) (post : α → Prop) : Prop :=
  ∀ x, value = some x → post x

/-- Optional sequencing generates a universally quantified intermediate value. -/
theorem readVC_bind {α β : Type} (value : Option α) (f : α → Option β) (post : β → Prop) :
    readVC (value >>= f) post ↔ readVC value (fun x => readVC (f x) post) := by
  cases value <;> simp [readVC]

/-- A pure computation generates its postcondition. -/
theorem readVC_some {α : Type} (value : α) (post : α → Prop) :
    readVC (some value) post ↔ post value := by
  simp only [readVC, Option.some.injEq, forall_eq']

/-- A failed computation generates no obligation in partial correctness. -/
theorem readVC_none {α : Type} (post : α → Prop) : readVC (none : Option α) post := by
  intro x h
  cases h

/-- A checked relation becomes an implication, preserving universal advice quantification. -/
theorem readVC_guard (p : Prop) [Decidable p] (post : Unit → Prop) :
    readVC (guard p : Option Unit) post ↔ (p → post ()) := by
  by_cases h : p
  · simp only [guard, h, ↓reduceIte]
    constructor
    · intro hw _; exact hw () rfl
    · intro hp x hx; cases x; exact hp True.intro
  · simp [guard, readVC, h]

/-- Symbolic instruction conditions retain all reads, base-field checks and Keccak constraints. -/
def instructionVC (read : K → Option E) (r : Regs K) (ins : Instr)
    (post : Regs K → Prop) : Prop :=
  match ins with
  | .xor a b c =>
    readVC (read (r.fp * a)) fun va => readVC (read (r.fp * b)) fun vb =>
      readVC (read (r.fp * c)) fun vc => vc = va + vb → post r.next
  | .mulNative a b c =>
    readVC (read (r.fp * a)) fun va => readVC (read (r.fp * b)) fun vb =>
      readVC (read (r.fp * c)) fun vc => vc = va * vb → post r.next
  | .setConstant o k => readVC (read (r.fp * o)) fun v => v = k → post r.next
  | .deref o1 o2 o3 mode =>
    readVC (read (r.fp * o1)) fun p => IsInK p →
      readVC (read (r.fp * o3)) fun v3 => readVC (read (p.limb 0 * o2)) fun v2 =>
        v2 = derefSource mode r v3 → post r.next
  | .jump oc od of =>
    readVC (read (r.fp * oc)) fun c => readVC (read (r.fp * od)) fun d =>
      readVC (read (r.fp * of)) fun f => IsInK c ∧ IsInK d ∧ IsInK f →
        post (if c = 0 then r.next else ⟨d.limb 0, f.limb 0⟩)
  | .keccak om otail ob8 ocap oout oddIn oddOut =>
    readVC (readKeccakInputs read r.fp om otail ob8 ocap) fun inputs =>
      readVC (readCells read r.fp oout 13) fun outputs =>
        KeccakCells oddIn oddOut inputs outputs → post r.next

/-- Symbolic instruction conditions are exact for successful reference instruction execution. -/
theorem instructionVC_iff (read : K → Option E) (r : Regs K) (ins : Instr)
    (post : Regs K → Prop) :
    instructionVC read r ins post ↔ readVC (executeWith read r ins) post := by
  cases ins <;> simp only [executeWith, instructionVC, readVC_bind, readVC_guard,
    readVC_some, pure]

/-- Generate conditions for every successful run of exactly the given fuel. -/
def vc (fetch : K → Option Instr) (read : K → Option E) (final : Regs K)
    (post : Regs K → Prop) : Nat → Regs K → Prop
  | 0, r => post r
  | n + 1, r => r ≠ final → readVC (fetch r.pc) fun ins =>
      instructionVC read r ins (vc fetch read final post n)

/-- A known instruction reduces one VC without expanding unknown control-flow successors. -/
theorem vc_step {fetch : K → Option Instr} {read : K → Option E} {final : Regs K}
    {post : Regs K → Prop} {n : Nat} {r : Regs K} {ins : Instr}
    (hfetch : fetch r.pc = some ins)
    (condition : instructionVC read r ins (vc fetch read final post n)) :
    vc fetch read final post (n + 1) r := by
  intro _ chosen hchosen
  have he : ins = chosen := Option.some.inj (hfetch.symm.trans hchosen)
  subst chosen
  exact condition

/-- Generated conditions imply the postcondition for every exact reference run. -/
theorem vc_sound {κ : Nat} (prog : Program) (image : MemImage κ) (post : Regs K → Prop)
    (n : Nat) (r result : Regs K)
    (conditions : vc prog.fetch image.read (Regs.final prog) post n r)
    (execution : run prog image n r = some result) : post result := by
  induction n generalizing r with
  | zero => cases execution; exact conditions
  | succ n ih =>
    have hn := ne_final_of_run_succ execution
    rw [run_succ_of_ne hn] at execution
    obtain ⟨next, hs, ht⟩ := Option.bind_eq_some_iff.mp execution
    obtain ⟨ins, hf, he⟩ := Option.bind_eq_some_iff.mp hs
    have hw := conditions hn ins hf
    have hw' := (instructionVC_iff _ _ _ _).mp hw
    exact ih next (hw' next he) ht

/-- An assertion relates the fixed memory reader and current registers. -/
abbrev Assertion := (K → Option E) → Regs K → Prop

/-- An exact-length function contract is universally quantified over committed memory and advice. -/
def Contract (prog : Program) (steps : Nat) (pre post : Assertion) : Prop :=
  ∀ (κ : Nat) (image : MemImage κ) (r result : Regs K),
    pre image.read r → run prog image steps r = some result → post image.read result

/-- Discharging generated conditions establishes a function contract. -/
theorem contract_of_vc (prog : Program) (steps : Nat) (pre post : Assertion)
    (checked : ∀ (κ : Nat) (image : MemImage κ) (r : Regs K), pre image.read r →
      vc prog.fetch image.read (Regs.final prog) (post image.read) steps r) :
    Contract prog steps pre post := by
  intro κ image r result hp hr
  exact vc_sound prog image _ steps r result (checked κ image r hp) hr

/-- A callee contract composes with its continuation at the exact return registers. -/
theorem Contract.then {prog : Program} {m n : Nat} {pre middle post : Assertion}
    (callee : Contract prog m pre middle) (continuation : Contract prog n middle post) :
    Contract prog (m + n) pre post := by
  intro κ image r result hp hr
  obtain ⟨returned, hc, hk⟩ := run_prefix hr
  exact continuation κ image returned result (callee κ image r returned hp hc) hk

/-- Contracts allow strengthening the precondition and weakening the postcondition. -/
theorem Contract.consequence {prog : Program} {steps : Nat} {pre pre' post post' : Assertion}
    (contract : Contract prog steps pre post)
    (before : ∀ read r, pre' read r → pre read r)
    (after : ∀ read r, post read r → post' read r) : Contract prog steps pre' post' := by
  intro κ image r result hp hr
  exact after _ _ (contract κ image r result (before _ _ hp) hr)

/-- An inductive cutpoint invariant supplies conditions for loops of every exact length. -/
theorem vc_of_invariant (fetch : K → Option Instr) (read : K → Option E) (final : Regs K)
    (invariant post : Regs K → Prop)
    (preserved : ∀ r, invariant r → r ≠ final → readVC (fetch r.pc) fun ins =>
      instructionVC read r ins invariant)
    (finished : ∀ r, invariant r → post r) :
    ∀ n r, invariant r → vc fetch read final post n r := by
  intro n
  induction n with
  | zero => exact finished
  | succ n ih =>
    intro r hr hn ins hf
    have hw := (instructionVC_iff _ _ _ _).mp (preserved r hr hn ins hf)
    apply (instructionVC_iff _ _ _ _).mpr
    intro next he
    exact ih next (hw next he)

/-- A function summary constrains any successful exact segment that reaches its return cutpoint. -/
def FunctionContract (prog : Program) (entry : K) (returned : Regs K → Prop)
    (pre post : Assertion) : Prop :=
  ∀ (κ : Nat) (image : MemImage κ) (steps : Nat) (start result : Regs K),
    start.pc = entry → pre image.read start → run prog image steps start = some result →
    returned result → post image.read result

/-- Generated conditions at all lengths certify a function summary without a termination assumption. -/
theorem functionContract_of_vc (prog : Program) (entry : K) (returned : Regs K → Prop)
    (pre post : Assertion)
    (checked : ∀ (κ : Nat) (image : MemImage κ) (steps : Nat) (start : Regs K),
      start.pc = entry → pre image.read start →
      vc prog.fetch image.read (Regs.final prog) (fun r => returned r → post image.read r) steps start) :
    FunctionContract prog entry returned pre post := by
  intro κ image steps start result he hp hr hreturn
  exact vc_sound prog image _ steps start result (checked κ image steps start he hp) hr hreturn

/-- A verified callee summary and a verified continuation compose across an exact run split. -/
theorem FunctionContract.call {prog : Program} {entry : K} {returned : Regs K → Prop}
    {pre post : Assertion} (callee : FunctionContract prog entry returned pre post)
    {κ : Nat} (image : MemImage κ) (m n : Nat) (start result : Regs K) (goal : Prop)
    (he : start.pc = entry) (hp : pre image.read start)
    (execution : run prog image (m + n) start = some result)
    (atReturn : ∀ middle, run prog image m start = some middle → returned middle)
    (continuation : ∀ middle, returned middle → post image.read middle →
      run prog image n middle = some result → goal) : goal := by
  obtain ⟨middle, hc, hk⟩ := run_prefix execution
  have hm := atReturn middle hc
  exact continuation middle hm (callee κ image m start middle he hp hc hm) hk

/-- Every chosen interval of a valid execution is an exact run over the same committed image. -/
theorem validExecution_segment {prog : Program} {input : PublicInput} (trace : Trace prog)
    (valid : ValidExecution prog input trace) (before count after : Nat)
    (length : trace.steps = before + count + after) :
    ∃ start result, run prog trace.image before Regs.initial = some start ∧
      run prog trace.image count start = some result ∧
      run prog trace.image after result = some (Regs.final prog) := by
  have hr := valid.2
  rw [length, Nat.add_assoc] at hr
  obtain ⟨start, hs, ht⟩ := run_prefix hr
  obtain ⟨result, hc, ha⟩ := run_prefix ht
  exact ⟨start, result, hs, hc, ha⟩

end LeanVmSecurity.Recursion.Translation
