/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractCalls

/-! Raw observations resume through independently proved complete contracts at exact saved registers. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.RawSummary
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A caller is base-field valued by pure field closure or by an independently established actual access. -/
inductive CallerEvidence where
  /-- Exact symbolic frame arithmetic requires no memory access. -/
  | base (proof : BaseProof)
  /-- A defined caller-relative read establishes the original pointer's base-field membership. -/
  | read (offset : K) (proof : EqualityProof)

/-- Every caller-membership certificate retains its exact symbolic endpoint. -/
def CallerEvidence.check (premises : List Equation) (caller : Term) : CallerEvidence → Bool
  | .base proof => proof.check [] == some caller
  | .read offset proof => checkTermEq premises (.load caller offset) (.load caller offset) proof

/-- Independently checked caller evidence yields the exact base-field caller value. -/
theorem CallerEvidence.sound (premises : List Equation) (caller : Term) (evidence : CallerEvidence)
    (checked : evidence.check premises caller = true) (read : K → Option E) (root : K)
    (valid : ∀ equation ∈ premises, equation.Holds read root) :
    ∃ value, caller.eval read root = some (ofK value) := by
  cases evidence with
  | base proof =>
    have checked : proof.check [] = some caller := by simpa only [CallerEvidence.check, beq_iff_eq] using checked
    obtain ⟨address, evaluated, base⟩ := proof.check_sound [] read root
      (by intro term member; cases member) caller checked
    obtain ⟨value, rfl⟩ := (isInK_iff address).mp base
    exact ⟨value, evaluated⟩
  | read offset proof =>
    obtain ⟨word, accessed, _⟩ := checkTermEq_sound premises _ _ proof read root valid checked
    obtain ⟨address, evaluated, tail⟩ := Option.bind_eq_some_iff.mp accessed
    have base : IsInK address := by
      by_contra missing
      simp only [guard, missing, ↓reduceIte] at tail
      contradiction
    obtain ⟨value, rfl⟩ := (isInK_iff address).mp base
    exact ⟨value, evaluated⟩

/-- A raw callee continuation retains its exact contract, caller frame, return address and assumptions. -/
structure Certificate where
  /-- The already checked complete contract. -/
  index : Nat
  /-- The actual saved return address. -/
  resume : Nat
  /-- The exact caller frame in the original observation environment. -/
  caller : Term
  /-- The saved PC is the selected continuation. -/
  pcProof : EqualityProof
  /-- The saved FP is the selected caller. -/
  fpProof : EqualityProof
  /-- The exact symbolic caller frame has an independently checked base-field interpretation. -/
  callerBase : CallerEvidence
  /-- Every callee assumption is independently established at this exact frame. -/
  assumptions : List Preconditions.Evidence

/-- A raw summary accepts only an exact callee entry and its independently checked saved ABI registers. -/
def check (contracts : Array ContractCalls.Contract) (start : Nat) (frame : Term)
    (premises : List Equation) (certificate : Certificate) : Option ContractCalls.Contract := do
  let contract ← contracts[certificate.index]?
  guard (start = contract.home.entry)
  guard (checkTermEq premises (.load frame 1) (.constant (ofK (gpow certificate.resume))) certificate.pcProof)
  guard (checkTermEq premises (.load frame g) certificate.caller certificate.fpProof)
  guard (certificate.callerBase.check premises certificate.caller)
  guard (Preconditions.check premises frame contract.equations certificate.assumptions)
  pure contract

/-- Exact raw summaries return to the same execution and export only their proved contract postconditions. -/
theorem check_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction)
    (contracts : Array ContractCalls.Contract) (start : Nat) (frame : Term) (premises : List Equation)
    (certificate : Certificate) (contract : ContractCalls.Contract)
    (checked : check contracts start frame premises certificate = some contract)
    (sound : ∀ item ∈ contracts, ContractCalls.Correct ast raw item)
    {κ : Nat} (image : MemImage κ) (memoryBound : κ ≤ maxLogMem)
    (initialized : GlobalInitialization.Facts raw image.read) (steps : Nat) (root fp : K)
    (pointer : frame.eval image.read root = some (ofK fp))
    (valid : ∀ equation ∈ premises, equation.Holds image.read root)
    (execution : run (Range.program raw) image steps ⟨gpow start, fp⟩ = some (Regs.final (Range.program raw))) :
    ∃ caller remaining, certificate.caller.eval image.read root = some (ofK caller) ∧ remaining < steps ∧
      run (Range.program raw) image remaining ⟨gpow certificate.resume, caller⟩ = some (Regs.final (Range.program raw)) ∧
      ∀ equation ∈ premises ++ contract.postconditions.map (Postconditions.inFrame frame), equation.Holds image.read root := by
  obtain ⟨selected, found, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨entry, checked⟩ := guard_some checked
  obtain ⟨pcChecked, checked⟩ := guard_some checked
  obtain ⟨fpChecked, checked⟩ := guard_some checked
  obtain ⟨callerChecked, checked⟩ := guard_some checked
  obtain ⟨assumptions, same⟩ := guard_some checked
  cases same
  subst start
  obtain ⟨pc, pcRead, pcLiteral⟩ := checkTermEq_sound premises _ _ certificate.pcProof image.read root valid pcChecked
  cases pcLiteral
  have savedPc : image.read fp = some (ofK (gpow certificate.resume)) := by
    simpa only [Term.eval, mul_one] using (Term.inFrame_sound frame (.local 1) image.read root fp pointer).symm.trans pcRead
  obtain ⟨caller, callerValue⟩ := certificate.callerBase.sound premises certificate.caller callerChecked image.read root valid
  obtain ⟨saved, fpRead, fpValue⟩ := checkTermEq_sound premises _ _ certificate.fpProof image.read root valid fpChecked
  rw [callerValue] at fpValue
  cases fpValue
  have savedFp : image.read (fp * g) = some (ofK caller) :=
    (Term.inFrame_sound frame (.local g) image.read root fp pointer).symm.trans fpRead
  have calleeFacts := Preconditions.sound premises frame contract.equations certificate.assumptions assumptions
    image memoryBound root fp pointer valid
  obtain ⟨actual, output, remaining, _, _, _, _, _, less, continued, postconditions⟩ :=
    sound contract (Array.mem_of_getElem? found) image memoryBound initialized steps fp (gpow certificate.resume) caller
      (contract.map.environment image.read fp) (contract.map.represents_environment image.read fp)
      calleeFacts (by intro term member; cases member) savedPc savedFp execution
  refine ⟨caller, remaining, callerValue, less, continued, ?_⟩
  intro equation member
  rcases List.mem_append.mp member with old | extra
  · exact valid equation old
  · exact Postconditions.rebase_sound _ frame image.read root fp pointer postconditions equation extra

end LeanVmSecurity.Recursion.Translation.Dsl.RawSummary
