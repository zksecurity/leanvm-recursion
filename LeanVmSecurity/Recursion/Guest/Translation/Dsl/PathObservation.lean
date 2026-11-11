/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.GlobalInitialization
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Demand
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.AddressPowers
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Postconditions
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Inconsistent
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RawSummary
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.BranchFacts

/-! Finite raw execution observations prove caller facts across exact frames without assuming source execution. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.PathObservation
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Observation paths retain exact fetched instructions, exhaustive scalar cases and checked exported facts. -/
inductive Certificate where
  /-- Every requested equation has independent evidence from the observed path. -/
  | finish (proofs : List Preconditions.Evidence)
  /-- An independently checked complete callee resumes at its exact saved caller registers. -/
  | summary (certificate : RawSummary.Certificate) (rest : Certificate)
  /-- An impossible observed path requires an exact contradiction. -/
  | impossible (evidence : Inconsistent.Evidence)
  /-- Actual consecutive nonjump instructions establish their exact constraints. -/
  | consume (code : List Instr) (rest : Certificate)
  /-- The next unavoidable instruction establishes only its demanded reads. -/
  | demand (instruction : Instr) (rest : Certificate)
  /-- An initialized global cell retains its exact absolute address and independent evidence. -/
  | global (offset : Nat) (value : E) (proof : EqualityProof) (rest : Certificate)
  /-- A newly derived equation requires independent bounded-image evidence. -/
  | establish (proof : Preconditions.Evidence) (rest : Certificate)
  /-- Bounded-image consequences retain every original actual access. -/
  | closure (rest : Certificate)
  /-- A checked frame equality preserves the exact execution address. -/
  | frame (value : Term) (proof : EqualityProof) (rest : Certificate)
  /-- Every defined scalar is either zero or nonzero in the extension field. -/
  | split (value : Term) (defined : EqualityProof) (zero nonzero : Certificate)
  /-- Every possible value of an independently bounded selector is checked. -/
  | cases (selector : Term) (count : Nat) (roots : EqualityProof) (branches : Fin count → Certificate)
  /-- An actual untaken jump preserves its frame and advances one instruction. -/
  | untaken (condition : EqualityProof) (rest : Certificate)
  /-- An actual taken jump retains its exact target and advised frame. -/
  | taken (target : Nat) (condition : NonzeroProof) (destination : EqualityProof) (rest : Certificate)

/-- Observation facts stay relative to the original frame while exact instruction cursors may enter callees. -/
def check (raw : Array Translation.Pinned.RawInstruction) (contracts : Array ContractCalls.Contract) (goals : List Equation)
    (start : Nat) (frame : Term) (premises : List Equation) : Certificate → Bool
  | .finish proofs => Postconditions.check premises goals proofs
  | .summary certificate rest => match RawSummary.check contracts start frame premises certificate with
    | none => false
    | some contract => check raw contracts goals certificate.resume certificate.caller
        (premises ++ contract.postconditions.map (Postconditions.inFrame frame)) rest
  | .impossible evidence => Inconsistent.check premises evidence
  | .consume code rest => checkInterval (Range.program raw) start code &&
      check raw contracts goals (start + code.length) frame
        (premises ++ (prefixFacts start code).1.map (Postconditions.inFrame frame)) rest
  | .demand instruction rest => Demand.check raw start instruction &&
      check raw contracts goals start frame (premises ++ (Demand.equations instruction).map (Postconditions.inFrame frame)) rest
  | .global offset value proof rest => GlobalInitialization.checkCell raw offset value proof &&
      check raw contracts goals start frame (premises ++ [GlobalInitialization.cellEquation offset value]) rest
  | .establish proof rest => match proof.check premises with
    | none => false
    | some equation => check raw contracts goals start frame (premises ++ [equation]) rest
  | .closure rest => check raw contracts goals start frame (AddressPowers.facts (addressClosure premises)) rest
  | .frame value proof rest => checkTermEq premises frame value proof && check raw contracts goals start value premises rest
  | .split value defined zero nonzero => checkTermEq premises value value defined &&
      check raw contracts goals start frame (premises ++ [⟨value, .constant 0⟩]) zero &&
      check raw contracts goals start frame (premises ++ [BranchFacts.nonzeroEquation value]) nonzero
  | .cases selector count roots branches => checkTermEq premises (FiniteRoots.term selector 0 count) (.constant 0) roots &&
      (List.finRange count).all (fun i => check raw contracts goals start frame
        (premises ++ [⟨selector, .constant (ofK (gpow i.val))⟩]) (branches i))
  | .untaken condition rest => match raw[start]? with
    | some (.jump c _ _) => decide (start < 2 ^ 19 - 1) &&
        checkTermEq premises (.load frame (gpow c)) (.constant 0) condition &&
        check raw contracts goals (start + 1) frame premises rest
    | _ => false
  | .taken target condition destination rest => match raw[start]? with
    | some (.jump c d f) => decide (start < 2 ^ 19 - 1) &&
        (condition.check premises == some (.load frame (gpow c))) &&
        checkTermEq premises (.load frame (gpow d)) (.constant (ofK (gpow target))) destination &&
        check raw contracts goals target (.load frame (gpow f)) premises rest
    | _ => false

/-- A checked observation states only consequences of a successful actual execution on the identical memory image. -/
def Correct (raw : Array Translation.Pinned.RawInstruction) (goals : List Equation)
    (start : Nat) (frame : Term) (premises : List Equation) : Prop :=
  ∀ {κ : Nat} (image : MemImage κ), κ ≤ maxLogMem → GlobalInitialization.Facts raw image.read → ∀ (steps : Nat) (root fp : K),
    frame.eval image.read root = some (ofK fp) →
    (∀ equation ∈ premises, equation.Holds image.read root) →
    run (Range.program raw) image steps ⟨gpow start, fp⟩ = some (Regs.final (Range.program raw)) →
    ∀ equation ∈ goals, equation.Holds image.read root

/-- The next checked instruction has an actual transition and shorter successful continuation. -/
theorem next {κ : Nat} (raw : Array Translation.Pinned.RawInstruction) (image : MemImage κ)
    (start steps : Nat) (fp : K) (instruction : Instr)
    (checked : Demand.check raw start instruction = true)
    (execution : run (Range.program raw) image steps ⟨gpow start, fp⟩ = some (Regs.final (Range.program raw))) :
    ∃ remaining successor, executeWith image.read ⟨gpow start, fp⟩ instruction = some successor ∧
      run (Range.program raw) image remaining successor = some (Regs.final (Range.program raw)) := by
  simp only [Demand.check, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨actual, selected, same⟩ := Option.map_eq_some_iff.mp checked.2
  have fetched := Range.fetch_raw raw start actual (by omega) selected
  rw [same] at fetched
  have notFinal := beforeSentinel (Range.program raw) start fp checked.1
  cases steps with
  | zero => exact False.elim (notFinal (Option.some.inj execution))
  | succ remaining =>
    rw [run_succ_of_ne notFinal] at execution
    obtain ⟨successor, head, tail⟩ := Option.bind_eq_some_iff.mp execution
    exact ⟨remaining, successor, execute_of_step fetched head, tail⟩

/-- Every accepted path establishes its exact requested equations without exporting a source execution assumption. -/
theorem check_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contracts : Array ContractCalls.Contract)
    (sound : ∀ item ∈ contracts, ContractCalls.Correct ast raw item) (goals : List Equation) (certificate : Certificate)
    (start : Nat) (frame : Term) (premises : List Equation)
    (checked : check raw contracts goals start frame premises certificate = true) : Correct raw goals start frame premises := by
  induction certificate generalizing start frame premises with
  | finish proofs =>
    intro κ image memoryBound initialized steps root fp pointer valid execution
    exact Postconditions.sound premises goals proofs checked image memoryBound root valid
  | summary certificate rest ih =>
    cases selected : RawSummary.check contracts start frame premises certificate with
    | none => simp only [check, selected, Bool.false_eq_true] at checked
    | some contract =>
      simp only [check, selected] at checked
      intro κ image memoryBound initialized steps root fp pointer valid execution
      obtain ⟨caller, remaining, callerPointer, _, continued, facts⟩ :=
        RawSummary.check_sound ast raw contracts start frame premises certificate contract selected sound
          image memoryBound initialized steps root fp pointer valid execution
      exact ih certificate.resume certificate.caller _ checked image memoryBound initialized remaining root caller callerPointer facts continued
  | impossible evidence =>
    intro κ image memoryBound initialized steps root fp pointer valid execution
    exact False.elim (Inconsistent.check_sound premises evidence checked image.read root valid)
  | consume code rest ih =>
    simp only [check, Bool.and_eq_true] at checked
    intro κ image memoryBound initialized steps root fp pointer valid execution
    obtain ⟨before, fetched⟩ := checkInterval_sound (Range.program raw) start code checked.1
    have added := prefixFacts_sound (Range.program raw) image code start steps fp before fetched execution
    obtain ⟨remaining, _, _, continued⟩ := linearPrefix_split (Range.program raw) image code start steps fp before fetched execution
    apply ih _ frame _ checked.2 image memoryBound initialized remaining root fp pointer ?_ continued
    intro equation member
    rcases List.mem_append.mp member with old | fresh
    · exact valid equation old
    · exact Postconditions.rebase_sound _ frame image.read root fp pointer added.1 equation fresh
  | demand instruction rest ih =>
    simp only [check, Bool.and_eq_true] at checked
    intro κ image memoryBound initialized steps root fp pointer valid execution
    obtain ⟨remaining, successor, executed, _⟩ := next raw image start steps fp instruction checked.1 execution
    have added : ∀ equation ∈ Demand.equations instruction, equation.Holds image.read fp := by
      intro equation member
      rcases List.mem_append.mp member with scalar | precompile
      · exact instructionReadEquations_sound image.read _ successor instruction executed equation scalar
      · cases instruction with
        | xor | mulNative | setConstant | deref | jump => cases precompile
        | keccak om tail b8 cap out oddIn oddOut =>
          exact Duplex.readFacts_sound image.read _ successor om tail b8 cap out oddIn oddOut executed equation precompile
    apply ih start frame _ checked.2 image memoryBound initialized steps root fp pointer ?_ execution
    intro equation member
    rcases List.mem_append.mp member with old | fresh
    · exact valid equation old
    · exact Postconditions.rebase_sound _ frame image.read root fp pointer added equation fresh
  | global offset value proof rest ih =>
    simp only [check, Bool.and_eq_true] at checked
    intro κ image memoryBound initialized steps root fp pointer valid execution
    apply ih start frame _ checked.2 image memoryBound initialized steps root fp pointer ?_ execution
    intro equation member
    rcases List.mem_append.mp member with old | fresh
    · exact valid equation old
    · obtain rfl := List.mem_singleton.mp fresh
      exact GlobalInitialization.cellEquation_sound raw offset value proof checked.1 image.read initialized root
  | establish proof rest ih =>
    cases found : proof.check premises with
    | none => simp only [check, found, Bool.false_eq_true] at checked
    | some equation =>
      simp only [check, found] at checked
      intro κ image memoryBound initialized steps root fp pointer valid execution
      apply ih start frame _ checked image memoryBound initialized steps root fp pointer ?_ execution
      intro original member
      rcases List.mem_append.mp member with old | fresh
      · exact valid original old
      · obtain rfl := List.mem_singleton.mp fresh
        exact proof.check_sound premises original found image memoryBound root valid
  | closure rest ih =>
    intro κ image memoryBound initialized steps root fp pointer valid execution
    exact ih start frame _ checked image memoryBound initialized steps root fp pointer
      (AddressPowers.sound _ image memoryBound root (addressClosure_sound premises image.read root valid)) execution
  | frame value proof rest ih =>
    simp only [check, Bool.and_eq_true] at checked
    intro κ image memoryBound initialized steps root fp pointer valid execution
    obtain ⟨actual, first, second⟩ := checkTermEq_sound premises frame value proof image.read root valid checked.1
    have same := Option.some.inj (first.symm.trans pointer)
    exact ih start value premises checked.2 image memoryBound initialized steps root fp (same ▸ second) valid execution
  | split value defined zero nonzero zeroIH nonzeroIH =>
    simp only [check, Bool.and_eq_true] at checked
    intro κ image memoryBound initialized steps root fp pointer valid execution
    obtain ⟨actual, evaluated, _⟩ := checkTermEq_sound premises value value defined image.read root valid checked.1.1
    by_cases isZero : actual = 0
    · apply zeroIH start frame _ checked.1.2 image memoryBound initialized steps root fp pointer ?_ execution
      intro equation member
      rcases List.mem_append.mp member with old | fresh
      · exact valid equation old
      · obtain rfl := List.mem_singleton.mp fresh
        exact ⟨0, isZero ▸ evaluated, rfl⟩
    · apply nonzeroIH start frame _ checked.2 image memoryBound initialized steps root fp pointer ?_ execution
      intro equation member
      rcases List.mem_append.mp member with old | fresh
      · exact valid equation old
      · obtain rfl := List.mem_singleton.mp fresh
        let : Fintype E := Fintype.ofFinite E
        have power := FiniteField.pow_card_sub_one_eq_one actual isZero
        rw [BF64.card_ext3] at power
        exact ⟨1, by change (value.eval image.read root).map (· ^ (2 ^ 192 - 1)) = some 1; rw [evaluated, Option.map_some, power], rfl⟩
  | cases selector count roots branches ih =>
    simp only [check, Bool.and_eq_true] at checked
    intro κ image memoryBound initialized steps root fp pointer valid execution
    obtain ⟨value, left, right⟩ := checkTermEq_sound premises _ _ roots image.read root valid checked.1
    have rootHolds : (⟨FiniteRoots.term selector 0 count, .constant 0⟩ : Equation).Holds image.read root := ⟨value, left, right⟩
    obtain ⟨index, less, accessed⟩ := FiniteRoots.sound selector count image.read root rootHolds
    let chosen : Fin count := ⟨index, less⟩
    have selected := List.all_eq_true.mp checked.2 chosen (List.mem_finRange chosen)
    apply ih chosen start frame _ selected image memoryBound initialized steps root fp pointer ?_ execution
    intro equation member
    rcases List.mem_append.mp member with old | fresh
    · exact valid equation old
    · obtain rfl := List.mem_singleton.mp fresh
      exact ⟨ofK (gpow index), accessed, rfl⟩
  | untaken condition rest ih =>
    cases selected : raw[start]? with
    | none => simp only [check, selected, Bool.false_eq_true] at checked
    | some instruction =>
      cases instruction with
      | xor | mul | set | deref | keccak => simp only [check, selected, Bool.false_eq_true] at checked
      | jump c d f =>
        simp only [check, selected, Bool.and_eq_true, decide_eq_true_eq] at checked
        intro κ image memoryBound initialized steps root fp pointer valid execution
        obtain ⟨remaining, successor, executed, continued⟩ := next raw image start steps fp (.jump (gpow c) (gpow d) (gpow f))
          (by simp only [Demand.check, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨checked.1.1, by rw [selected]; rfl⟩) execution
        obtain ⟨value, read, zero⟩ := checkTermEq_sound premises _ _ condition image.read root valid checked.1.2
        cases zero
        have actualRead : image.read (fp * gpow c) = some 0 := by
          exact (Term.inFrame_sound frame (.local (gpow c)) image.read root fp pointer).symm.trans read
        have same := executeJump_untaken image.read ⟨gpow start, fp⟩ successor (gpow c) (gpow d) (gpow f) actualRead executed
        rw [same] at continued
        apply ih (start + 1) frame premises checked.2 image memoryBound initialized remaining root fp pointer valid
        simpa only [Regs.next, gpow_succ] using continued
  | taken target condition destination rest ih =>
    cases selected : raw[start]? with
    | none => simp only [check, selected, Bool.false_eq_true] at checked
    | some instruction =>
      cases instruction with
      | xor | mul | set | deref | keccak => simp only [check, selected, Bool.false_eq_true] at checked
      | jump c d f =>
        simp only [check, selected, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at checked
        intro κ image memoryBound initialized steps root fp pointer valid execution
        obtain ⟨remaining, successor, executed, continued⟩ := next raw image start steps fp (.jump (gpow c) (gpow d) (gpow f))
          (by simp only [Demand.check, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨checked.1.1.1, by rw [selected]; rfl⟩) execution
        obtain ⟨value, read, nonzero⟩ := condition.check_sound premises image.read root valid _ checked.1.1.2
        obtain ⟨targetValue, targetRead, targetSame⟩ := checkTermEq_sound premises _ _ destination image.read root valid checked.1.2
        cases targetSame
        have actualRead : image.read (fp * gpow c) = some value := by
          exact (Term.inFrame_sound frame (.local (gpow c)) image.read root fp pointer).symm.trans read
        have actualTarget : image.read (fp * gpow d) = some (ofK (gpow target)) := by
          exact (Term.inFrame_sound frame (.local (gpow d)) image.read root fp pointer).symm.trans targetRead
        have vc : Translation.instructionVC image.read ⟨gpow start, fp⟩ (.jump (gpow c) (gpow d) (gpow f))
            (fun next => ∃ targetFp, (Term.load frame (gpow f)).eval image.read root = some (ofK targetFp) ∧ next = ⟨gpow target, targetFp⟩) := by
          intro cv hc dv hd fv hf memberships
          rw [actualRead] at hc
          rw [actualTarget] at hd
          cases hc; cases hd
          obtain ⟨targetFp, rfl⟩ := (isInK_iff _).mp memberships.2.2
          refine ⟨targetFp, ?_, ?_⟩
          · exact (Term.inFrame_sound frame (.local (gpow f)) image.read root fp pointer).trans hf
          · simp only [nonzero, ↓reduceIte, limb_ofK]
            rfl
        obtain ⟨targetFp, newPointer, rfl⟩ := (Translation.instructionVC_iff _ _ _ _).mp vc successor executed
        exact ih target (.load frame (gpow f)) premises checked.2 image memoryBound initialized remaining root targetFp newPointer valid continued

end LeanVmSecurity.Recursion.Translation.Dsl.PathObservation
