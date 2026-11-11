/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RuntimeCalls

/-! Global table facts come from the program's actual unavoidable initialization at frame one. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.GlobalInitialization
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Initialization ends at the first actual jump and retains every exact original instruction. -/
def initialCode (raw : Array Translation.Pinned.RawInstruction) : List Instr :=
  (raw.toList.takeWhile fun instruction => instruction.instruction.opcode != .jump).map (·.instruction)

/-- Initialization scans only its actual array prefix before decoding the retained instructions. -/
def initialCodePrefix (raw : Array Translation.Pinned.RawInstruction) : List Instr :=
  (raw.takeWhile fun instruction => instruction.instruction.opcode != .jump).toList.map (·.instruction)

/-- The bounded prefix scan preserves every original initialization instruction and its order. -/
@[csimp] theorem initialCode_prefix : initialCode = initialCodePrefix := by
  funext raw
  simp only [initialCode, initialCodePrefix, Array.toList_takeWhile]

/-- Global equations retain their original initialized locations in frame one. -/
def equations (raw : Array Translation.Pinned.RawInstruction) : List Equation :=
  (initialCode raw).filterMap instructionEquation

/-- Callee simulation may reuse only equations established by actual program initialization. -/
def Facts (raw : Array Translation.Pinned.RawInstruction) (read : K → Option E) : Prop :=
  ∀ equation ∈ equations raw, equation.Holds read 1

/-- Successful whole-program execution proves the initialization facts on the identical memory image. -/
theorem established (raw : Array Translation.Pinned.RawInstruction)
    (checked : checkInterval (Range.program raw) 0 (initialCode raw) = true)
    {κ : Nat} (image : MemImage κ) (steps : Nat)
    (execution : run (Range.program raw) image steps ⟨gpow 0, 1⟩ = some (Regs.final (Range.program raw))) :
    Facts raw image.read := by
  obtain ⟨before, fetched⟩ := checkInterval_sound (Range.program raw) 0 (initialCode raw) checked
  exact prefixEquations_sound (Range.program raw) image (initialCode raw) 0 steps 1 before fetched execution

/-- A table cell must equal its initialized literal under the independent equality checker. -/
def checkCell (raw : Array Translation.Pinned.RawInstruction) (offset : Nat) (value : E)
    (proof : EqualityProof) : Bool :=
  checkTermEq (equations raw) (.local (gpow offset)) (.constant value) proof

/-- Initialized table evidence fixes the exact physical cell rather than an advised lookup value. -/
theorem checkCell_sound (raw : Array Translation.Pinned.RawInstruction) (offset : Nat) (value : E)
    (proof : EqualityProof) (accepted : checkCell raw offset value proof = true)
    (read : K → Option E) (facts : Facts raw read) : read (gpow offset) = some value := by
  obtain ⟨actual, accessed, literalRead⟩ := checkTermEq_sound (equations raw) _ _ proof read 1 facts accepted
  have same : actual = value := Option.some.inj literalRead.symm
  simpa only [Term.eval, one_mul, same] using accessed

/-- A checked global cell is exported through its absolute frame-one pointer at every helper frame. -/
def cellEquation (offset : Nat) (value : E) : Equation :=
  ⟨.load (.constant (ofK 1)) (gpow offset), .constant value⟩

/-- Global cell equations retain their established value independently of the current helper frame. -/
theorem cellEquation_sound (raw : Array Translation.Pinned.RawInstruction) (offset : Nat) (value : E)
    (proof : EqualityProof) (accepted : checkCell raw offset value proof = true)
    (read : K → Option E) (facts : Facts raw read) (fp : K) :
    (cellEquation offset value).Holds read fp := by
  have actual := checkCell_sound raw offset value proof accepted read facts
  refine ⟨value, ?_, rfl⟩
  exact (Term.cell_sound (.constant (ofK 1)) (gpow offset) read fp 1 rfl).trans
    (by simpa only [one_mul] using actual)

end LeanVmSecurity.Recursion.Translation.Dsl.GlobalInitialization
