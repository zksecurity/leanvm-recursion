/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Control
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.NativeInstructions
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.AddressFacts

/-! Complete straight-line function-range validation with exact source parameters and return ABI. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.Range
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open Compiler

/-- Interpret a complete raw program with the deployed padding convention and fixed code width. -/
def program (raw : Array Translation.Pinned.RawInstruction) : Program :=
  ⟨19, by decide, fun i => if h : i.val < raw.size then raw[i.val].instruction else .setConstant (gpow 0) 0⟩

/-- Runtime parameter descriptors use the exact consecutive by-value ABI cells. -/
def parameters : Nat → List Param → Option FrameMap
  | _, [] => some []
  | offset, ⟨name, .runtime shape⟩ :: rest => do
    let location := match shape with
      | .scalar => Location.scalar offset
      | .stackBuf size => .stack offset size
    pure ((name, ⟨none, location⟩) :: (← parameters (offset + shapeCells shape) rest))
  | _, _ => none

/-- Return descriptors identify the exact scalar cells and stack runs read by the caller. -/
def results : Nat → List Shape → List ValueTerm
  | _, [] => []
  | offset, .scalar :: rest => .scalar (.local (gpow offset)) :: results (offset + 1) rest
  | offset, .stackBuf size :: rest => .buffer (gpow offset) size :: results (offset + size) rest

/-- A range certificate checks the whole source body, every return copy and the unconditional ABI return. -/
structure Certificate where
  /-- Source-control expansion and assertion derivations for the complete body. -/
  source : StaticCertificate
  /-- Transfer derivations for every return value in ABI order. -/
  transfers : List TransferEvidence
  /-- The frame cell containing the unconditional return condition. -/
  condition : Nat
  /-- A derivation that the return condition is exactly one. -/
  conditionProof : EqualityProof

/-- The complete function prefix excludes only its final ABI return jump. -/
def linearCode (raw : Array Translation.Pinned.RawInstruction) (f : Function) : List Instr :=
  ((raw.extract f.entry (f.entry + f.size - 1)).toList).map (·.instruction)

/-- Bind the final jump to the saved caller PC and frame, with no arbitrary target certificate. -/
def checkReturn (raw : Array Translation.Pinned.RawInstruction) (f : Function) (condition : Nat) : Bool :=
  match raw[f.entry + f.size - 1]? with
  | some (.jump actual 0 1) => actual == condition
  | _ => false

/-- Validate a complete source range from its exact caller-supplied entry environment. -/
def validateAt (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (f : Function)
    (map : FrameMap) (certificate : Certificate) : Bool :=
  let code := linearCode raw f
  let premises := addressClosure (code.filterMap instructionEquation)
  f.check f.entry && code.length + 1 == f.size &&
    checkInterval (program raw) f.entry code && checkReturn raw f certificate.condition &&
    (ValueTerm.scalar (.local (gpow certificate.condition))).checkEq premises
      (.scalar (.constant 1)) (.scalar certificate.conditionProof) &&
    match checkStaticBody ast premises map f.source.body certificate.source with
    | none => false
    | some actual => checkTransfers premises f.source.returns actual
      (results (2 + f.argumentCells) f.source.returns) certificate.transfers

/-- A stand-alone range uses the compiler's exact consecutive runtime parameter cells. -/
def validate (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (f : Function)
    (certificate : Certificate) : Bool :=
  match parameters 2 f.source.params with
  | none => false
  | some map => validateAt ast raw f map certificate

/-- Entry-environment range correctness retains every source value and exact ABI result on the fixed image. -/
def CorrectAt (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (f : Function) (map : FrameMap) : Prop :=
  ∀ {κ : Nat} (image : MemImage κ) (steps : Nat) (fp : K),
    run (program raw) image steps ⟨gpow f.entry, fp⟩ = some (Regs.final (program raw)) →
    ∀ env, map.Represents env image.read fp →
      ∃ actual output, Block ast image.read env f.source.body (.returned actual) ∧
        valueTuple image.read fp (results (2 + f.argumentCells) f.source.returns) = some output ∧
        List.Forall₂ (fun shape pair => Transfer image.read shape pair.1 pair.2) f.source.returns (actual.zip output) ∧
        actual.length = f.source.returns.length ∧ output.length = f.source.returns.length

/-- Complete range correctness retains source outputs, every ABI result and the exact initial frame interpretation. -/
def Correct (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (f : Function) : Prop :=
  ∀ {κ : Nat} (image : MemImage κ) (steps : Nat) (fp : K),
    run (program raw) image steps ⟨gpow f.entry, fp⟩ = some (Regs.final (program raw)) →
    ∀ map, parameters 2 f.source.params = some map → ∀ env, map.Represents env image.read fp →
      ∃ actual output, Block ast image.read env f.source.body (.returned actual) ∧
        valueTuple image.read fp (results (2 + f.argumentCells) f.source.returns) = some output ∧
        List.Forall₂ (fun shape pair => Transfer image.read shape pair.1 pair.2) f.source.returns (actual.zip output) ∧
        actual.length = f.source.returns.length ∧ output.length = f.source.returns.length

/-- Accepted entry-environment validation proves the complete source body and return ABI for every successful continuation. -/
theorem validateAt_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (f : Function)
    (map : FrameMap) (certificate : Certificate) (checked : validateAt ast raw f map certificate = true) :
    CorrectAt ast raw f map := by
  simp only [validateAt, Bool.and_eq_true] at checked
  have interval := checked.1.1.1.2
  obtain ⟨before, fetched⟩ := checkInterval_sound (program raw) f.entry (linearCode raw f) interval
  intro κ image steps fp execution env represented
  have instructionValid := prefixEquations_sound (program raw) image (linearCode raw f) f.entry steps fp before fetched execution
  have valid := addressClosure_sound _ image.read fp instructionValid
  have source := checked.2
  cases hs : checkStaticBody ast (addressClosure ((linearCode raw f).filterMap instructionEquation)) map f.source.body certificate.source with
  | none => simp only [hs] at source; contradiction
  | some actual =>
    simp only [hs] at source
    obtain ⟨values, body, tuple⟩ := checkStaticBody_sound ast _ image.read fp valid certificate.source map f.source.body env represented actual hs
    obtain ⟨xs, ys, hxs, hys, transfers, widthX, widthY⟩ := checkTransfers_sound _ image.read fp valid
      f.source.returns actual (results (2 + f.argumentCells) f.source.returns) certificate.transfers source
    have same : xs = values := Option.some.inj (hxs.symm.trans tuple)
    subst xs
    exact ⟨values, ys, body, hys, transfers, widthX, widthY⟩

/-- Accepted stand-alone range validation proves source execution at the exact runtime ABI parameters. -/
theorem validate_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (f : Function)
    (certificate : Certificate) (checked : validate ast raw f certificate = true) : Correct ast raw f := by
  intro κ image steps fp execution map hp env represented
  unfold validate at checked
  rw [hp] at checked
  exact validateAt_sound ast raw f map certificate checked image steps fp execution env represented

/-- A checked return has exactly the compiler's saved-PC/saved-frame operands. -/
theorem checkReturn_sound (raw : Array Translation.Pinned.RawInstruction) (f : Function)
    (condition : Nat) (checked : checkReturn raw f condition = true) :
    raw[f.entry + f.size - 1]? = some (.jump condition 0 1) := by
  unfold checkReturn at checked
  split at checked
  · rename_i actual h
    simp only [beq_iff_eq] at checked
    subst actual
    exact h
  · contradiction

/-- The checked return condition is defined and nonzero in every successful function continuation. -/
theorem returnConditionAt_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (f : Function)
    (map : FrameMap) (certificate : Certificate) (checked : validateAt ast raw f map certificate = true)
    {κ : Nat} (image : MemImage κ) (steps : Nat) (fp : K)
    (execution : run (program raw) image steps ⟨gpow f.entry, fp⟩ = some (Regs.final (program raw))) :
    image.read (fp * gpow certificate.condition) = some 1 := by
  simp only [validateAt, Bool.and_eq_true] at checked
  obtain ⟨before, fetched⟩ := checkInterval_sound (program raw) f.entry (linearCode raw f) checked.1.1.1.2
  have instructionValid := prefixEquations_sound (program raw) image (linearCode raw f) f.entry steps fp before fetched execution
  have valid := addressClosure_sound _ image.read fp instructionValid
  obtain ⟨value, hl, hr⟩ := ValueTerm.checkEq_sound _ image.read fp valid
    (.scalar (.local (gpow certificate.condition))) (.scalar (.constant 1)) (.scalar certificate.conditionProof) checked.1.2
  cases hr
  exact Option.map_injective (fun _ _ h => Value.scalar.inj h) hl

/-- A stand-alone accepted range has an unconditional return in every successful function continuation. -/
theorem returnCondition_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (f : Function)
    (certificate : Certificate) (checked : validate ast raw f certificate = true)
    {κ : Nat} (image : MemImage κ) (steps : Nat) (fp : K)
    (execution : run (program raw) image steps ⟨gpow f.entry, fp⟩ = some (Regs.final (program raw))) :
    image.read (fp * gpow certificate.condition) = some 1 := by
  cases hp : parameters 2 f.source.params with
  | none => simp only [validate, hp] at checked; contradiction
  | some map =>
    simp only [validate, hp] at checked
    exact returnConditionAt_sound ast raw f map certificate checked image steps fp execution

end LeanVmSecurity.Recursion.Translation.Dsl.Range
