/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.MemoryBody
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Range
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.AddressFacts

/-! Complete memory-bounded function validation retains exact source parameters and return ABI. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.MemoryRange
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open Compiler Range

/-- A range certificate checks the whole source body, every return copy and the unconditional ABI return. -/
structure Certificate where
  /-- Source-control expansion and assertion derivations for the complete body. -/
  source : MemoryCertificate
  /-- Transfer derivations for every return value in ABI order. -/
  transfers : List TransferEvidence
  /-- The frame cell containing the unconditional return condition. -/
  condition : Nat
  /-- A derivation that the return condition is exactly one. -/
  conditionProof : EqualityProof

/-- Validate a complete source range from its exact caller-supplied entry environment. -/
def validateAt (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (f : Function)
    (map : FrameMap) (certificate : Certificate) : Bool :=
  let code := linearCode raw f
  let premises := addressClosure (code.filterMap instructionEquation)
  f.check f.entry && code.length + 1 == f.size &&
    checkInterval (program raw) f.entry code && checkReturn raw f certificate.condition &&
    (ValueTerm.scalar (.local (gpow certificate.condition))).checkEq premises
      (.scalar (.constant 1)) (.scalar certificate.conditionProof) &&
    match checkMemoryBody ast premises map f.source.body certificate.source with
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
  ∀ {κ : Nat} (image : MemImage κ), κ ≤ maxLogMem → ∀ (steps : Nat) (fp : K),
    run (program raw) image steps ⟨gpow f.entry, fp⟩ = some (Regs.final (program raw)) →
    ∀ env, map.Represents env image.read fp →
      ∃ actual output, Block ast image.read env f.source.body (.returned actual) ∧
        valueTuple image.read fp (results (2 + f.argumentCells) f.source.returns) = some output ∧
        List.Forall₂ (fun shape pair => Transfer image.read shape pair.1 pair.2) f.source.returns (actual.zip output) ∧
        actual.length = f.source.returns.length ∧ output.length = f.source.returns.length

/-- Complete range correctness retains source outputs, every ABI result and the exact initial frame interpretation. -/
def Correct (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (f : Function) : Prop :=
  ∀ {κ : Nat} (image : MemImage κ), κ ≤ maxLogMem → ∀ (steps : Nat) (fp : K),
    run (program raw) image steps ⟨gpow f.entry, fp⟩ = some (Regs.final (program raw)) →
    ∀ map, parameters 2 f.source.params = some map → ∀ env, map.Represents env image.read fp →
      ∃ actual output, Block ast image.read env f.source.body (.returned actual) ∧
        valueTuple image.read fp (results (2 + f.argumentCells) f.source.returns) = some output ∧
        List.Forall₂ (fun shape pair => Transfer image.read shape pair.1 pair.2) f.source.returns (actual.zip output) ∧
        actual.length = f.source.returns.length ∧ output.length = f.source.returns.length

/-- Accepted entry-environment validation proves the complete source body and return ABI for every successful continuation. -/
theorem checkAt_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (f : Function)
    (map : FrameMap) (certificate : Certificate) (checked : validateAt ast raw f map certificate = true) :
    CorrectAt ast raw f map := by
  simp only [validateAt, Bool.and_eq_true] at checked
  have interval := checked.1.1.1.2
  obtain ⟨before, fetched⟩ := checkInterval_sound (program raw) f.entry (linearCode raw f) interval
  intro κ image memoryBound steps fp execution env represented
  have instructionValid := prefixEquations_sound (program raw) image (linearCode raw f) f.entry steps fp before fetched execution
  have valid := addressClosure_sound _ image.read fp instructionValid
  have source := checked.2
  cases hs : checkMemoryBody ast (addressClosure ((linearCode raw f).filterMap instructionEquation)) map f.source.body certificate.source with
  | none => simp only [hs] at source; contradiction
  | some actual =>
    simp only [hs] at source
    obtain ⟨values, body, tuple⟩ := checkMemoryBody_sound ast _ image memoryBound fp valid certificate.source map f.source.body env represented actual hs
    obtain ⟨xs, ys, hxs, hys, transfers, widthX, widthY⟩ := checkTransfers_sound _ image.read fp valid
      f.source.returns actual (results (2 + f.argumentCells) f.source.returns) certificate.transfers source
    have same : xs = values := Option.some.inj (hxs.symm.trans tuple)
    subst xs
    exact ⟨values, ys, body, hys, transfers, widthX, widthY⟩

/-- Accepted stand-alone range validation proves source execution at the exact runtime ABI parameters. -/
theorem check_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (f : Function)
    (certificate : Certificate) (checked : validate ast raw f certificate = true) : Correct ast raw f := by
  intro κ image memoryBound steps fp execution map hp env represented
  unfold validate at checked
  rw [hp] at checked
  exact checkAt_sound ast raw f map certificate checked image memoryBound steps fp execution env represented

end LeanVmSecurity.Recursion.Translation.Dsl.MemoryRange
