/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Semantics

/-! A proof checker for equalities derived from successful fixed-image instruction constraints. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Symbolic source values name constants, local cells and pure field expressions. -/
inductive Term where
  /-- A literal extension-field value. -/
  | constant (value : E)
  /-- A cell relative to the current frame pointer. -/
  | local (offset : K)
  /-- The exact address of a frame-relative stack run. -/
  | frame (offset : K)
  /-- A pure field power with a checked compile-time exponent. -/
  | pow (base : Term) (exponent : Nat)
  /-- An indirect read through a field-valued pointer. -/
  | load (pointer : Term) (offset : K)
  /-- Field addition of symbolic operands. -/
  | add (left right : Term)
  /-- Field multiplication of symbolic operands. -/
  | mul (left right : Term)
  deriving DecidableEq

/-- Evaluate a symbolic value with the VM's exact reader and current frame pointer. -/
def Term.eval (read : K → Option E) (fp : K) : Term → Option E
  | .constant x => some x
  | .local offset => read (fp * offset)
  | .frame offset => some (ofK (fp * offset))
  | .pow base exponent => (base.eval read fp).map (· ^ exponent)
  | .load pointer offset => do
    let p ← pointer.eval read fp
    guard (IsInK p)
    read (p.limb 0 * offset)
  | .add left right => do pure ((← left.eval read fp) + (← right.eval read fp))
  | .mul left right => do pure ((← left.eval read fp) * (← right.eval read fp))

/-- A checked equality requires both operands to be defined and equal. -/
structure Equation where
  /-- The left symbolic operand. -/
  left : Term
  /-- The right symbolic operand. -/
  right : Term

/-- Equality includes successful reads, so failed reads cannot prove an assertion. -/
def Equation.Holds (read : K → Option E) (fp : K) (eq : Equation) : Prop :=
  ∃ x, eq.left.eval read fp = some x ∧ eq.right.eval read fp = some x

/-- An equality certificate contains only syntactic proof steps and premise indices. -/
inductive EqualityProof where
  /-- Refer to a previously established instruction equality. -/
  | premise (index : Nat)
  /-- Reverse an established equality. -/
  | symm (proof : EqualityProof)
  /-- Compose two equalities whose intermediate terms agree syntactically. -/
  | trans (first second : EqualityProof)
  /-- Add two pairs of equal symbolic values. -/
  | add (first second : EqualityProof)
  /-- Multiply two pairs of equal symbolic values. -/
  | mul (first second : EqualityProof)
  /-- A literal is defined and equal to itself. -/
  | constant (value : E)
  /-- Evaluate the addition of two literal field values. -/
  | constantAdd (left right : E)
  /-- Evaluate the multiplication of two literal field values. -/
  | constantMul (left right : E)
  /-- An established operand is defined and equal to itself. -/
  | left (proof : EqualityProof)
  /-- An established right operand is defined and equal to itself. -/
  | right (proof : EqualityProof)

/-- Check a finite equality derivation without inspecting memory or accepting semantic assumptions. -/
def EqualityProof.check (premises : List Equation) : EqualityProof → Option Equation
  | .premise i => premises[i]?
  | .symm proof => do
    let eq ← proof.check premises
    pure ⟨eq.right, eq.left⟩
  | .trans first second => do
    let a ← first.check premises
    let b ← second.check premises
    guard (a.right = b.left)
    pure ⟨a.left, b.right⟩
  | .add first second => do
    let a ← first.check premises
    let b ← second.check premises
    pure ⟨.add a.left b.left, .add a.right b.right⟩
  | .mul first second => do
    let a ← first.check premises
    let b ← second.check premises
    pure ⟨.mul a.left b.left, .mul a.right b.right⟩
  | .constant x => some ⟨.constant x, .constant x⟩
  | .constantAdd x y => some ⟨.add (.constant x) (.constant y), .constant (x + y)⟩
  | .constantMul x y => some ⟨.mul (.constant x) (.constant y), .constant (x * y)⟩
  | .left proof => do
    let eq ← proof.check premises
    pure ⟨eq.left, eq.left⟩
  | .right proof => do
    let eq ← proof.check premises
    pure ⟨eq.right, eq.right⟩

/-- Every accepted equality certificate establishes a defined equality in the identical memory image. -/
theorem EqualityProof.check_sound (premises : List Equation) (read : K → Option E) (fp : K)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (proof : EqualityProof) (result : Equation)
    (checked : proof.check premises = some result) : result.Holds read fp := by
  induction proof generalizing result with
  | premise i => exact valid result (List.mem_of_getElem? checked)
  | symm proof ih =>
    obtain ⟨eq, heq, hresult⟩ := Option.bind_eq_some_iff.mp checked
    cases hresult
    obtain ⟨x, hl, hr⟩ := ih _ heq
    exact ⟨x, hr, hl⟩
  | trans first second ihFirst ihSecond =>
    obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨b, hb, rest⟩ := Option.bind_eq_some_iff.mp rest
    have heq : a.right = b.left := by
      by_contra h
      simp only [guard, h, ↓reduceIte] at rest
      contradiction
    simp only [guard, heq, ↓reduceIte, pure] at rest
    cases rest
    obtain ⟨x, hxl, hxr⟩ := ihFirst _ ha
    obtain ⟨y, hyl, hyr⟩ := ihSecond _ hb
    have hxy : x = y := Option.some.inj ((heq ▸ hxr).symm.trans hyl)
    exact ⟨x, hxl, hxy ▸ hyr⟩
  | add first second ihFirst ihSecond =>
    obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨b, hb, rest⟩ := Option.bind_eq_some_iff.mp rest
    cases rest
    obtain ⟨x, hxl, hxr⟩ := ihFirst _ ha
    obtain ⟨y, hyl, hyr⟩ := ihSecond _ hb
    exact ⟨x + y, by simp only [Term.eval, hxl, hyl]; rfl,
      by simp only [Term.eval, hxr, hyr]; rfl⟩
  | mul first second ihFirst ihSecond =>
    obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨b, hb, rest⟩ := Option.bind_eq_some_iff.mp rest
    cases rest
    obtain ⟨x, hxl, hxr⟩ := ihFirst _ ha
    obtain ⟨y, hyl, hyr⟩ := ihSecond _ hb
    exact ⟨x * y, by simp only [Term.eval, hxl, hyl]; rfl,
      by simp only [Term.eval, hxr, hyr]; rfl⟩
  | constant x => cases checked; exact ⟨x, rfl, rfl⟩
  | constantAdd x y => cases checked; exact ⟨x + y, rfl, rfl⟩
  | constantMul x y => cases checked; exact ⟨x * y, rfl, rfl⟩
  | left proof ih =>
    obtain ⟨eq, heq, hresult⟩ := Option.bind_eq_some_iff.mp checked
    cases hresult
    obtain ⟨x, hl, _⟩ := ih _ heq
    exact ⟨x, hl, hl⟩
  | right proof ih =>
    obtain ⟨eq, heq, hresult⟩ := Option.bind_eq_some_iff.mp checked
    cases hresult
    obtain ⟨x, _, hr⟩ := ih _ heq
    exact ⟨x, hr, hr⟩

/-- Extract the directly asserted field equality of an arithmetic or cell-dereference instruction. -/
def instructionEquation : Instr → Option Equation
  | .xor a b c => some ⟨.local c, .add (.local a) (.local b)⟩
  | .mulNative a b c => some ⟨.local c, .mul (.local a) (.local b)⟩
  | .setConstant offset value => some ⟨.local offset, .constant value⟩
  | .deref a b c .cell => some ⟨.load (.local a) b, .local c⟩
  | _ => none

/-- Executing a supported instruction establishes its extracted equality, including successful reads. -/
theorem instructionEquation_sound (read : K → Option E) (r next : Regs K) (ins : Instr)
    (eq : Equation) (extracted : instructionEquation ins = some eq)
    (execution : executeWith read r ins = some next) : eq.Holds read r.fp := by
  cases ins with
  | xor a b c =>
    cases extracted
    obtain ⟨x, hx, rest⟩ := Option.bind_eq_some_iff.mp execution
    obtain ⟨y, hy, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨z, hz, rest⟩ := Option.bind_eq_some_iff.mp rest
    have heq : z = x + y := by
      by_contra h
      simp only [guard, h, ↓reduceIte] at rest
      contradiction
    exact ⟨z, hz, by simp only [Term.eval, hx, hy]; exact congrArg some heq.symm⟩
  | mulNative a b c =>
    cases extracted
    obtain ⟨x, hx, rest⟩ := Option.bind_eq_some_iff.mp execution
    obtain ⟨y, hy, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨z, hz, rest⟩ := Option.bind_eq_some_iff.mp rest
    have heq : z = x * y := by
      by_contra h
      simp only [guard, h, ↓reduceIte] at rest
      contradiction
    exact ⟨z, hz, by simp only [Term.eval, hx, hy]; exact congrArg some heq.symm⟩
  | setConstant offset value =>
    cases extracted
    obtain ⟨x, hx, rest⟩ := Option.bind_eq_some_iff.mp execution
    have heq : x = value := by
      by_contra h
      simp only [guard, h, ↓reduceIte] at rest
      contradiction
    exact ⟨value, heq ▸ hx, rfl⟩
  | deref a b c mode =>
    cases mode with
    | pc | fp => cases extracted
    | cell =>
      cases extracted
      obtain ⟨p, hp, rest⟩ := Option.bind_eq_some_iff.mp execution
      have hk : IsInK p := by
        by_contra h
        simp only [guard, h, ↓reduceIte] at rest
        contradiction
      simp only [guard, hk, ↓reduceIte] at rest
      obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨x, hx, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨y, hy, rest⟩ := Option.bind_eq_some_iff.mp rest
      have heq : y = x := by
        by_contra h
        simp only [derefSource, h, ↓reduceIte] at rest
        contradiction
      refine ⟨x, ?_, hx⟩
      simp only [Term.eval, hp]
      change ((guard (IsInK p) : Option Unit) >>= fun _ => read (p.limb 0 * b)) = some x
      have hg : (guard (IsInK p) : Option Unit) = some () := by
        simp only [guard, hk, ↓reduceIte, pure]
      rw [hg]
      exact heq ▸ hy
  | jump => cases extracted
  | keccak => cases extracted

end LeanVmSecurity.Recursion.Translation.Dsl
