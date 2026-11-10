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

/-- Select a strict operand that must be defined when its enclosing term successfully evaluates. -/
def Term.operand (term : Term) (index : Nat) : Option Term :=
  match term, index with
  | .add left _, 0 | .mul left _, 0 | .pow left _, 0 | .load left _, 0 => some left
  | .add _ right, 1 | .mul _ right, 1 => some right
  | _, _ => none

/-- Successful compound evaluation certifies each selected operand's actual defined value. -/
theorem Term.operand_defined (read : K → Option E) (fp : K) (term part : Term) (index : Nat) (value : E)
    (evaluated : term.eval read fp = some value) (selected : term.operand index = some part) :
    ∃ x, part.eval read fp = some x := by
  cases term with
  | constant | «local» | frame => cases index <;> cases selected
  | add left right | mul left right =>
    cases index with
    | zero =>
      cases selected
      obtain ⟨x, hx, _⟩ := Option.bind_eq_some_iff.mp evaluated
      exact ⟨x, hx⟩
    | succ index =>
      cases index with
      | zero =>
        cases selected
        obtain ⟨x, _, rest⟩ := Option.bind_eq_some_iff.mp evaluated
        obtain ⟨y, hy, _⟩ := Option.bind_eq_some_iff.mp rest
        exact ⟨y, hy⟩
      | succ => cases selected
  | pow base exponent =>
    cases index with
    | zero =>
      cases selected
      obtain ⟨x, hx, _⟩ := Option.map_eq_some_iff.mp evaluated
      exact ⟨x, hx⟩
    | succ => cases selected
  | load pointer offset =>
    cases index with
    | zero =>
      cases selected
      obtain ⟨x, hx, _⟩ := Option.bind_eq_some_iff.mp evaluated
      exact ⟨x, hx⟩
    | succ => cases selected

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
  /-- Select a defined operand of an established left-hand expression. -/
  | operand (index : Nat) (proof : EqualityProof)
  /-- Eliminate the additive zero for a defined term. -/
  | addZero (proof : EqualityProof)
  /-- Eliminate a leading additive zero for a defined term. -/
  | zeroAdd (proof : EqualityProof)
  /-- Eliminate a leading multiplicative identity for a defined term. -/
  | oneMul (proof : EqualityProof)
  /-- Eliminate the multiplicative identity for a defined term. -/
  | mulOne (proof : EqualityProof)
  /-- An exact frame address is a pure defined value. -/
  | frame (offset : K)
  /-- Raise both sides of a defined equality to the same natural power. -/
  | pow (proof : EqualityProof) (exponent : Nat)
  /-- Evaluate a literal field power. -/
  | constantPow (value : E) (exponent : Nat)
  /-- Transport a successfully read indirect cell along a defined pointer equality. -/
  | load (pointer : EqualityProof) (offset : K) (read : EqualityProof)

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

  | .operand index proof => do
    let eq ← proof.check premises
    let part ← eq.left.operand index
    pure ⟨part, part⟩
  | .addZero proof => do
    let eq ← proof.check premises
    pure ⟨.add eq.left (.constant 0), eq.left⟩
  | .zeroAdd proof => do
    let eq ← proof.check premises
    pure ⟨.add (.constant 0) eq.left, eq.left⟩
  | .oneMul proof => do
    let eq ← proof.check premises
    pure ⟨.mul (.constant 1) eq.left, eq.left⟩
  | .mulOne proof => do
    let eq ← proof.check premises
    pure ⟨.mul eq.left (.constant 1), eq.left⟩
  | .frame offset => some ⟨.frame offset, .frame offset⟩
  | .pow proof exponent => do
    let eq ← proof.check premises
    pure ⟨.pow eq.left exponent, .pow eq.right exponent⟩
  | .constantPow value exponent => some ⟨.pow (.constant value) exponent, .constant (value ^ exponent)⟩

  | .load pointer offset read => do
    let address ← pointer.check premises
    let cell ← read.check premises
    guard (cell.left = .load address.left offset)
    pure ⟨.load address.left offset, .load address.right offset⟩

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

  | operand index proof ih =>
    obtain ⟨eq, checkedEq, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨part, selected, same⟩ := Option.bind_eq_some_iff.mp rest
    cases same
    obtain ⟨value, defined, _⟩ := ih eq checkedEq
    obtain ⟨x, hx⟩ := Term.operand_defined read fp eq.left part index value defined selected
    exact ⟨x, hx, hx⟩
  | addZero proof ih =>
    obtain ⟨eq, checkedEq, same⟩ := Option.bind_eq_some_iff.mp checked
    cases same
    obtain ⟨value, defined, _⟩ := ih eq checkedEq
    refine ⟨value, ?_, defined⟩
    simp only [Term.eval, defined]
    exact congrArg some (add_zero value)
  | zeroAdd proof ih =>
    obtain ⟨eq, checkedEq, same⟩ := Option.bind_eq_some_iff.mp checked
    cases same
    obtain ⟨value, defined, _⟩ := ih eq checkedEq
    refine ⟨value, ?_, defined⟩
    simp only [Term.eval, defined]
    exact congrArg some (zero_add value)
  | oneMul proof ih =>
    obtain ⟨eq, checkedEq, same⟩ := Option.bind_eq_some_iff.mp checked
    cases same
    obtain ⟨value, defined, _⟩ := ih eq checkedEq
    refine ⟨value, ?_, defined⟩
    simp only [Term.eval, defined]
    exact congrArg some (one_mul value)
  | mulOne proof ih =>
    obtain ⟨eq, checkedEq, same⟩ := Option.bind_eq_some_iff.mp checked
    cases same
    obtain ⟨value, defined, _⟩ := ih eq checkedEq
    refine ⟨value, ?_, defined⟩
    simp only [Term.eval, defined]
    exact congrArg some (mul_one value)
  | frame offset => cases checked; exact ⟨ofK (fp * offset), rfl, rfl⟩
  | pow proof exponent ih =>
    obtain ⟨eq, checkedEq, same⟩ := Option.bind_eq_some_iff.mp checked
    cases same
    obtain ⟨value, left, right⟩ := ih eq checkedEq
    exact ⟨value ^ exponent, by simp only [Term.eval, left]; rfl, by simp only [Term.eval, right]; rfl⟩
  | constantPow value exponent => cases checked; exact ⟨value ^ exponent, rfl, rfl⟩

  | load pointer offset readProof ihPointer ihRead =>
    obtain ⟨address, checkedAddress, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨cell, checkedCell, rest⟩ := Option.bind_eq_some_iff.mp rest
    have sameLeft : cell.left = .load address.left offset := by
      by_contra h
      simp only [guard, h, ↓reduceIte] at rest
      contradiction
    simp only [guard, sameLeft, ↓reduceIte, pure] at rest
    cases rest
    obtain ⟨p, left, right⟩ := ihPointer address checkedAddress
    obtain ⟨value, cellRead, _⟩ := ihRead cell checkedCell
    rw [sameLeft] at cellRead
    refine ⟨value, cellRead, ?_⟩
    simpa only [Term.eval, left, right] using cellRead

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
