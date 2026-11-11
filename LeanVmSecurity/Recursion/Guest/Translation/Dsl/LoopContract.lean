/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopState
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.GlobalInitialization
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopContinuation
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.CounterDomain

/-! Reusable source-loop contracts preserve exact enclosing bindings and every helper cutpoint premise. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.LoopContract
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A finite helper contract retains the original source loop, exact enclosing frame and every entry invariant. -/
structure Contract where
  /-- The actual complete recursive helper range. -/
  helper : Compiler.Function
  /-- The exact enclosing lexical descriptors at the source loop. -/
  outer : FrameMap
  /-- The source loop counter's lexical name. -/
  counter : String
  /-- The original source iteration body. -/
  body : List Stmt
  /-- The helper-frame term denoting the source stopping value. -/
  stop : Term
  /-- Every exact scalar, buffer-cell and saved-frame equation at helper entry. -/
  equations : List Equation
  /-- Every base-field premise retained at the helper cutpoint. -/
  bases : List Term
  /-- Caller-relative equations established at the stopping cutpoint. -/
  postconditions : List Equation := []
  /-- A finite helper retains the exact natural counter interval established by its caller. -/
  domain : CounterDomain.Domain := .all
  /-- Finite cutpoints carry the exact equations established before each natural iteration. -/
  cutpoints : List (List Equation) := []

/-- Finite helper facts name the complete established prefix at each exact natural counter. -/
def Contract.cutpoint (contract : Contract) (index : Nat) : List Equation :=
  contract.cutpoints[index]?.getD []

/-- Finite helpers retain their ordered interval and the exact established facts at the current frame. -/
def Contract.CounterHolds (contract : Contract) (read : K → Option E) (fp current stop : K) : Prop :=
  match contract.domain with
  | .all => True
  | .finite capacity => ∃ index bound, index ≤ bound ∧ bound ≤ capacity ∧ current = gpow index ∧
      stop = gpow bound ∧ ∀ equation ∈ contract.cutpoint index, equation.Holds read fp

/-- Complete helper correctness exports the original source loop and exact saved caller with its enclosing bindings restored. -/
def Correct (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contract : Contract) : Prop :=
  ∀ {κ : Nat} (image : MemImage κ), κ ≤ maxLogMem → GlobalInitialization.Facts raw image.read →
    ∀ (env : Env) (steps : Nat) (fp current bound pc parent : K),
    contract.outer.Represents env image.read parent → current ≠ bound → contract.CounterHolds image.read fp current bound →
    (∀ eq ∈ contract.equations, eq.Holds image.read fp) →
    (∀ term ∈ contract.bases, BaseFact image.read fp term) →
    image.read (fp * gpow 2) = some (ofK current) →
    contract.stop.eval image.read fp = some (ofK bound) →
    image.read fp = some (ofK pc) → image.read (fp * g) = some (ofK parent) →
    run (Range.program raw) image steps ⟨gpow contract.helper.entry, fp⟩ = some (Regs.final (Range.program raw)) →
    ∃ remaining, Loop ast image.read env contract.counter contract.body current bound (.next env) ∧ remaining ≤ steps ∧
      run (Range.program raw) image remaining ⟨pc, parent⟩ = some (Regs.final (Range.program raw)) ∧
      (∀ equation ∈ contract.postconditions, equation.Holds image.read parent)

end LeanVmSecurity.Recursion.Translation.Dsl.LoopContract
