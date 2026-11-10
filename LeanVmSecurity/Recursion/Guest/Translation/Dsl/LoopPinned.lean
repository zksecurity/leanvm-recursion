/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.CompilerData
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Source

/-! Finite loop obligations use the original source body and exact enclosing frame descriptors. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.LoopPinned
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Exact enclosing frame descriptors at the `__loop0` loop call. -/
def outer0 : FrameMap := [
  ("meta", ⟨none, (.stack 2 8)⟩),
  ("n_lx_g", ⟨none, (.scalar 2)⟩),
  ("n_xdup_g", ⟨none, (.scalar 3)⟩),
  ("n_raw_x_g", ⟨none, (.scalar 4)⟩),
  ("n_lean_sphincs_g", ⟨none, (.scalar 5)⟩),
  ("n_sdup_g", ⟨none, (.scalar 6)⟩),
  ("n_raw_s_g", ⟨none, (.scalar 7)⟩),
  ("n_children_g", ⟨none, (.scalar 8)⟩),
  ("n_direct_da_g", ⟨none, (.scalar 9)⟩),
  ("lx_slots_g", ⟨none, (.scalar 37)⟩),
  ("lean_sphincs_slots_g", ⟨none, (.scalar 38)⟩),
  ("n_total_g", ⟨none, (.scalar 39)⟩),
  ("fs_seed", ⟨none, (.stack 43 2)⟩),
  ("seed_0", ⟨none, (.scalar 43)⟩),
  ("seed_1", ⟨none, (.scalar 44)⟩),
  ("g_squares", ⟨none, (.scalar 45)⟩),
  ("lx_table", ⟨none, (.scalar 51)⟩),
  ("lean_sphincs_table", ⟨none, (.scalar 54)⟩),
  ("xd_0", ⟨none, (.scalar 55)⟩),
  ("xd_1", ⟨none, (.scalar 56)⟩),
  ("sd_0", ⟨none, (.scalar 59)⟩),
  ("sd_1", ⟨none, (.scalar 60)⟩)
]

/-- Exact enclosing frame descriptors at the `__loop1` loop call. -/
def outer1 : FrameMap := [
  ("meta", ⟨none, (.stack 2 8)⟩),
  ("n_lx_g", ⟨none, (.scalar 2)⟩),
  ("n_xdup_g", ⟨none, (.scalar 3)⟩),
  ("n_raw_x_g", ⟨none, (.scalar 4)⟩),
  ("n_lean_sphincs_g", ⟨none, (.scalar 5)⟩),
  ("n_sdup_g", ⟨none, (.scalar 6)⟩),
  ("n_raw_s_g", ⟨none, (.scalar 7)⟩),
  ("n_children_g", ⟨none, (.scalar 8)⟩),
  ("n_direct_da_g", ⟨none, (.scalar 9)⟩),
  ("lx_slots_g", ⟨none, (.scalar 37)⟩),
  ("lean_sphincs_slots_g", ⟨none, (.scalar 38)⟩),
  ("n_total_g", ⟨none, (.scalar 39)⟩),
  ("fs_seed", ⟨none, (.stack 43 2)⟩),
  ("seed_0", ⟨none, (.scalar 43)⟩),
  ("seed_1", ⟨none, (.scalar 44)⟩),
  ("g_squares", ⟨none, (.scalar 45)⟩),
  ("lx_table", ⟨none, (.scalar 51)⟩),
  ("lean_sphincs_table", ⟨none, (.scalar 54)⟩),
  ("xd_0", ⟨none, (.scalar 55)⟩),
  ("xd_1", ⟨none, (.scalar 56)⟩),
  ("sd_0", ⟨none, (.scalar 59)⟩),
  ("sd_1", ⟨none, (.scalar 60)⟩)
]

/-- Select a top-level source loop by its exact source line. -/
def sourceLoop (line : Nat) : Option Stmt :=
  Pinned.function118.body.find? fun statement => match statement with
    | .for_ actual .. => actual == line
    | _ => false

/-- Reconstruct exact scalar-capture invariants in the original enclosing source frame. -/
def scalarCaptures (outer : FrameMap) : Nat → List Param → Option (List Equation)
  | _, [] => some []
  | offset, ⟨name, .runtime .scalar⟩ :: rest => do
    let binding ← outer.lookup name
    let .scalar source ← binding.location.term.inFrame (.local g) | none
    pure (⟨source, .local (gpow offset)⟩ :: (← scalarCaptures outer (offset + 1) rest))
  | _, _ => none

/-- A loop obligation retains its exact decoded source statement and finite checked invariant. -/
structure Obligation where
  /-- The original source loop counter. -/
  counter : String
  /-- The original source iteration body. -/
  body : List Stmt
  /-- The runtime stopping value in the helper ABI. -/
  stop : Term
  /-- Every invariant equality required at the helper entry. -/
  equations : List Equation
  /-- Every source binding destination before the helper's generated tail. -/
  hints : List Synthesis.Hint

/-- The self-frame cell and all captured scalars are exact invariant obligations. -/
def obligation (outer : FrameMap) (helper : Compiler.Function) (statement : Stmt) : Option Obligation := do
  let .for_ _ counter _ (.runtime hi) body := statement | none
  let encoded ← outer.encode Pinned.source hi
  let .scalar bound ← encoded.inFrame (.local g) | none
  let captures ← scalarCaptures outer 4 (helper.source.params.drop 2)
  let equations := ⟨.local (gpow (2 + helper.argumentCells)), .frame 1⟩ ::
    ⟨bound, .local (gpow 3)⟩ :: captures
  let hints ← body.mapM fun statement => match statement with
    | .let_ line name _ =>
      if name = "dup" then some (⟨line, some ⟨none, .scalar 10⟩⟩ : Synthesis.Hint) else none
    | .hintWitness line .. => some ⟨line, none⟩
    | _ => none
  pure ⟨counter, body, .local (gpow 3), equations, hints⟩

/-- Construct one complete finite loop-body and tail certificate from the original source statement. -/
def candidate (raw : Array Translation.Pinned.RawInstruction) (outer : FrameMap)
    (helper : Compiler.Function) (line : Nat) : Option LoopValidation.Certificate := do
  let source ← sourceLoop line
  let selected ← obligation outer helper source
  LoopSynthesis.candidate Pinned.source raw helper outer selected.counter selected.body selected.stop selected.equations [] selected.hints

/-- Each successful candidate has the original source statement and an independently accepted finite certificate. -/
theorem candidate_checked (raw : Array Translation.Pinned.RawInstruction) (outer : FrameMap)
    (helper : Compiler.Function) (line : Nat) (certificate : LoopValidation.Certificate)
    (generated : candidate raw outer helper line = some certificate) :
    ∃ statement selected result, sourceLoop line = some statement ∧ obligation outer helper statement = some selected ∧
      LoopValidation.check Pinned.source raw helper outer selected.counter selected.body selected.stop
        selected.equations [] certificate = some result := by
  obtain ⟨statement, found, rest⟩ := Option.bind_eq_some_iff.mp generated
  obtain ⟨selected, selectedProof, constructed⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨result, checked⟩ := LoopSynthesis.candidate_checked Pinned.source raw helper outer selected.counter
    selected.body selected.stop selected.equations [] selected.hints certificate constructed
  exact ⟨statement, selected, result, found, selectedProof, checked⟩

/-- Explicit finite helper obligations count only independently accepted complete loop bodies and tails. -/
def checkedIndices : List Nat := [34, 35]

/-- Every selected finite loop obligation must independently accept. -/
def check (raw : Array Translation.Pinned.RawInstruction) (index : Nat) : Bool :=
  match index with
  | 34 => (candidate raw outer0 CompilerData.function34 4471).isSome
  | 35 => (candidate raw outer1 CompilerData.function35 4474).isSome
  | _ => false

/-- Every listed helper must validate its complete body, recursive edge, copies and final return. -/
def accepted (raw : Array Translation.Pinned.RawInstruction) : Bool := checkedIndices.all (check raw)

end LeanVmSecurity.Recursion.Translation.Dsl.LoopPinned
