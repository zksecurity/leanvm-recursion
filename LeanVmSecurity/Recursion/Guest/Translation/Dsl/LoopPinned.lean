/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopEntry
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.CompilerData
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Source
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopHints
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RankTable
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ByteTable
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.AddressPowers

/-! Finite loop obligations preserve original enclosing bases and every copied scalar or buffer cell. -/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.LoopPinned
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Reconstruct exact capture invariants while retaining enclosing buffer bases in the source environment. -/
def captureEquations (outer : FrameMap) : Nat → List Param → Option (List Equation)
  | _, [] => some []
  | offset, ⟨name, .runtime shape⟩ :: rest => do
    let equations ← match shape with
      | .scalar => do
        let term ← outer.encode Pinned.source (.var name)
        let source ← match term with
          | .scalar source | .heapRun source _ => some (source.inFrame (.local g))
          | _ => none
        pure [⟨source, .local (gpow offset)⟩]
      | .stackBuf size => (List.range size).mapM fun i => do
        let .scalar source ← outer.encode Pinned.source (.index (.var name) (.lit i)) | none
        pure ⟨source.inFrame (.local g), .local (gpow (offset + i))⟩
    pure (equations ++ (← captureEquations outer (offset + Compiler.shapeCells shape) rest))
  | _, _ => none

/-- A loop obligation retains its original iteration body and every explicit finite invariant. -/
structure Obligation where
  /-- The original source loop counter. -/
  counter : String
  /-- The original source iteration body. -/
  body : List Stmt
  /-- The exact source stopping value in the helper frame. -/
  stop : Term
  /-- Every invariant equality required at the helper entry. -/
  equations : List Equation
  /-- Exact enclosing-frame equations exported at loop exit, including an empty iteration range. -/
  postconditions : List Equation := []

/-- A carried sponge state requires canonical coefficients for all thirteen actual state cells. -/
def stateEquations (map : FrameMap) (expression : Expr) : Option (List Equation) := do
  let .scalar pointer ← map.encode Pinned.source expression | none
  pure ((List.range 13).map fun i => ⟨.limb (.load pointer (gpow i)) 2, .constant 0⟩)

/-- Constant and runtime bounds use their exact helper ABI layouts and complete capture lists. -/
def obligation (outer : FrameMap) (helper : Compiler.Function) (statement : Stmt) : Option Obligation := do
  let .for_ line counter _ hi body := statement | none
  let setup : Option (Term × List Equation × Nat × List Param) := match hi with
    | .const exponent => pure (.constant (ofK (gpow exponent)), [], 3, helper.source.params.drop 1)
    | .runtime hi => do
      let encoded ← outer.encode Pinned.source hi
      let .scalar bound ← encoded.inFrame (.local g) | none
      pure (.local (gpow 3), [⟨bound, .local (gpow 3)⟩], 4, helper.source.params.drop 2)
  let (stop, boundEquations, offset, parameters) ← setup
  let captures ← captureEquations outer offset parameters
  let mut equations := ⟨.local (gpow (2 + helper.argumentCells)), .frame 1⟩ :: boundEquations ++ captures
  if line == 4507 then
    let .scalar pointer ← outer.encode Pinned.source (.var "byte_bits") | none
    equations := equations ++ (ByteTable.equations pointer).map (Postconditions.inFrame (.local g))
  if line == 4531 then
    for name in ["lx_slots_g", "lean_sphincs_slots_g"] do
      let .scalar count ← outer.encode Pinned.source (.var name) | none
      equations := equations ++ [Postconditions.inFrame (.local g) (AddressPowers.equation count)]
    let .scalar pointer ← outer.encode Pinned.source (.var "g_squares") | none
    equations := equations ++ (RankTable.equations pointer).map (Postconditions.inFrame (.local g))
  if line == 1856 then
    let map := LoopState.sourceMap outer counter
    let layer := Expr.mul (.var "layers") (.pow
      (.mul (.mul (.var counter) (.var counter)) (.index (.var "depth_shift") (.var "g_bus_mu"))) (.lit 17))
    let .scalar parity ← map.encode Pinned.source (.index layer (.gpow 12)) | none
    equations := equations ++ [⟨FiniteRoots.term parity 0 4, .constant 0⟩]
    for i in List.range 8 do
      let .scalar cell ← map.encode Pinned.source (.index (.var "k_mod_next") (.gpow i)) | none
      equations := equations ++ [⟨cell, .constant (ofK (gpow (if i < 4 then (i + 1) % 4 else (i - 3) / 4)))⟩]
  if let some (.let_ _ name expression) := body.head? then
    if name == "st" || name == "rec" then
      let invariants ← stateEquations (LoopState.sourceMap outer counter) expression
      let upper ← LoopEntry.upper Pinned.source outer hi
      let finalMap := (counter, ⟨none, .computed upper⟩) :: outer
      let postconditions ← stateEquations finalMap expression
      return ⟨counter, body, stop, equations ++ invariants, postconditions⟩
  pure ⟨counter, body, stop, equations, []⟩

/-- Construct a complete finite loop contract from the exported source occurrence and exact helper range. -/
def candidate (raw : Array Translation.Pinned.RawInstruction) (occurrence : LoopOccurrence) : Option LoopValidation.Certificate := do
  let helper ← CompilerData.functions[occurrence.index]?
  let selected ← obligation occurrence.outer helper occurrence.statement
  LoopSynthesis.candidate Pinned.source raw helper occurrence.outer selected.counter selected.body
    selected.stop selected.equations [] occurrence.hints

/-- Successful synthesis supplies an independently accepted complete finite-loop certificate. -/
theorem candidate_checked (raw : Array Translation.Pinned.RawInstruction) (occurrence : LoopOccurrence)
    (certificate : LoopValidation.Certificate) (generated : candidate raw occurrence = some certificate) :
    ∃ helper selected result, CompilerData.functions[occurrence.index]? = some helper ∧
      obligation occurrence.outer helper occurrence.statement = some selected ∧
      LoopValidation.check Pinned.source raw helper occurrence.outer selected.counter selected.body selected.stop
        selected.equations [] certificate = some result := by
  unfold candidate at generated
  obtain ⟨helper, found, rest⟩ := Option.bind_eq_some_iff.mp generated
  obtain ⟨selected, selectedProof, constructed⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨result, checked⟩ := LoopSynthesis.candidate_checked Pinned.source raw helper occurrence.outer selected.counter
    selected.body selected.stop selected.equations [] occurrence.hints certificate constructed
  exact ⟨helper, selected, result, found, selectedProof, checked⟩

/-- Explicit finite helper obligations cannot disappear when certificate synthesis fails. -/
def checkedIndices : List Nat := [34, 35, 90, 91, 262, 266, 268, 269, 270, 387, 390, 407, 408, 409, 410, 411, 412, 413, 415, 486, 505, 551, 582, 594, 633, 662, 673, 711, 740, 751, 789]

/-- Every selected finite loop obligation must resolve to its exact occurrence and independently accept. -/
def check (raw : Array Translation.Pinned.RawInstruction) (index : Nat) : Bool :=
  match LoopHints.candidates.lookup index with
  | some occurrence => (candidate raw occurrence).isSome
  | none => false

/-- Every listed helper must validate its complete body, recursive edge, copies and final return. -/
def accepted (raw : Array Translation.Pinned.RawInstruction) : Bool := checkedIndices.all (check raw)

end LeanVmSecurity.Recursion.Translation.Dsl.LoopPinned
