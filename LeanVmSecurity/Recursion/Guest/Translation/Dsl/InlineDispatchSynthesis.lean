/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.InlineDispatch
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.CompilerPinned
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ArgumentSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ExponentBoundSynthesis

/-! Inline dispatch candidates consume exported table targets without trusting their addresses or source bounds. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.InlineDispatchSynthesis
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Every candidate fixes its actual jump operands, complete finite arm range and initialized table cells. -/
def candidate (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (start : Nat) (map : FrameMap)
    (premises : List Equation) (expression : Expr) (count : Nat) : Option InlineDispatch.Certificate := do
  let .jump condition destination frame ← raw[start]? | none
  let tableOffset ← ((raw.extract (start - 64) start).toList.reverse).findSome? fun instruction =>
    match instruction with
    | .deref _ offset result .cell => if result == destination then some offset else none
    | _ => none
  let (argument, .scalar value) ← ArgumentSynthesis.expression ast map premises expression | none
  let range ← ExponentBoundSynthesis.candidate premises value count
  let slots ← CompilerPinned.targets
  let slots := slots.toList
  let targets ← (List.range count).mapM fun i => do
    let slot ← slots.find? (fun slot => slot.offset == tableOffset + i)
    let home ← CompilerData.functions[slot.function]?
    pure (home.entry + slot.localPc)
  let globals := Id.run do
    let mut initialized : Std.HashMap Nat (E × Nat) := {}
    for (equation, position) in (GlobalInitialization.equations raw).zipIdx do
      let (.local location, .constant value) := (equation.left, equation.right) | continue
      initialized := initialized.insert location.toBitVec.toNat (value, position)
    return initialized
  let tables ← targets.zipIdx.mapM fun (target, i) => do
    let (value, premise) ← globals[(gpow (tableOffset + i)).toBitVec.toNat]?
    guard (value == ofK (gpow target))
    pure (EqualityProof.premise premise)
  let index := Derive.searchIndex premises (Derive.defined premises)
  let certificate : InlineDispatch.Certificate := {
    argument, value, range, tableOffset, condition, destination, frame
    target := fun i => targets[i]?.getD 0
    table := fun i => tables[i]?.getD (.constant 0)
    conditionProof := ← Derive.equalityIndexed premises index (.local (gpow condition)) (.constant 1)
    dispatch := ← Derive.equalityIndexed premises index (.local (gpow destination)) (.load value (gpow tableOffset))
    frameProof := ← Derive.equalityIndexed premises index (.local (gpow frame)) (.frame 1) }
  guard (InlineDispatch.check ast raw start map premises expression count certificate)
  pure certificate

end LeanVmSecurity.Recursion.Translation.Dsl.InlineDispatchSynthesis
