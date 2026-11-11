/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.BoundedRead
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Derive
public import LeanVmSecurity.Recursion.Guest.Translation.Program

/-! Fixed-cell candidates retain only original initializer writes and an independently checked frame origin. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.BoundedReadSynthesis
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- An initialized upper cell supplies a bounded candidate only after both original equations check. -/
def candidate (raw : Array Translation.Pinned.RawInstruction) (premises : List Equation)
    (index : DerivationIndex) (target : Nat) : Option BoundedRead.Certificate := do
  let origin ← Derive.equalityIndexed premises index (.frame 1) (.constant 1)
  Id.run do
    for instruction in raw do
      if instruction.instruction.opcode == .jump then break
      let .set ceiling _ _ _ := instruction | continue
      if target > ceiling || ceiling ≥ 2 ^ 64 - 1 then continue
      let term := Term.local (gpow ceiling)
      if let some accessed := Derive.equalityIndexed premises index term term then
        let certificate : BoundedRead.Certificate := ⟨target, ceiling, origin, accessed⟩
        if BoundedRead.check premises certificate then return some certificate
    return none

end LeanVmSecurity.Recursion.Translation.Dsl.BoundedReadSynthesis
