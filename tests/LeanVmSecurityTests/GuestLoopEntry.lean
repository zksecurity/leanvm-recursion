/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopEntrySynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractRegistry
public import LeanVmSecurityTests.GuestSourceTrace
public import LeanVmSecurityTests.GuestLoopValidation
public meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopEntrySynthesis
public meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractRegistry
public meta import LeanVmSecurityTests.GuestSourceTrace
public meta import LeanVmSecurityTests.GuestLoopValidation

/-! Loop-entry certificates reject altered source bodies, saved registers, exact captures and jump operands. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestLoopEntry
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- A local helper contract retains one demanded captured cell in its first-frame invariant. -/
def contract : LoopContract.Contract :=
  ⟨GuestLoopValidation.helper, [], "i", GuestLoopValidation.body, .local (gpow 3),
    [⟨.local (gpow 5), .constant 7⟩], [], [], .all, []⟩

/-- The actual conditional helper jump demands all three advised operands. -/
def raw : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction := #[.jump 2 3 4]

/-- The exact source loop starts at one and stops at the static generator power. -/
def statement : Stmt := .for_ 2 "i" 0 (.const 2) GuestLoopValidation.body

/-- Established caller instructions bind each initial helper cell and the comparison exactly. -/
def facts : List Equation := [
  ⟨.local (gpow 2), .constant (1 + ofK (gpow 2))⟩,
  ⟨.local (gpow 3), .constant 1⟩,
  ⟨.load (.local (gpow 4)) 1, .constant (ofK g)⟩,
  ⟨.load (.local (gpow 4)) g, .frame 1⟩,
  ⟨.load (.local (gpow 4)) (gpow 2), .constant 1⟩,
  ⟨.load (.local (gpow 4)) (gpow 3), .constant (ofK (gpow 2))⟩,
  ⟨.load (.local (gpow 4)) (gpow 5), .constant 7⟩]

/-- Successful synthesis still checks every source identity and copied invariant independently. -/
def accepted (raw : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction)
    (source : Stmt) (premises : List Equation) : Bool :=
  (LoopEntrySynthesis.candidate ⟨[], []⟩ raw #[contract] 0 [] premises [] source).isSome

#guard accepted raw statement facts
#guard accepted raw statement (facts.set 0 ⟨.local (gpow 2), .constant 1⟩)
#guard !accepted raw statement (facts.set 0 ⟨.local (gpow 2), .constant 0⟩)
#guard !(LoopComparison.check [] (.constant 1) (.constant 1) (.constant 1)
  (.nonzero (.constant 1) (.constant 0)))
#guard !(LoopComparison.check [] (.constant 0) (.constant 1) (.constant (ofK g))
  (.nonzero (.constant 0) (.constant (1 + ofK g))))
#guard !accepted (raw.set! 0 (.jump 2 3 5)) statement facts
#guard !accepted raw (.for_ 2 "i" 1 (.const 2) GuestLoopValidation.body) facts
#guard !accepted raw (.for_ 2 "j" 0 (.const 2) GuestLoopValidation.body) facts
#guard !accepted raw (.for_ 2 "i" 0 (.const 2) [.assertEq 1 (.var "i") (.lit 0)]) facts
#guard !accepted raw statement (facts.take 6)
#guard !accepted raw statement (facts.set 2 ⟨.load (.local (gpow 4)) 1, .constant 1⟩)
#guard !accepted raw statement (facts.set 3 ⟨.load (.local (gpow 4)) g, .constant 1⟩)

/-- A complete loop entry composes into the enclosing source trace at the exact successor cursor. -/
def composed : Bool := Id.run do
  let some entry := LoopEntrySynthesis.candidate ⟨[], []⟩ raw #[contract] 0 [] facts [] statement | return false
  return (SourceTrace.check ⟨[], []⟩ raw #[] #[contract] 0 [] facts [] [statement] (.runtimeLoop entry .done)).isSome

#guard composed

/-- The accepted finite helper registers only after checking its complete source body and every capture copy. -/
def completeHelper : LoopContract.Contract :=
  ⟨GuestLoopValidation.helper, [], "i", GuestLoopValidation.body, .local (gpow 3), [], [], [], .all, []⟩

#guard GuestSourceTrace.loopCandidate.any fun certificate =>
  (ContractRegistry.checkEntry ⟨[], []⟩ GuestLoopValidation.raw ⟨#[], #[]⟩ (.loop completeHelper certificate)).isSome
#guard GuestSourceTrace.loopCandidate.any fun certificate =>
  !(ContractRegistry.checkEntry ⟨[], []⟩ GuestLoopValidation.raw ⟨#[], #[]⟩
    (.loop completeHelper { certificate with tail := { certificate.tail with captures := [] } })).isSome

/-- A complete helper may export only its checked enclosing-frame equations at the final cutpoint. -/
def exportingHelper : LoopContract.Contract :=
  { completeHelper with postconditions := [⟨.constant 1, .constant 1⟩] }

#guard GuestSourceTrace.loopCandidate.any fun certificate =>
  !(ContractRegistry.checkEntry ⟨[], []⟩ GuestLoopValidation.raw ⟨#[], #[]⟩ (.loop exportingHelper certificate)).isSome
#guard GuestSourceTrace.loopCandidate.any fun certificate =>
  (ContractRegistry.checkEntry ⟨[], []⟩ GuestLoopValidation.raw ⟨#[], #[]⟩
    (.loop exportingHelper { certificate with postconditions := [.equality (.constant 1)] })).isSome
#guard GuestSourceTrace.loopCandidate.any fun certificate =>
  !(ContractRegistry.checkEntry ⟨[], []⟩ GuestLoopValidation.raw ⟨#[], #[]⟩
    (.loop exportingHelper { certificate with postconditions := [.equality (.constant 0)] })).isSome
#guard (LoopEntrySynthesis.candidate ⟨[], []⟩ raw
  #[{ contract with postconditions := [⟨.local (gpow 5), .constant 7⟩] }] 0 [] facts [] statement).isSome
#guard !(LoopEntrySynthesis.candidate ⟨[], []⟩ raw
  #[{ contract with postconditions := [⟨.local (gpow 5), .constant 7⟩] }] 0 [] facts []
  (.for_ 2 "i" 0 (.const 0) GuestLoopValidation.body)).isSome

end LeanVmSecurityTests.GuestLoopEntry
