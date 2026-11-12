/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Retrospective
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Derive
public meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Derive
public meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Retrospective

/-! Same-entry observation supplies actual future memory facts while retaining the complete original body. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestRetrospective
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The original source asserts an advised value before the checked instruction prefix is consumed. -/
def source : Func := ⟨"checked", [], [],
  [.letHintWitness 1 "value" "value", .assertEq 2 (.var "value") (.lit 7), .return_ 3 []], false⟩

/-- The exact VM instructions constrain both the advised value and the saved-register return condition. -/
def raw : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction :=
  #[.set 2 7 0 0, .set 3 1 0 0, .jump 3 0 1]

/-- The contract retains the complete original source and exact frame layout. -/
def home : ContractCalls.Contract := ⟨⟨source, 0, 3, 4, [], 0, 0⟩, [], [], []⟩

/-- Every original prefix instruction remains independently checked after observation. -/
def code : List Instr := [.setConstant (gpow 2) (ofK (K.ofBits 7)), .setConstant (gpow 3) 1]

/-- Observation proves the future value at the same entry without assuming any source assertion. -/
def observation : SourceTrace.Certificate := .consume [.setConstant (gpow 2) (ofK (K.ofBits 7))] .done

/-- The complete source certificate uses the observed value and still checks the original instruction prefix and ABI return. -/
def candidate : Option Retrospective.Certificate := do
  let observed ← SourceTrace.check ⟨[source], []⟩ raw #[] #[] 0 [] [] [] [] observation
  let proof ← Derive.equality (extendFacts 0 code observed.equations []).1 (.local (gpow 3)) (.constant 1)
  pure ⟨[], observation, observed.equations, [.equality (.premise 0)], ⟨.step (.hint 2) (.step (.assertion (.premise 0))
    (.consume code (.finish (.returned [])))), [], 3, proof, []⟩⟩

#guard candidate.any fun certificate => (Retrospective.check ⟨[source], []⟩ raw #[] #[] home certificate).isSome
#guard candidate.any fun certificate => (Retrospective.check ⟨[source], []⟩ raw #[] #[] home
  {certificate with observation := .done}).isNone
#guard candidate.any fun certificate => (Retrospective.check ⟨[source], []⟩ (raw.set! 0 (.set 2 8 0 0)) #[] #[] home certificate).isNone
#guard candidate.any fun certificate => (Retrospective.check ⟨[source], []⟩ raw #[] #[] home
  {certificate with original := {certificate.original with source := .finish (.returned [])}}).isNone
#guard candidate.any fun certificate => (Retrospective.check ⟨[source], []⟩ raw #[] #[] home
  {certificate with original := {certificate.original with source := (.step (.hint 3)
    (.step (.assertion (.premise 0)) (.consume code (.finish (.returned [])))))}}).isNone
#guard candidate.any fun certificate => (Retrospective.check ⟨[source], []⟩ (raw.set! 2 (.jump 3 1 0)) #[] #[] home certificate).isNone

#guard candidate.any fun certificate => (Retrospective.check ⟨[source], []⟩ raw #[] #[] home
  {certificate with exportEvidence := []}).isNone
#guard candidate.any fun certificate => (Retrospective.check ⟨[source], []⟩ raw #[] #[] home
  {certificate with exports := [⟨.local (gpow 2), .constant 8⟩]}).isNone
#guard candidate.any fun certificate => (Retrospective.check ⟨[source], []⟩ raw #[] #[]
  {home with home := {home.home with entry := 1}} certificate).isNone

end LeanVmSecurityTests.GuestRetrospective
