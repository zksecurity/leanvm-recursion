/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceLoopCasesSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceLoopDomainSynthesis
public import LeanVmSecurityTests.GuestLoopValidation
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceLoopCasesSynthesis
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceLoopDomainSynthesis
meta import LeanVmSecurityTests.GuestLoopValidation

/-! Finite counter families reject incomplete coverage, unproved bounds and altered recursive-frame transfers. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestLoopCases
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The common cutpoint invariant includes the stopping counter and every active case. -/
def contract : LoopContract.Contract :=
  ⟨GuestLoopValidation.helper, [], "i", GuestLoopValidation.body, .local (gpow 3),
    [⟨FiniteRoots.term (.local (gpow 2)) 0 3, .constant 0⟩,
      ⟨.local (gpow 3), .constant (ofK (gpow 2))⟩], [], [], .finite 2, []⟩

/-- Both active counter values independently check the unchanged complete source iteration. -/
def candidate : Option SourceLoopCases.Certificate :=
  SourceLoopCasesSynthesis.candidate ⟨[], []⟩ GuestLoopValidation.raw #[] #[] contract 2 [.node 1 0 0 [] []]

#guard candidate.isSome
#guard candidate.any (SourceLoopCases.check ⟨[], []⟩ GuestLoopValidation.raw #[] #[] contract)
#guard candidate.any fun certificate => !(SourceLoopCases.check ⟨[], []⟩ GuestLoopValidation.raw #[] #[]
  contract { certificate with bound := 3 })
#guard candidate.any fun certificate => !(SourceLoopCases.check ⟨[], []⟩ GuestLoopValidation.raw #[] #[]
  contract { certificate with cases := fun index =>
    if index = 1 then { certificate.cases index with body := .done } else certificate.cases index })
#guard candidate.any fun certificate => !(SourceLoopCases.check ⟨[], []⟩
  (GuestLoopValidation.raw.set! 10 (.deref 11 5 4 .cell)) #[] #[] contract certificate)

/-- Each next cutpoint must be established at the exact recursively copied frame. -/
def refined : LoopContract.Contract := { contract with cutpoints := [[],
  [⟨.local (gpow 3), .constant (ofK (gpow 2))⟩],
  [⟨.local (gpow 2), .constant (ofK (gpow 2))⟩]] }

#guard (SourceLoopCasesSynthesis.candidate ⟨[], []⟩ GuestLoopValidation.raw #[] #[] refined 2
  [.node 1 0 0 [] []]).isSome
#guard candidate.any fun certificate => !(SourceLoopCases.check ⟨[], []⟩ GuestLoopValidation.raw #[] #[]
  { contract with cutpoints := [[], [⟨.load (.local (gpow 4)) 1, .constant 0⟩]] } certificate)
#guard candidate.any fun certificate => !(SourceLoopCases.check ⟨[], []⟩ GuestLoopValidation.raw #[] #[]
  { contract with cutpoints := [[], [⟨.local (gpow 3), .constant 1⟩]] } certificate)

/-- A symbolic iteration obtains its active counter range from the exact helper domain. -/
def bounded : LoopContract.Contract :=
  { contract with equations := contract.equations.tail }

/-- The complete symbolic body and recursive copies are independently checked once. -/
def boundedCandidate : Option SourceLoopDomain.Certificate :=
  SourceLoopDomainSynthesis.candidate ⟨[], []⟩ GuestLoopValidation.raw #[] #[] bounded 2 [.node 1 0 0 [] []]

#guard boundedCandidate.isSome
#guard boundedCandidate.any (SourceLoopDomain.check ⟨[], []⟩ GuestLoopValidation.raw #[] #[] bounded)
#guard boundedCandidate.any fun certificate => !SourceLoopDomain.check ⟨[], []⟩ GuestLoopValidation.raw #[] #[]
  { bounded with domain := .all } certificate
#guard boundedCandidate.any fun certificate => !SourceLoopDomain.check ⟨[], []⟩ GuestLoopValidation.raw #[] #[]
  bounded { certificate with capacity := 3 }
#guard boundedCandidate.any fun certificate => !SourceLoopDomain.check ⟨[], []⟩ GuestLoopValidation.raw #[] #[]
  { bounded with cutpoints := [[]] } certificate
#guard boundedCandidate.any fun certificate => !SourceLoopDomain.check ⟨[], []⟩
  (GuestLoopValidation.raw.set! 10 (.deref 11 5 4 .cell)) #[] #[] bounded certificate

end LeanVmSecurityTests.GuestLoopCases
