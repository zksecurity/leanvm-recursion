/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ProgramValidation
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ProgramValidation

/-! Whole-program checking retains main's original signature, assertions and initialized instruction bindings. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestProgramValidation
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The source main asserts an exact initialized memory cell before returning no results. -/
def source : Func := ⟨"main", [], [],
  [.letHintWitness 1 "value" "value", .assertEq 2 (.var "value") (.lit 7), .return_ 3 []], false⟩

/-- The initializer fixes the actual frame-one cell used by the main certificate. -/
def raw : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction := #[.set 2 7 0 0]

/-- Main consumes the actual initializer and proves its assertion from that instruction's equation. -/
def certificate : ProgramValidation.Certificate := ⟨[], source.body.take 2, 3,
  .consume [.setConstant (gpow 2) (ofK (K.ofBits 7))]
    (.step (.hint 2) (.step (.assertion (.premise 1)) .done))⟩

#guard ProgramValidation.validate ⟨[source], []⟩ raw certificate
#guard !ProgramValidation.validate ⟨[], []⟩ raw certificate
#guard !ProgramValidation.validate ⟨[{source with params := [⟨"extra", .runtime .scalar⟩]}], []⟩ raw certificate
#guard !ProgramValidation.validate ⟨[{source with returns := [.scalar]}], []⟩ raw certificate
#guard !ProgramValidation.validate ⟨[source], []⟩ #[.set 2 8 0 0] certificate
#guard !ProgramValidation.validate ⟨[source], []⟩ raw
  {certificate with main := .step (.hint 2) (.step (.assertion (.premise 1)) .done)}
#guard !ProgramValidation.validate ⟨[source], []⟩ raw {certificate with returnLine := 4}
#guard !ProgramValidation.validate ⟨[source], []⟩ raw {certificate with statements := []}

/-- Main's returned environment binds an accessed allocation to its exact physical stack run. -/
def allocation : Func := ⟨"main", [], [],
  [.let_ 1 "buffer" (.stackBuf 1), .assertEq 2 (.index (.var "buffer") (.lit 0)) (.lit 7), .return_ 3 []], false⟩

/-- The allocation certificate retains the actual initialized cell at its original offset. -/
def allocationCertificate (offset : Nat) : ProgramValidation.Certificate :=
  ⟨[], allocation.body.take 2, 3, .consume [.setConstant (gpow 2) (ofK (K.ofBits 7))]
    (.step (.stack offset) (.step (.assertion (.premise 1)) .done))⟩

#guard ProgramValidation.validate ⟨[allocation], []⟩ raw (allocationCertificate 2)
#guard !ProgramValidation.validate ⟨[allocation], []⟩ raw (allocationCertificate 3)
#guard (ProgramValidation.check ⟨[allocation], []⟩ raw (allocationCertificate 2)).any fun map =>
  map.lookup "buffer" == some ⟨none, .stack 2 1⟩

end LeanVmSecurityTests.GuestProgramValidation
