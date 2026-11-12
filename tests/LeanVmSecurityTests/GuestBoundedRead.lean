/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ProgramValidation
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.BoundedReadSynthesis
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ProgramValidation
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.BoundedReadSynthesis

/-! Fixed-cell addressability retains the actual frame origin, upper write and requested index. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestBoundedRead
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The original initial frame and one higher initialized cell are the only facts. -/
def facts : List Equation := ProgramValidation.initialFacts ++ [⟨.local (gpow 10), .constant 7⟩]

/-- The lower read retains independent evidence for the frame origin and upper cell. -/
def evidence : BoundedRead.Certificate := ⟨5, 10, .premise 0, .left (.premise 1)⟩

#guard BoundedRead.check facts evidence
#guard !BoundedRead.check facts {evidence with target := 11}
#guard !BoundedRead.check facts {evidence with ceiling := 2 ^ 64 - 1}
#guard !BoundedRead.check facts {evidence with origin := .frame 1}
#guard !BoundedRead.check facts {evidence with accessed := .constant 7}
#guard !BoundedRead.check (facts.take 1) evidence
#guard !BoundedRead.check [⟨.frame 1, .constant 2⟩, ⟨.local (gpow 10), .constant 7⟩] evidence

/-- Main may bind a lower advice cell before its first direct instruction access. -/
def source : Func := ⟨"main", [], [],
  [.letHintWitness 1 "value" "value", .assertEq 2 (.var "value") (.var "value"), .return_ 3 []], false⟩

/-- Only the actual higher write is present in the program. -/
def raw : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction := #[.set 10 7 0 0]

/-- Complete checking supplies the lower cell from the same image before reconstructing main. -/
def certificate : ProgramValidation.Certificate := ⟨[], source.body.take 2, 3,
  .consume [.setConstant (gpow 10) (ofK (K.ofBits 7))]
    (.fixedRead evidence (.step (.hint 5) (.step (.assertion (.premise 2)) .done)))⟩

#guard ProgramValidation.validate ⟨[source], []⟩ raw certificate
#guard !ProgramValidation.validate ⟨[source], []⟩ raw
  {certificate with main := (.consume [.setConstant (gpow 10) (ofK (K.ofBits 7))]
    (.step (.hint 5) (.step (.assertion (.premise 2)) .done)))}
#guard (BoundedReadSynthesis.candidate raw facts (Derive.searchIndex facts (Derive.defined facts)) 5).isSome
#guard (BoundedReadSynthesis.candidate raw facts (Derive.searchIndex facts (Derive.defined facts)) 11).isNone

end LeanVmSecurityTests.GuestBoundedRead
