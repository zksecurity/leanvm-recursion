/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractConstruction
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceLoopSynthesis
public import LeanVmSecurityTests.GuestBranches
public import LeanVmSecurityTests.GuestLoopValidation
public meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractConstruction
public meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceLoopSynthesis
public meta import LeanVmSecurityTests.GuestBranches
public meta import LeanVmSecurityTests.GuestLoopValidation

/-! Complete source traces check both runtime arms, scoped bindings and finite recursive-loop edges. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestSourceTrace
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- Nested source hints identify both scoped arms and the complete enclosing return. -/
def hints : List FlowOccurrence := [
  .node 1 0 9 [] [.node 2 5 6 [⟨some 1, .constant (1, 0, 0)⟩] [],
    .node 3 8 9 [⟨some 2, .constant (2, 0, 0)⟩] []],
  .node 4 9 12 [] []]

/-- The complete branch contract retains the actual parameter cell and complete ABI return. -/
def home : ContractCalls.Contract := ⟨GuestBranches.home, GuestBranches.map, [], []⟩

/-- Every constructed branch trace must pass the independent complete-range contract checker. -/
def accepted (raw : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction)
    (occurrences : List FlowOccurrence) : Bool :=
  (ContractConstruction.sourceEntry ⟨[], []⟩ raw #[] #[] home occurrences).any fun entry =>
    ContractTable.checkEntry ⟨[], []⟩ raw #[] #[] entry

#guard accepted GuestBranches.raw hints
#guard !accepted (GuestBranches.raw.set! 4 (.jump 2 5 4)) hints
#guard !accepted (GuestBranches.raw.set! 7 (.jump 4 5 6)) hints
#guard !accepted GuestBranches.raw [.node 1 0 10 [] [.node 2 5 6 [⟨some 1, .constant (1, 0, 0)⟩] [],
  .node 3 8 9 [⟨some 2, .constant (2, 0, 0)⟩] []], .node 4 9 12 [] []]

/-- A complete loop iteration consumes the actual prefix before checking its invariant-preserving recursive edge. -/
def loopCandidate : Option SourceLoopValidation.Certificate :=
  SourceLoopSynthesis.candidate ⟨[], []⟩ GuestLoopValidation.raw #[] #[] GuestLoopValidation.helper [] "i"
    GuestLoopValidation.body (.local (gpow 3)) [] [] [] [.node 1 0 0 [] []]

#guard loopCandidate.isSome
#guard loopCandidate.any fun c => (SourceLoopValidation.check ⟨[], []⟩ GuestLoopValidation.raw #[] #[]
  GuestLoopValidation.helper [] "i" GuestLoopValidation.body (.local (gpow 3)) [] [] [] c).isSome
#guard loopCandidate.any fun c => !(SourceLoopValidation.check ⟨[], []⟩
  (GuestLoopValidation.raw.set! 10 (.deref 11 5 4 .cell)) #[] #[] GuestLoopValidation.helper [] "i"
  GuestLoopValidation.body (.local (gpow 3)) [] [] [] c).isSome
#guard loopCandidate.any fun c => !(SourceLoopValidation.check ⟨[], []⟩ GuestLoopValidation.raw #[] #[]
  GuestLoopValidation.helper [] "i" GuestLoopValidation.body (.local (gpow 3)) [] [] []
  { c with tail := { c.tail with captures := [] } }).isSome

/-- A checked literal range retains its exact operand and bound across later source statements. -/
def rangeMap : FrameMap := [("window", ⟨none, .scalar 2⟩)]

/-- Both actual reads and the complement equation establish the original range assertion. -/
def rangeFacts : List Equation := [
  ⟨.load (.local (gpow 2)) 1, .local (gpow 4)⟩,
  ⟨.load (.local (gpow 3)) 1, .local (gpow 5)⟩,
  ⟨.mul (.mul (.local (gpow 2)) (.local (gpow 3))) (.constant (ofK g)),
    .constant (ofK (gpow 8))⟩]

/-- The range evidence retains the original argument and independently checked instruction equations. -/
def rangeEvidence : RangeArgument.Evidence := ⟨.encoded, ⟨.local (gpow 3), .premise 0, .premise 1, .premise 2⟩⟩

#guard RangeArgument.check ⟨[], []⟩ rangeMap rangeFacts (.assertLt 1 (.var "window") (.const 8)) rangeEvidence
#guard !(RangeArgument.check ⟨[], []⟩ rangeMap rangeFacts (.assertLt 1 (.var "window") (.const 7)) rangeEvidence)
#guard !(RangeArgument.check ⟨[], []⟩ rangeMap (rangeFacts.eraseIdx 0)
  (.assertLt 1 (.var "window") (.const 8)) rangeEvidence)
#guard (RangeArgument.facts ⟨[], []⟩ rangeMap rangeFacts (.assertLt 1 (.var "window") (.const 8)) rangeEvidence).getLast?.any
  fun eq => eq.left == FiniteRoots.term (.local (gpow 2)) 0 8 && eq.right == .constant 0

end LeanVmSecurityTests.GuestSourceTrace
