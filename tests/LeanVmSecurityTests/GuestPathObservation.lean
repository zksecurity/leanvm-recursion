/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PathObservation
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PreconditionSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PathObservationSynthesis
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PathObservation
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PreconditionSynthesis
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PathObservationSynthesis

/-! Cross-frame observations reject changed jumps, reads, exports and unproved initialized cells. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestPathObservation
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The observation enters a helper whose first instruction accesses its advised pointer. -/
def raw : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction := #[.jump 2 3 4, .deref 2 0 3 .cell]

/-- Every original jump operand has its exact independently established caller value. -/
def facts : List Equation := [⟨.load (.frame 1) (gpow 2), .constant 1⟩,
  ⟨.load (.frame 1) (gpow 3), .constant (ofK (gpow 1))⟩,
  ⟨.load (.frame 1) (gpow 4), .frame (gpow 10)⟩]

/-- The actual advised helper frame remains explicit in the exported pointer equation. -/
def helper : Term := .load (.frame 1) (gpow 4)

/-- Only the pointer actually used by the helper read gains an addressability consequence. -/
def goal : Equation := AddressPowers.equation (.load helper (gpow 2))

/-- A finite exact call transition and demanded read prove the caller-visible property. -/
def evidence : PathObservation.Certificate :=
  .taken 1 (.equal (.premise 0) (.constant 1)) (.premise 1)
    (.consume [.deref (gpow 2) 1 (gpow 3) .cell] (.closure (.finish
      [((PreconditionSynthesis.established
        (AddressPowers.facts (addressClosure (facts ++ (prefixFacts 1 [.deref (gpow 2) 1 (gpow 3) .cell]).1.map (Postconditions.inFrame helper))))) goal).getD (.equality (.premise 0))])))

#guard PathObservation.check raw #[] [goal] 0 (.frame 1) facts evidence
#guard !PathObservation.check raw #[] [goal] 0 (.frame 1) facts.tail evidence
#guard !PathObservation.check raw #[] [goal] 0 (.frame 1) (facts.take 1) evidence
#guard !PathObservation.check #[.jump 2 3 5, .deref 2 0 3 .cell] #[] [goal] 0 (.frame 1) facts evidence
#guard !PathObservation.check #[.jump 2 3 4, .deref 5 0 3 .cell] #[] [goal] 0 (.frame 1) facts evidence
#guard !PathObservation.check raw #[] [AddressPowers.equation (.load helper (gpow 5))] 0 (.frame 1) facts evidence
#guard !PathObservation.check raw #[] [goal] 0 (.frame 1) facts (.global 2 1 (.premise 0) evidence)

/-- The list count and coverage pointer retain their exact original scalar cells. -/
def count : Term := .local (gpow 2)

/-- An unused coverage pointer remains an arbitrary defined source scalar. -/
def region : Term := .local (gpow 3)

/-- The conditional contract imposes its pointer requirement only on the nonempty path. -/
def conditional : Equation := AddressPowers.whenNonempty region count

/-- The empty path requires scalar definedness and the exact empty count, with no indirect coverage read. -/
def emptyFacts : List Equation := [⟨count, .constant 1⟩, ⟨region, region⟩]

#guard (PreconditionSynthesis.established emptyFacts conditional).isSome
#guard (PreconditionSynthesis.established emptyFacts (AddressPowers.equation region)).isNone
#guard (PreconditionSynthesis.established emptyFacts.tail conditional).isNone
#guard (PreconditionSynthesis.established (emptyFacts.take 1) conditional).isNone

/-- A nonempty path recovers the complete pointer requirement from the conditional assumption. -/
def positiveFacts : List Equation := [conditional, BranchFacts.nonzeroEquation (.add count (.constant 1))]

#guard (PreconditionSynthesis.established positiveFacts (AddressPowers.equation region)).isSome
#guard (PreconditionSynthesis.established [conditional] (AddressPowers.equation region)).isNone

/-- An observed branch can contradict the actual literal stored in its condition cell. -/
def impossibleReturnFacts : List Equation := [
  ⟨.load (.frame 1) (gpow 2), .constant 0⟩,
  ⟨.load (.frame 1) (gpow 2), .constant 1⟩]

/-- Contradictory return conditions close through checked equality evidence before exploring a successor. -/
def impossibleReturn : Option PathObservation.Certificate :=
  PathObservationSynthesis.candidate (PathObservationSynthesis.context #[.jump 2 3 4] #[])
    [goal] 0 impossibleReturnFacts

#guard impossibleReturn.any (PathObservation.check #[.jump 2 3 4] #[] [goal] 0 (.frame 1) impossibleReturnFacts)
#guard !(impossibleReturn.any (PathObservation.check #[.jump 2 3 4] #[] [goal] 0 (.frame 1) (impossibleReturnFacts.take 1)))
#guard !(impossibleReturn.any (PathObservation.check #[.jump 2 3 4] #[] [goal] 0 (.frame 1) impossibleReturnFacts.tail))

/-- Multiple initialized reads are imported in one deterministic batch, each with its own checked address. -/
def globalRaw : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction :=
  #[.set 2 1 0 0, .set 3 1 0 0, .jump 4 5 6]

/-- Both accessed global cells remain explicit before initialization facts are imported. -/
def globalFacts : List Equation :=
  [⟨.load (.constant (ofK (gpow 2))) 1, .load (.constant (ofK (gpow 2))) 1⟩,
   ⟨.load (.constant (ofK (gpow 3))) 1, .load (.constant (ofK (gpow 3))) 1⟩]

/-- The requested equation requires both independent initialized values. -/
def globalGoal : Equation :=
  ⟨.add (.load (.constant (ofK (gpow 2))) 1) (.load (.constant (ofK (gpow 3))) 1), .constant 0⟩

/-- Batch construction retains independently checked evidence for every imported global. -/
def globalEvidence : Option PathObservation.Certificate :=
  PathObservationSynthesis.candidate (PathObservationSynthesis.context globalRaw #[]) [globalGoal] 2 globalFacts

#guard globalEvidence.any (PathObservation.check globalRaw #[] [globalGoal] 2 (.frame 1) globalFacts)
#guard !(globalEvidence.any (PathObservation.check #[.set 2 1 0 0, .set 3 0 0 0, .jump 4 5 6]
  #[] [globalGoal] 2 (.frame 1) globalFacts))
#guard !(globalEvidence.any (PathObservation.check #[.set 2 1 0 0, .set 7 1 0 0, .jump 4 5 6]
  #[] [globalGoal] 2 (.frame 1) globalFacts))

/-- A finite selector domain remains independent of a requested smaller interval. -/
def narrowSelector : Term := .local (gpow 2)

/-- The last selector case reaches an actual write incompatible with its original read. -/
def narrowFacts : List Equation :=
  [⟨FiniteRoots.term narrowSelector 0 3, .constant 0⟩,
   ⟨.load (.frame 1) (gpow 4), .constant 0⟩]

/-- The requested smaller interval can exclude a case only through its complete raw execution proof. -/
def narrowGoal : Equation := ⟨FiniteRoots.term narrowSelector 0 2, .constant 0⟩

/-- Every finite case retains the original selector equation and the actual contradictory write. -/
def narrowEvidence : Option PathObservation.Certificate :=
  PathObservationSynthesis.candidate (PathObservationSynthesis.context #[.set 4 1 0 0] #[])
    [narrowGoal] 0 narrowFacts

#guard narrowEvidence.any (PathObservation.check #[.set 4 1 0 0] #[] [narrowGoal] 0 (.frame 1) narrowFacts)
#guard !(narrowEvidence.any (PathObservation.check #[.set 4 0 0 0] #[] [narrowGoal] 0 (.frame 1) narrowFacts))
#guard !(narrowEvidence.any (PathObservation.check #[.set 4 1 0 0] #[] [narrowGoal] 0 (.frame 1) narrowFacts.tail))
#guard !(narrowEvidence.any (PathObservation.check #[.set 4 1 0 0] #[] [narrowGoal] 0 (.frame 1) (narrowFacts.take 1)))

/-- A selector-derived absolute lookup enters the exact initialized helper target. -/
def dispatchRaw : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction :=
  #[.set 101 8 0 0, .jump 2 3 4, .set 0 0 0 0, .deref 2 0 3 .cell]

/-- Copied scalar selectors retain their original indirect read and exact literal choice. -/
def dispatchFacts : List Equation :=
  [⟨.load (.frame 1) (gpow 2), .constant 1⟩,
   ⟨.load (.frame 1) (gpow 3), .load (.local (gpow 5)) (gpow 100)⟩,
   ⟨.load (.frame 1) (gpow 4), .frame (gpow 10)⟩,
   ⟨.local (gpow 5), .load (.local (gpow 6)) 1⟩,
   ⟨.load (.local (gpow 6)) 1, .constant (ofK g)⟩]

/-- Dispatch synthesis must import the exact physical cell selected through the copied scalar. -/
def dispatchEvidence : Option PathObservation.Certificate :=
  PathObservationSynthesis.candidate (PathObservationSynthesis.context dispatchRaw #[]) [goal] 1 dispatchFacts

#guard dispatchEvidence.any (PathObservation.check dispatchRaw #[] [goal] 1 (.frame 1) dispatchFacts)
#guard !(dispatchEvidence.any (PathObservation.check
  #[.set 102 8 0 0, .jump 2 3 4, .set 0 0 0 0, .deref 2 0 3 .cell] #[] [goal] 1 (.frame 1) dispatchFacts))
#guard !(dispatchEvidence.any (PathObservation.check dispatchRaw #[] [goal] 1 (.frame 1) (dispatchFacts.take 4)))
#guard !(dispatchEvidence.any (PathObservation.check dispatchRaw #[] [goal] 1 (.frame 1) (dispatchFacts.take 3 ++ dispatchFacts.drop 4)))

/-- Copied pointer factors retain only the equality actually established by their frame copy. -/
def factorFacts : List Equation :=
  [⟨.local (gpow 2), .local (gpow 3)⟩,
   ⟨.pow (.mul (.local (gpow 3)) (.local (gpow 4))) (2 ^ 64 - 1), .constant 1⟩,
   ⟨.pow (.local (gpow 4)) (2 ^ 64 - 1), .constant 1⟩]

/-- Exact copied-factor recovery cancels a gap only after checking its independent group equation. -/
def factorEvidence : Option EqualityProof :=
  PreconditionSynthesis.groupFactor factorFacts (Derive.searchIndex factorFacts (Derive.defined factorFacts))
    (.local (gpow 2)) 16 (.mul (.local (gpow 3)) (.local (gpow 4))) (.operand 0 (.left (.premise 1))) (.premise 1)

#guard factorEvidence.any (checkTermEq factorFacts (.pow (.local (gpow 2)) (2 ^ 64 - 1)) (.constant 1))
#guard !(factorEvidence.any (checkTermEq (factorFacts.take 2) (.pow (.local (gpow 2)) (2 ^ 64 - 1)) (.constant 1)))
#guard !(factorEvidence.any (checkTermEq (⟨.local (gpow 2), .local (gpow 5)⟩ :: factorFacts.tail)
  (.pow (.local (gpow 2)) (2 ^ 64 - 1)) (.constant 1)))

/-- The complete helper retains one independently established requirement and one proved output equation. -/
def summaryContract : ContractCalls.Contract :=
  ⟨⟨⟨"helper", [], [], [], false⟩, 1, 1, 4, [], 0, 0⟩, [],
    [⟨.local (gpow 2), .constant 7⟩], [⟨.local (gpow 3), .constant 8⟩]⟩

/-- The observation fixes the exact saved return PC, caller FP and defined caller frame. -/
def summaryFacts : List Equation :=
  [⟨.load (.frame 1) 1, .constant (ofK (gpow 2))⟩,
   ⟨.load (.frame 1) g, .frame (gpow 10)⟩,
   ⟨.load (.frame (gpow 10)) 1, .constant 1⟩,
   ⟨.load (.frame 1) (gpow 2), .constant 7⟩]

/-- A summary exports only the selected complete contract's exact rebased postcondition. -/
def summaryGoal : Equation := ⟨.load (.frame 1) (gpow 3), .constant 8⟩

/-- Independently checked saved registers and assumptions justify the exact continuation. -/
def summaryCertificate : RawSummary.Certificate :=
  ⟨0, 2, .frame (gpow 10), .premise 0, .premise 1, .base (.frame (gpow 10)), [.equality (.premise 3)]⟩

/-- The continuation retains its original observation frame and the contract's proved output. -/
def summaryEvidence : PathObservation.Certificate :=
  .summary summaryCertificate (.finish [.equality (.premise 4)])

#guard PathObservation.check raw #[summaryContract] [summaryGoal] 1 (.frame 1) summaryFacts summaryEvidence
#guard !PathObservation.check raw #[] [summaryGoal] 1 (.frame 1) summaryFacts summaryEvidence
#guard !PathObservation.check raw #[summaryContract] [summaryGoal] 0 (.frame 1) summaryFacts summaryEvidence
#guard !PathObservation.check raw #[summaryContract] [summaryGoal] 1 (.frame 1) (summaryFacts.take 3) summaryEvidence
#guard !PathObservation.check raw #[summaryContract] [summaryGoal] 1 (.frame 1) summaryFacts
  (.summary {summaryCertificate with resume := 3} (.finish [.equality (.premise 4)]))
#guard !PathObservation.check raw #[summaryContract] [summaryGoal] 1 (.frame 1) summaryFacts
  (.summary {summaryCertificate with caller := .frame (gpow 11)} (.finish [.equality (.premise 4)]))
#guard !PathObservation.check raw #[summaryContract] [summaryGoal] 1 (.frame 1) summaryFacts
  (.summary {summaryCertificate with callerBase := .base (.frame (gpow 11))} (.finish [.equality (.premise 4)]))
#guard !PathObservation.check raw #[summaryContract] [summaryGoal] 1 (.frame 1) summaryFacts
  (.summary {summaryCertificate with assumptions := []} (.finish [.equality (.premise 4)]))
#guard !PathObservation.check raw #[{summaryContract with equations := [⟨.local (gpow 2), .constant 0⟩]}]
  [summaryGoal] 1 (.frame 1) summaryFacts summaryEvidence
#guard !PathObservation.check raw #[{summaryContract with postconditions := []}]
  [summaryGoal] 1 (.frame 1) summaryFacts summaryEvidence
#guard (PathObservationSynthesis.candidate (PathObservationSynthesis.context raw #[summaryContract])
  [summaryGoal] 1 summaryFacts).isSome

#guard PathObservation.check raw #[summaryContract] [summaryGoal] 1 (.frame 1) summaryFacts
  (.summary {summaryCertificate with callerBase := .read 1 (.left (.premise 2))} (.finish [.equality (.premise 4)]))
#guard !PathObservation.check raw #[summaryContract] [summaryGoal] 1 (.frame 1) summaryFacts
  (.summary {summaryCertificate with callerBase := .read g (.left (.premise 2))} (.finish [.equality (.premise 4)]))
#guard !PathObservation.check raw #[summaryContract] [summaryGoal] 1 (.frame 1) summaryFacts
  (.summary {summaryCertificate with callerBase := .read 1 (.left (.premise 0))} (.finish [.equality (.premise 4)]))

/-- Switching finite branches rebuilds any cached equations whose exact ordered prefix differs. -/
def branchCacheEvidence : Bool := Id.run do
  let left : List Equation := [⟨.local (gpow 2), .constant 7⟩]
  let right : List Equation := [⟨.local (gpow 2), .constant 8⟩]
  let search : StateM PathObservationSynthesis.Indexed.SearchCache Bool := do
    let _ ← PathObservationSynthesis.Indexed.getIndex left
    let index ← PathObservationSynthesis.Indexed.getIndex right
    return (Derive.equalityIndexed right index (.local (gpow 2)) (.constant 8)).any
        (checkTermEq right (.local (gpow 2)) (.constant 8)) &&
      (Derive.equalityIndexed right index (.local (gpow 2)) (.constant 7)).isNone
  return (search.run ⟨none⟩).1

#guard branchCacheEvidence

end LeanVmSecurityTests.GuestPathObservation
