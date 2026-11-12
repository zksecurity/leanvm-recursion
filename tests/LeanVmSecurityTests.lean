/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity
public import LeanVmSecurityTests.Arithmetization
public import LeanVmSecurityTests.Transcript
public import LeanVmSecurityTests.Instance
public import LeanVmSecurityTests.Bus
public import LeanVmSecurityTests.WhirAlignment
public import LeanVmSecurityTests.GkrAlignment
public import LeanVmSecurityTests.Axioms
public import LeanVmSecurityTests.Wire
public import LeanVmSecurityTests.Signatures
public import LeanVmSecurityTests.Pcs
public import LeanVmSecurityTests.Recovery

public import LeanVmSecurityTests.Witness
public import LeanVmSecurityTests.FastWitness
public import LeanVmSecurityTests.KeccakProver
public import LeanVmSecurityTests.Completeness
public import LeanVmSecurityTests.FastVerifier
public import LeanVmSecurityTests.Aggregation
public import LeanVmSecurityTests.LayoutRecursion
public import LeanVmSecurityTests.GuestTranslation
public import LeanVmSecurityTests.GuestDsl
public import LeanVmSecurityTests.GuestCompiler
public import LeanVmSecurityTests.GuestExponentRange
public import LeanVmSecurityTests.GuestComputedParameters
public import LeanVmSecurityTests.GuestInlineContexts
public import LeanVmSecurityTests.GuestInequality
public import LeanVmSecurityTests.GuestFrameCheck
public import LeanVmSecurityTests.GuestAbi
public import LeanVmSecurityTests.GuestRange
public import LeanVmSecurityTests.GuestFrames
public import LeanVmSecurityTests.GuestCalls
public import LeanVmSecurityTests.GuestAllocation
public import LeanVmSecurityTests.GuestReaderGuards
public import LeanVmSecurityTests.GuestPowerSearch
public import LeanVmSecurityTests.GuestMembership
public import LeanVmSecurityTests.GuestSourceFlow
public import LeanVmSecurityTests.GuestSourceTrace
public import LeanVmSecurityTests.GuestContracts
public import LeanVmSecurityTests.GuestArguments
public import LeanVmSecurityTests.GuestZeroSums
public import LeanVmSecurityTests.GeneralExtraction
public import LeanVmSecurityTests.WitnessRandomOracle
meta import LeanVmSecurity

/-!
# VM boundary and Keccak regressions

The zero-state Keccak answer fixes the permutation's lane orientation. Both cell alignments,
ignored input halves, zero output padding, invalid reads, and the full stopping pair are checked
through the actual instruction and bounded-run checkers.
-/

namespace LeanVmSecurityTests

open LeanVmSecurity.Field LeanVmSecurity.Semantics

@[expose] public section

/-- The published Keccak-f[1600] zero-state answer, in `x + 5*y` order. -/
def zeroAnswer : Vector UInt64 25 := #v[
  0xF1258F7940E1DDE7, 0x84D5CCF933C0478A, 0xD598261EA65AA9EE, 0xBD1547306F80494D,
  0x8B284E056253D057, 0xFF97A42D7F8E6FD4, 0x90FEE5A0A44647C4, 0x8C5BDA0CD6192E76,
  0xAD30A6F71B19059C, 0x30935AB7D08FFC64, 0xEB5AA93F2317D635, 0xA9A6E6260D712103,
  0x81A57C16DBCF555F, 0x43B831CD0347C826, 0x01F22F1A11A5569F, 0x05E5635A21D9AE61,
  0x64BEFEF28CC970F2, 0x613670957BC46611, 0xB87C5A554FD00ECB, 0x8C3EE88A1CCF32C8,
  0x940C7922AE3A2614, 0x1841F924A2C509E4, 0x16F53526E70465C2, 0x75F644E97F30A13B,
  0xEAF1FF7B5CECA249]

#guard (List.finRange 25).all fun i ↦ keccakState (fun _ ↦ 0) i = zeroAnswer[i]

/-- Distinct cell limbs expose the rate/capacity boundary and unused half-cell. -/
def markedCells (c : Fin 13) : E :=
  E.ofLimbs (K.ofBits (2 * c.val + 1)) (K.ofBits (2 * c.val + 2)) 0

#guard (List.finRange 25).map (cellsToState false markedCells) =
  ((List.range 17).map (fun i ↦ (i + 1).toUInt64) ++
    (List.range 8).map (fun i ↦ (i + 19).toUInt64))
#guard (List.finRange 25).map (cellsToState true markedCells) =
  (List.range 25).map (fun i ↦ (i + 2).toUInt64)
#guard ((stateBytes (fun _ ↦ 0x0807060504030201)).data.toList.take 8) = [1, 2, 3, 4, 5, 6, 7, 8]

/-- Canonical output cells for the zero-state answer in either alignment. -/
def answerCells (odd : Bool) : Fin 13 → E := stateToCells odd (fun i ↦ zeroAnswer[i])

/-- A zero state whose ignored half-cell is deliberately nonzero. -/
def paddedZero (odd : Bool) : Fin 13 → E := fun c ↦
  if odd then if c.val = 0 then E.ofLimbs 1 0 0 else 0
  else if c.val = 8 then E.ofLimbs 0 1 0 else 0

#guard (List.finRange 25).all fun i ↦ cellsToState false (paddedZero false) i = 0
#guard (List.finRange 25).all fun i ↦ cellsToState true (paddedZero true) i = 0
#guard KeccakCells false false (paddedZero false) (answerCells false)
#guard KeccakCells false true (paddedZero false) (answerCells true)
#guard KeccakCells true false (paddedZero true) (answerCells false)
#guard KeccakCells true true (paddedZero true) (answerCells true)
#guard ¬ KeccakCells false false (fun _ ↦ E.ofLimbs 0 0 1) (answerCells false)
#guard ¬ KeccakCells false false (fun _ ↦ 0)
  (fun c ↦ if c.val = 8 then E.ofLimbs (wordLane zeroAnswer[16]) 1 0 else answerCells false c)
#guard ¬ KeccakCells true true (fun _ ↦ 0)
  (fun c ↦ if c.val = 0 then E.ofLimbs 1 (wordLane zeroAnswer[0]) 0 else answerCells true c)

/-- A distinct value at each address, for checking independent and consecutive input groups. -/
def indexedImage : MemImage 4 := fun i ↦ E.ofLimbs (K.ofBits i.val) 0 0

#guard (readKeccakInputs (readImage (κ := 4) indexedImage []) 1
    ![gpow 3, gpow 1, gpow 0, gpow 2] (gpow 4) (gpow 8) (gpow 9)).map
      (fun cells ↦ (List.finRange 13).map cells) =
  some ([3, 1, 0, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12].map
    (fun i ↦ E.ofLimbs (K.ofBits i) 0 0))

/-- The zero-state permutation followed by a final program slot. -/
def keccakProgram : Program := ⟨1, by decide,
  ![.keccak (fun i ↦ gpow i) (gpow 4) (gpow 8) (gpow 9) (gpow 16) false false,
    .setConstant 1 0]⟩

/-- The zero-state instruction's fixed image, with the known output at cells 16 through 28. -/
def keccakImage : MemImage minLogMem := fun i ↦
  if h : 16 ≤ i.val ∧ i.val < 29 then answerCells false ⟨i.val - 16, by omega⟩ else 0

/-- The all-zero public input, fixing the first two cells. -/
def zeroInput : PublicInput := ⟨fun _ ↦ 0⟩

#guard checkTrace keccakProgram zeroInput ⟨minLogMem, keccakImage, 1⟩ (List.range 29)
#guard ¬ checkTrace keccakProgram zeroInput ⟨minLogMem, keccakImage, 2⟩ (List.range 29)
#guard executeWith (fun _ ↦ none) Regs.initial
  (.keccak (fun _ ↦ 1) 1 1 1 1 false false) = none

/-- A final-slot jump that restores `fp` from `g` to one, while keeping `pc` final. -/
def restoreFrame : Program := ⟨0, by decide, fun _ ↦ .jump 1 1 1⟩

#guard runToHalt (κ := 1) restoreFrame (fun _ : Fin 2 ↦ E.ofLimbs 1 0 0) [] 1 ⟨1, g⟩ = .ok 1
#guard runToHalt (κ := 1) restoreFrame (fun _ : Fin 2 ↦ E.ofLimbs 1 0 0) [] 0 ⟨1, g⟩ =
  .error .fuelExhausted
#guard runToHalt (κ := 0) restoreFrame (fun _ : Fin 1 ↦ 0) [] 0 ⟨1, 1⟩ = .ok 0

#guard addressIndex 4 [] 0 = none
#guard addressIndex 4 [] (gpow 15) = some ⟨15, by decide⟩
#guard addressIndex 4 [] (gpow 16) = none
#guard gpow 64 = K.ofBits 0x1b

end
end LeanVmSecurityTests

/--
info: 'LeanVmSecurity.Keccak.Gkr.soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanVmSecurity.Keccak.Gkr.soundness

/--
info: 'LeanVmSecurity.Keccak.Gkr.roundExtractor_proverPreserving' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanVmSecurity.Keccak.Gkr.roundExtractor_proverPreserving

/--
info: 'LeanVmSecurity.Keccak.Gkr.sumcheck_residual_certificate_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanVmSecurity.Keccak.Gkr.sumcheck_residual_certificate_bound

/--
info: 'LeanVmSecurity.Keccak.Gkr.prefix_product_local_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanVmSecurity.Keccak.Gkr.prefix_product_local_bound

/--
info: 'LeanVmSecurity.Keccak.Gkr.prefix_beta_local_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanVmSecurity.Keccak.Gkr.prefix_beta_local_bound

/--
info: 'LeanVmSecurity.Keccak.Gkr.prefix_initial_local_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanVmSecurity.Keccak.Gkr.prefix_initial_local_bound

/--
info: 'LeanVmSecurity.Keccak.Gkr.roundExtractor_locallyBounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanVmSecurity.Keccak.Gkr.roundExtractor_locallyBounded

/--
info: 'LeanVmSecurity.Keccak.Gkr.certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanVmSecurity.Keccak.Gkr.certificate

/--
info: 'LeanVmSecurity.Keccak.Gkr.prefix_pack_local_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanVmSecurity.Keccak.Gkr.prefix_pack_local_bound

/--
info: 'LeanVmSecurity.Keccak.Gkr.prefix_position_local_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanVmSecurity.Keccak.Gkr.prefix_position_local_bound

/--
info: 'LeanVmSecurity.Keccak.Gkr.prefix_word_local_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanVmSecurity.Keccak.Gkr.prefix_word_local_bound

/--
info: 'LeanVmSecurity.Keccak.Gkr.prefix_input_local_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanVmSecurity.Keccak.Gkr.prefix_input_local_bound

import LeanVmSecurityTests.GuestLoopEntry
public import LeanVmSecurityTests.MerkleTrace
public import LeanVmSecurityTests.WitnessHistory
public import LeanVmSecurityTests.OracleAuthentication

import LeanVmSecurityTests.GuestEqualitySearch

import LeanVmSecurityTests.GuestDuplex

import LeanVmSecurityTests.GuestOccurrenceData

import LeanVmSecurityTests.GuestFullDuplex

import LeanVmSecurityTests.GuestCongruenceSearch

import LeanVmSecurityTests.GuestDemand

import LeanVmSecurityTests.GuestHash64
import LeanVmSecurityTests.GuestCompileTime

import LeanVmSecurityTests.GuestCounterHash
import LeanVmSecurityTests.GuestHashShort
import LeanVmSecurityTests.GuestDivisionComplement
import LeanVmSecurityTests.GuestNonzeroCases
import LeanVmSecurityTests.GuestInitialized

import LeanVmSecurityTests.GuestGlobalInitialization

import LeanVmSecurityTests.GuestMatchDispatch
import LeanVmSecurityTests.GuestExponentBound
import LeanVmSecurityTests.GuestTargetBindings

import LeanVmSecurityTests.GuestReturnCopies

import LeanVmSecurityTests.GuestEmptySponge
import LeanVmSecurityTests.GuestImageFacts
import LeanVmSecurityTests.GuestWholeSponge
import LeanVmSecurityTests.GuestPreconditions
import LeanVmSecurityTests.GuestInvariantCases

import LeanVmSecurityTests.GuestInlineDispatch

import LeanVmSecurityTests.GuestGpowAssertion
import LeanVmSecurityTests.GuestLookahead

import LeanVmSecurityTests.GuestNativeArithmetic

import LeanVmSecurityTests.GuestLoopCases

import LeanVmSecurityTests.GuestCanonicalPostconditions

public import LeanVmSecurityTests.GuestHashTail

public import LeanVmSecurityTests.GuestChainedDispatch

public import LeanVmSecurityTests.GuestScalarMessage
import LeanVmSecurityTests.GuestInlineArguments

import LeanVmSecurityTests.GuestProgramValidation

import LeanVmSecurityTests.GuestRetrospective
import LeanVmSecurityTests.GuestPathObservation

import LeanVmSecurityTests.GuestByteBound

import LeanVmSecurityTests.GuestExecution

import LeanVmSecurityTests.GuestBoundedRead

import LeanVmSecurityTests.GuestReaderBindings

import LeanVmSecurityTests.GuestLayout

import LeanVmSecurityTests.GuestBoundary

import LeanVmSecurityTests.GuestCoverage

import LeanVmSecurityTests.GuestChannels

import LeanVmSecurityTests.GuestMetaPrefix

import LeanVmSecurityTests.GuestMetaAdvice

import LeanVmSecurityTests.GuestSeedAdvice

import LeanVmSecurityTests.GuestStatementHelper

import LeanVmSecurityTests.GuestChildRegion

import LeanVmSecurityTests.GuestChildSplit

import LeanVmSecurityTests.GuestMonoRegion

import LeanVmSecurityTests.GuestBranchStep

import LeanVmSecurityTests.GuestChildPath

import LeanVmSecurityTests.GuestChildSplitCall

import LeanVmSecurityTests.GuestMonoCall

import LeanVmSecurityTests.GuestChildTables

import LeanVmSecurityTests.GuestChildEncoding

import LeanVmSecurityTests.GuestAnyCall

import LeanVmSecurityTests.GuestAnyResidual

import LeanVmSecurityTests.GuestMonoResidual

import LeanVmSecurityTests.GuestChildDigestRegion

import LeanVmSecurityTests.GuestOpeningSize

import LeanVmSecurityTests.GuestSmallPower

import LeanVmSecurityTests.GuestPlacement

import LeanVmSecurityTests.GuestLogCeil

import LeanVmSecurityTests.GuestDigitShares

import LeanVmSecurityTests.GuestOpeningBounds

import LeanVmSecurityTests.GuestRankTableFacts

import LeanVmSecurityTests.GuestOpeningFacts
import LeanVmSecurityTests.GuestMainStatement

import LeanVmSecurityTests.GuestMainOutput

public import LeanVmSecurityTests.GuestPairPacking

public import LeanVmSecurityTests.GuestStatementPacking
public import LeanVmSecurityTests.GuestDeferredAdvice

public import LeanVmSecurityTests.GuestHashBytes

public import LeanVmSecurityTests.GuestStatementHash

public import LeanVmSecurityTests.GuestMainHash

public import LeanVmSecurityTests.GuestCarriedWords

public import LeanVmSecurityTests.GuestHashStream
public import LeanVmSecurityTests.GuestClaimWords
public import LeanVmSecurityTests.GuestClaimListLast

public import LeanVmSecurityTests.GuestZeroState
public import LeanVmSecurityTests.GuestListSplitSource
public import LeanVmSecurityTests.GuestClaimListEmpty
public import LeanVmSecurityTests.GuestClaimListHash

public import LeanVmSecurityTests.GuestClaimListTail
public import LeanVmSecurityTests.GuestClaimListSource

public import LeanVmSecurityTests.GuestMainClaims
public import LeanVmSecurityTests.GuestFsPacking

public import LeanVmSecurityTests.GuestDaPacking
public import LeanVmSecurityTests.GuestMainDa
