/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.OracleAuthentication
public import LeanVmSecurity.Compiled.FreshSnapshot
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-! Oracle authentication checks actual answers and charges duplicate verification reads. -/

set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false

@[expose] public section
namespace LeanVmSecurityTests.OracleAuthentication
open LeanVmSecurity LeanVmSecurity.Field LeanVmSecurity.Compiled
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs StateRestoration
open OracleComp OracleSpec Compiled.OracleAuthentication
attribute [local instance 3000] Protocol.RingSwitch.sampleableE Protocol.RingSwitch.sampleableK

/-- One raw leaf precedes a scalar challenge. -/
def toyProtocol : Interaction.Oracle.Protocol :=
  .oracleWith (Option (List K)) OracleInterface.instDefault (.public .receiver E fun _ => .done)

/-- The single leaf decodes directly to its optional raw payload. -/
def toyPresentation : Presentation toyProtocol :=
  .merkle ⟨0, 0, 0, fun word => word 0⟩ (.challenge id (fun _ => rfl) scalarDraw .done)

/-- An empty leaf is explicitly revealed; injected payloads are absent. -/
def emptyAuthentication : Commit.MixedAuthentication 0 where
  leaves := ⟨fun _ => some [], fun _ => .inl []⟩
  injections _ := ⟨fun _ => none, fun _ => .inl []⟩

/-- A fixed digest makes the toy oracle independent of Keccak computation. -/
def zeroDigest : Commit.Digest := Vector.replicate 32 0

/-- The toy oracle returns one fixed hash and an independent typed challenge value. -/
def table : (query : ByteArray ⊕ Unit) → (MerkleTrace.Spec (fun _ : Unit => Fin 8)).Range query
  | .inl _ => zeroDigest
  | .inr _ => (3 : Fin 8)

/-- The selected prefix binds its single commitment root before the scalar challenge. -/
def targetPrefix (root : Commit.Digest) : Prefix PUnit (compiledCoin Commit.Digest toyPresentation.coin) :=
  ⟨root, .inl PUnit.unit⟩

/-- The zero-height path reads its default digest and the revealed empty leaf. -/
theorem empty_inputs : rootInputs 0 emptyAuthentication = [Commit.leafBytes [], Commit.leafBytes []] := by
  simp [rootInputs, emptyAuthentication, MixedMerkleTree.Knowledge.extractionPathPositions,
    MixedMerkleTree.Knowledge.Position.ancestors, MixedMerkleTree.Knowledge.Position.parent]
  rfl

/-- Authentication is evaluated against the shared oracle's answer. -/
theorem actual_oracle_accepts :
    evalWithAnswerFn (QueryImpl.ofFn table)
      (checkPrefix toyPresentation (targetPrefix zeroDigest) (some [], PUnit.unit) (emptyAuthentication, PUnit.unit)) = true := by
  rw [checkPrefix_eq]
  change (Commit.rootMerkleAuthenticate (fun _ => zeroDigest) 0 zeroDigest emptyAuthentication && true && true) = true
  simp [Commit.rootMerkleAuthenticate, Commit.mixedMerkleAuthenticate, emptyAuthentication, MixedMerkleTree.Knowledge.MaskAuthentication.check,
    MixedMerkleTree.Knowledge.checkPositionPath, MixedMerkleTree.Knowledge.extractionPathPositions,
    MixedMerkleTree.Knowledge.Position.ancestors, MixedMerkleTree.Knowledge.Position.parent,
    MixedMerkleTree.Knowledge.Position.opShape,
    MixedMerkleTree.Knowledge.answer, MixedMerkleTree.Knowledge.opPayload]

/-- Changing the root rejects even though the payload and path are unchanged. -/
theorem wrong_root_rejected :
    evalWithAnswerFn (QueryImpl.ofFn table)
      (checkPrefix toyPresentation (targetPrefix (Vector.replicate 32 1)) (some [], PUnit.unit)
        (emptyAuthentication, PUnit.unit)) = false := by
  rw [checkPrefix_eq]
  change (Commit.rootMerkleAuthenticate (fun _ => zeroDigest) 0 (Vector.replicate 32 1) emptyAuthentication && true && true) = false
  simp [Commit.rootMerkleAuthenticate, Commit.mixedMerkleAuthenticate, emptyAuthentication, MixedMerkleTree.Knowledge.MaskAuthentication.check,
    MixedMerkleTree.Knowledge.checkPositionPath, MixedMerkleTree.Knowledge.extractionPathPositions,
    MixedMerkleTree.Knowledge.Position.ancestors, MixedMerkleTree.Knowledge.Position.parent,
    MixedMerkleTree.Knowledge.Position.opShape,
    MixedMerkleTree.Knowledge.answer, MixedMerkleTree.Knowledge.opPayload, zeroDigest]

/-- A decoded message differing from the authenticated raw leaf is rejected. -/
theorem wrong_decoded_word_rejected :
    evalWithAnswerFn (QueryImpl.ofFn table)
      (checkPrefix toyPresentation (targetPrefix zeroDigest) (some [0], PUnit.unit)
        (emptyAuthentication, PUnit.unit)) = false := by
  rw [checkPrefix_eq]
  change (Commit.rootMerkleAuthenticate (fun _ => zeroDigest) 0 zeroDigest emptyAuthentication && false && true) = false
  simp only [Bool.and_false, Bool.false_and]

/-- The default digest and the revealed empty leaf are two charged calls to the same raw coordinate. -/
theorem duplicate_verification_log :
    tableQueryLog
      (checkPrefix toyPresentation (targetPrefix zeroDigest) (some [], PUnit.unit) (emptyAuthentication, PUnit.unit)) table =
        [⟨.inl (Commit.leafBytes []), zeroDigest⟩, ⟨.inl (Commit.leafBytes []), zeroDigest⟩] := by
  simp only [checkPrefix, tableQueryLog_bind, tableQueryLog_pure, List.append_nil, readHashes_log]
  change (rootInputs 0 emptyAuthentication ++ []).map _ = _
  rw [empty_inputs]
  rfl

/-- Duplicate verification calls are paid in the query budget. -/
theorem verification_budget :
    IsTotalQueryBound
      (checkPrefix (Response := fun _ : Unit => Fin 8) toyPresentation (targetPrefix zeroDigest)
        (some [], PUnit.unit) (emptyAuthentication, PUnit.unit)) 2 := by
  have budget := checkPrefix_queryBound (Response := fun _ : Unit => Fin 8)
    toyPresentation (targetPrefix zeroDigest) (some [], PUnit.unit) (emptyAuthentication, PUnit.unit)
  change IsTotalQueryBound _ (rootInputs 0 emptyAuthentication ++ []).length at budget
  simpa only [empty_inputs, List.append_nil, List.length_cons, List.length_nil] using budget

/-- Duplicate verification reads are retained only once in the fresh collision trace. -/
theorem duplicate_fresh_log :
    ChallengeSnapshot.freshen
      (tableQueryLog (checkPrefix toyPresentation (targetPrefix zeroDigest) (some [], PUnit.unit)
        (emptyAuthentication, PUnit.unit)) table) [] = [⟨.inl (Commit.leafBytes []), zeroDigest⟩] := by
  rw [duplicate_verification_log]
  rfl

end LeanVmSecurityTests.OracleAuthentication

open Lean Elab Command in
run_cmd do
  for (name, _) in (← getEnv).constants.toList do
    if ["LeanVmSecurity.Compiled.OracleAuthentication.", "LeanVmSecurity.Compiled.ChallengeSnapshot.",
        "LeanVmSecurityTests.OracleAuthentication.", "LeanVmSecurity.Compiled.Presentation.authenticatePrefix",
        "LeanVmSecurity.Compiled.Presentation.authenticationInputs"].any (fun namespaceName => name.toString.startsWith namespaceName) then
      for axiomName in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
          throwError "Unapproved axiom {axiomName} in {name}"
