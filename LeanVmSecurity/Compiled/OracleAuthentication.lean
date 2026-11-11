/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.WitnessAuthentication
public import LeanVmSecurity.Compiled.WitnessRandomOracle
public import LeanVmSecurity.Compiled.MerkleTrace

/-! Exact root authentication with an explicit raw-byte hash and finite verification reads. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace LeanVmSecurity.Compiled.OracleAuthentication
open LeanVmSecurity.Field MixedMerkleTree.Knowledge
open OracleComp OracleSpec Interaction.Oracle.Security

/-- Verification reads every operation on every revealed leaf path, together with its default digest. -/
def rootInputs (height : ℕ) (auth : Commit.MixedAuthentication height) : List ByteArray :=
  Commit.leafBytes [] :: (List.finRange (2 ^ height)).flatMap fun index =>
    match auth.leaves.word index with
    | none => []
    | some _ => (extractionPathPositions 0 (fun _ => false) ⟨height, index.val, .leaf⟩).map
        (fun position => Commit.operationBytes (auth.leaves.operations position))

/-- Every hash operation needed by an authenticated revelation occurs in the verification input list. -/
theorem rootInputs_contains (height : ℕ) (auth : Commit.MixedAuthentication height)
    (index : Fin (2 ^ height)) (payload : List K) (known : auth.leaves.word index = some payload)
    (position : Position)
    (member : position ∈ extractionPathPositions 0 (fun _ => false) ⟨height, index.val, .leaf⟩) :
    Commit.operationBytes (auth.leaves.operations position) ∈ rootInputs height auth := by
  apply List.mem_cons_of_mem
  apply List.mem_flatMap.mpr
  refine ⟨index, List.mem_finRange _, ?_⟩
  rw [known]
  exact List.mem_map.mpr ⟨position, member, rfl⟩

/-- A root path depends only on its listed operation hashes and the fixed empty-payload hash. -/
theorem pathCheck_congr (hash other : ByteArray → Commit.Digest) (height : ℕ) (root : Commit.Digest)
    (operations : Position → Op (List K) Commit.Digest) (position : Position)
    (empty : hash (Commit.leafBytes []) = other (Commit.leafBytes []))
    (agree : ∀ p ∈ extractionPathPositions 0 (fun _ => false) position,
      hash (Commit.operationBytes (operations p)) = other (Commit.operationBytes (operations p))) :
    checkPositionPath (Commit.leafWith hash) (Commit.pairWith hash) [] height 0 (fun _ => false) [root]
      operations position =
    checkPositionPath (Commit.leafWith other) (Commit.pairWith other) [] height 0 (fun _ => false) [root]
      operations position := by
  unfold checkPositionPath
  apply congrArg (Bool.and _)
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro member
  simp only [Commit.answer_eq_hash_operationBytes, agree p member, empty]

/-- Root-only injection checks reject all revealed injections without consulting the hash. -/
theorem injectionCheck_congr (hash other : ByteArray → Commit.Digest) (height depth : ℕ)
    (root : Commit.Digest) (auth : InjectionMaskAuthentication (List K) Commit.Digest depth) :
    auth.check (Commit.leafWith hash) (Commit.pairWith hash) [] height 0 depth (fun _ => false) [root] =
    auth.check (Commit.leafWith other) (Commit.pairWith other) [] height 0 depth (fun _ => false) [root] := by
  unfold InjectionMaskAuthentication.check
  congr 1
  apply congrArg List.ofFn
  funext index
  cases auth.word index <;> simp only [Bool.false_eq_true, and_false, decide_false, Bool.false_and]

/-- The complete root checker depends only on the explicitly enumerated verification hash inputs. -/
theorem rootMerkleAuthenticate_congr (hash other : ByteArray → Commit.Digest) (height : ℕ)
    (root : Commit.Digest) (auth : Commit.MixedAuthentication height)
    (agree : ∀ input ∈ rootInputs height auth, hash input = other input) :
    Commit.rootMerkleAuthenticate hash height root auth = Commit.rootMerkleAuthenticate other height root auth := by
  unfold Commit.rootMerkleAuthenticate Commit.mixedMerkleAuthenticate
  apply congrArg₂ Bool.and
  · unfold MaskAuthentication.check
    congr 1
    apply congrArg List.ofFn
    funext index
    cases known : auth.leaves.word index with
    | none => rfl
    | some payload =>
        apply congrArg (fun checked => checked && decide (opPayload [] (auth.leaves.operations ⟨height, index.val, .leaf⟩) = payload))
        exact pathCheck_congr hash other height root auth.leaves.operations _
          (agree _ List.mem_cons_self)
          (fun p hp => agree _ (rootInputs_contains height auth index payload known p hp))
  · apply List.all_congr rfl
    intro depth
    exact injectionCheck_congr hash other height depth root (auth.injections depth)

end LeanVmSecurity.Compiled.OracleAuthentication

namespace LeanVmSecurity.Compiled
open LeanVmSecurity.Field MixedMerkleTree.Knowledge
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs StateRestoration
open OracleAuthentication

/-- Every raw hash input read by the root checkers in an authenticated strict prefix. -/
def Presentation.authenticationInputs : {original : Protocol} → (presentation : Presentation original) →
    (pre : Prefix PUnit (compiledCoin Commit.Digest presentation.coin)) →
    presentation.PrefixAuthentication pre → List ByteArray
  | _, .refine wire _, pre, auth => wire.authenticationInputs pre auth
  | _, .done, pre, _ => nomatch pre
  | _, @Presentation.sender _ _ _ _ next, pre, auth => (next pre.1).authenticationInputs pre.2 auth
  | _, @Presentation.reveal _ _ _ _ _ next, pre, auth => next.authenticationInputs pre.2 auth
  | _, @Presentation.merkle _ _ _ _ layout next, pre, auth =>
      rootInputs layout.height auth.1 ++ next.authenticationInputs pre.2 auth.2
  | _, @Presentation.announce _ _ _ _ _ next, pre, auth => (next pre.1).authenticationInputs pre.2 auth
  | _, .grind _ next, pre, auth => next.authenticationInputs pre.2 auth
  | _, @Presentation.challenge _ _ _ _ _ _ _ _ next, pre, auth => match pre with
      | .inl _ => []
      | .inr ⟨_, pre⟩ => next.authenticationInputs pre auth

/-- Agreement on the finite verification read set preserves the exact prefix authentication result. -/
theorem Presentation.authenticatePrefix_congr {original : Protocol} (presentation : Presentation original)
    (pre : Prefix PUnit (compiledCoin Commit.Digest presentation.coin))
    (words : PrefixMessages presentation.coin pre) (auth : presentation.PrefixAuthentication pre)
    (hash other : ByteArray → Commit.Digest)
    (agree : ∀ input ∈ presentation.authenticationInputs pre auth, hash input = other input) :
    presentation.authenticatePrefix hash pre words auth =
      presentation.authenticatePrefix other pre words auth := by
  induction presentation with
  | refine wire projection ih => exact ih pre words auth agree
  | done => exact nomatch pre
  | sender encode next ih => exact ih pre.1 pre.2 words auth agree
  | reveal encode next ih => exact ih pre.2 words auth agree
  | merkle layout next ih =>
      apply congrArg₂ Bool.and
      · apply congrArg (fun b => b && _)
        exact rootMerkleAuthenticate_congr hash other layout.height pre.1 auth.1
          (fun input member => agree input (List.mem_append_left _ member))
      · exact ih pre.2 words.2 auth.2 (fun input member => agree input (List.mem_append_right _ member))
  | announce encode valid next ih => exact ih pre.1 pre.2 words auth agree
  | grind bits next ih => exact ih pre.2 words auth agree
  | challenge move shape draw next ih =>
      cases pre with
      | inl => rfl
      | inr pair => exact ih pair.2 words.2 auth agree

end LeanVmSecurity.Compiled

namespace LeanVmSecurity.Compiled.OracleAuthentication
open LeanVmSecurity.Field
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs StateRestoration
open OracleComp OracleSpec

set_option smartUnfolding true

/-- Read only raw-byte hash coordinates while preserving the joint oracle's typed challenge namespace. -/
def readHashes {Key : Type} {Response : Key → Type} (fallback : ByteArray → Commit.Digest) :
    List ByteArray → OracleComp (MerkleTrace.Spec Response) (ByteArray → Commit.Digest)
  | [] => pure fallback
  | input :: rest => do
      let value ← liftM ((MerkleTrace.Spec Response).query (.inl input))
      readHashes (Function.update fallback input value) rest

/-- Deterministic joint-oracle hash reads agree with the ordinary finite table-read operation. -/
theorem readHashes_eval {Key : Type} {Response : Key → Type}
    (fallback : ByteArray → Commit.Digest) (inputs : List ByteArray)
    (table : (query : ByteArray ⊕ Key) → (MerkleTrace.Spec Response).Range query) :
    evalWithAnswerFn (QueryImpl.ofFn table) (readHashes fallback inputs) =
      evalWithAnswerFn (QueryImpl.ofFn (fun input => table (.inl input)))
        (WitnessRandomOracle.readTable fallback inputs) := by
  induction inputs generalizing fallback with
  | nil => rfl
  | cons input rest ih =>
      simp only [readHashes, WitnessRandomOracle.readTable, evalWithAnswerFn_bind,
        evalWithAnswerFn_liftM_query, QueryImpl.ofFn_apply, ih]

/-- All requested hashes are recovered from the shared oracle exactly. -/
theorem readHashes_agrees {Key : Type} {Response : Key → Type}
    (fallback : ByteArray → Commit.Digest) (inputs : List ByteArray)
    (table : (query : ByteArray ⊕ Key) → (MerkleTrace.Spec Response).Range query) :
    ∀ input ∈ inputs, evalWithAnswerFn (QueryImpl.ofFn table) (readHashes fallback inputs) input = table (.inl input) := by
  rw [readHashes_eval]
  exact WitnessRandomOracle.readTable_agrees fallback (fun input => table (.inl input)) inputs

/-- The verification log contains exactly the requested raw-byte coordinates and their actual answers. -/
theorem readHashes_log {Key : Type} {Response : Key → Type}
    (fallback : ByteArray → Commit.Digest) (inputs : List ByteArray)
    (table : (query : ByteArray ⊕ Key) → (MerkleTrace.Spec Response).Range query) :
    tableQueryLog (readHashes fallback inputs) table = inputs.map (fun input => ⟨.inl input, table (.inl input)⟩) := by
  induction inputs generalizing fallback with
  | nil => rfl
  | cons input rest ih => simp only [readHashes, tableQueryLog_query_bind, ih, List.map_cons]

/-- Explicit hash reads use exactly their list-length query budget. -/
theorem readHashes_queryBound {Key : Type} {Response : Key → Type}
    (fallback : ByteArray → Commit.Digest) (inputs : List ByteArray) :
    IsTotalQueryBound (readHashes (Response := Response) fallback inputs) inputs.length := by
  induction inputs generalizing fallback with
  | nil => trivial
  | cons input rest ih =>
      exact isTotalQueryBound_query_bind_iff.mpr ⟨by simp only [List.length_cons]; omega,
        fun _ => by simpa only [List.length_cons, Nat.add_sub_cancel] using ih _⟩

/-- The prefix verifier obtains every checked commitment hash from the joint cached oracle. -/
def checkPrefix {Key : Type} {Response : Key → Type} {original : Protocol}
    (presentation : Presentation original)
    (pre : Prefix PUnit (compiledCoin Commit.Digest presentation.coin))
    (words : PrefixMessages presentation.coin pre) (auth : presentation.PrefixAuthentication pre) :
    OracleComp (MerkleTrace.Spec Response) Bool := do
  let hashes ← readHashes (fun _ => Vector.replicate 32 0) (presentation.authenticationInputs pre auth)
  return presentation.authenticatePrefix hashes pre words auth

/-- Replaying the executable oracle verifier is the exact hash-parameterized authentication. -/
theorem checkPrefix_eq {Key : Type} {Response : Key → Type} {original : Protocol}
    (presentation : Presentation original)
    (pre : Prefix PUnit (compiledCoin Commit.Digest presentation.coin))
    (words : PrefixMessages presentation.coin pre) (auth : presentation.PrefixAuthentication pre)
    (table : (query : ByteArray ⊕ Key) → (MerkleTrace.Spec Response).Range query) :
    evalWithAnswerFn (QueryImpl.ofFn table) (checkPrefix presentation pre words auth) =
      presentation.authenticatePrefix (fun input => table (.inl input)) pre words auth := by
  simp only [checkPrefix, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  exact presentation.authenticatePrefix_congr pre words auth _ _
    (readHashes_agrees _ _ table)

/-- Every declared verification input appears in the actual deterministic execution log. -/
theorem checkPrefix_queried {Key : Type} {Response : Key → Type} {original : Protocol}
    (presentation : Presentation original)
    (pre : Prefix PUnit (compiledCoin Commit.Digest presentation.coin))
    (words : PrefixMessages presentation.coin pre) (auth : presentation.PrefixAuthentication pre)
    (table : (query : ByteArray ⊕ Key) → (MerkleTrace.Spec Response).Range query)
    (input : ByteArray) (member : input ∈ presentation.authenticationInputs pre auth) :
    ⟨.inl input, table (.inl input)⟩ ∈ tableQueryLog (checkPrefix presentation pre words auth) table := by
  simp only [checkPrefix, tableQueryLog_bind, tableQueryLog_pure, List.append_nil, readHashes_log]
  exact List.mem_map.mpr ⟨input, member, rfl⟩

/-- Authentication's query cost is explicitly charged to its finite input list. -/
theorem checkPrefix_queryBound {Key : Type} {Response : Key → Type} {original : Protocol}
    (presentation : Presentation original)
    (pre : Prefix PUnit (compiledCoin Commit.Digest presentation.coin))
    (words : PrefixMessages presentation.coin pre) (auth : presentation.PrefixAuthentication pre) :
    IsTotalQueryBound (checkPrefix (Response := Response) presentation pre words auth)
      (presentation.authenticationInputs pre auth).length := by
  simpa only [checkPrefix, Nat.add_zero] using isTotalQueryBound_bind
    (readHashes_queryBound (Response := Response) (fun _ => Vector.replicate 32 0)
      (presentation.authenticationInputs pre auth)) (n₂ := 0) (fun _ => by trivial)

end LeanVmSecurity.Compiled.OracleAuthentication
