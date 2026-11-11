/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Transport
public import Mathlib.Data.List.OfFn

/-! Canonical decoded digest cells retain the exact ordered bytes used in statement hashing. -/

set_option autoImplicit false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A successfully decoded canonical cell contributes exactly sixteen bytes. -/
theorem cellBytes_size (cell : E) (bytes : ByteArray) (encoded : cellBytes cell = .ok bytes) :
    bytes.size = 16 := by
  unfold cellBytes at encoded
  split at encoded
  · cases encoded
    simp only [Commit.leafBytes, ByteArray.size, List.size_toArray, List.flatMap_cons,
      List.flatMap_nil, List.length_append, Commit.wordBytes_length, List.length_nil]
  · cases encoded

/-- A complete thirty-two-byte digest view retains every original byte without truncation. -/
theorem digestView_bytes (bytes : ByteArray) (width : bytes.size = 32) :
    (Vector.ofFn (fun i : Fin 32 => bytes[i.val]!) : Commit.Digest).toArray = bytes.data := by
  change bytes.data.size = 32 at width
  apply Array.ext
  · simpa only [Vector.size_toArray] using width.symm
  · intro i left right
    simp only [Vector.getElem_toArray, Vector.getElem_ofFn]
    exact getElem!_pos bytes i (by simpa only [ByteArray.size] using right)

/-- The two canonical cells decoded as an IV serialize to that exact IV's bytes in the same order. -/
theorem cellsDigest_pair_bytes (first second : E) (digest : Commit.Digest)
    (decoded : cellsDigest #[first, second] 0 = .ok digest) :
    (do return (← cellBytes first) ++ (← cellBytes second) : Except String ByteArray) =
      .ok ⟨digest.toArray⟩ := by
  change (cellBytes first >>= fun left => cellBytes second >>= fun right =>
    Except.ok (Vector.ofFn (fun i : Fin 32 => (left ++ right)[i.val]!))) = .ok digest at decoded
  cases a : cellBytes first with
  | error message => simp [a] at decoded
  | ok left =>
    cases b : cellBytes second with
    | error message => simp [a, b] at decoded
    | ok right =>
      rw [a, b] at decoded
      change Except.ok (Vector.ofFn (fun i : Fin 32 => (left ++ right)[i.val]!)) = Except.ok digest at decoded
      have same := Except.ok.inj decoded
      cases same
      change Except.ok (left ++ right) = Except.ok _
      apply congrArg Except.ok
      apply ByteArray.ext
      exact (digestView_bytes (left ++ right) (by
        rw [ByteArray.size_append, cellBytes_size first left a, cellBytes_size second right b])).symm

/-- Decoding the complete two-cell seed certifies its exact original byte serialization. -/
theorem cellsDigest_seed_bytes (seed : Array E) (digest : Commit.Digest)
    (width : seed.size = 2) (decoded : cellsDigest seed 0 = .ok digest) :
    (seed.toList.foldlM (fun bytes cell => do return bytes ++ (← cellBytes cell))
      ByteArray.empty : Except String ByteArray) = .ok ⟨digest.toArray⟩ := by
  have length : seed.toList.length = 2 := by simpa only [Array.length_toList] using width
  obtain ⟨first, second, same⟩ := List.length_eq_two.mp length
  have array : seed = #[first, second] := by
    simpa only [Array.toArray_toList] using congrArg List.toArray same
  subst seed
  simpa [List.foldlM_cons, List.foldlM_nil, ByteArray.empty_append] using
    cellsDigest_pair_bytes first second digest decoded

/-- Word serialization recovers the exact eight source bytes selected by the decoder. -/
theorem wordBytes_readWord (bytes : ByteArray) (offset : Nat) :
    Commit.wordBytes (wordLane (Commit.readWord bytes offset)) =
      List.ofFn (fun i : Fin 8 => bytes[offset + i.val]!) := by
  apply List.ext_getElem
  · simp only [Commit.wordBytes_length, List.length_ofFn]
  · intro i left right
    simp only [List.length_ofFn] at right
    simp only [Commit.wordBytes, List.getElem_map, List.getElem_range, List.getElem_ofFn,
      laneWord_wordLane]
    exact Commit.readWord_byte bytes offset ⟨i, right⟩

/-- Four decoded digest words restore the complete digest in its original byte order. -/
theorem digestWords_bytes (digest : Commit.Digest) :
    Commit.leafBytes (List.ofFn (fun i : Fin 4 =>
      wordLane (Commit.readWord ⟨digest.toArray⟩ (8 * i.val)))) = ⟨digest.toArray⟩ := by
  apply ByteArray.ext
  change (List.flatMap Commit.wordBytes (List.ofFn _)).toArray = digest.toArray
  have restored : List.flatMap Commit.wordBytes (List.ofFn (fun i : Fin 4 =>
      wordLane (Commit.readWord ⟨digest.toArray⟩ (8 * i.val)))) = digest.toList := by
    rw [List.flatMap_def, List.map_ofFn]
    simp only [Function.comp_def, wordBytes_readWord]
    have view : List.ofFn (fun i : Fin 32 => (⟨digest.toArray⟩ : ByteArray)[i.val]!) = digest.toList := by
      apply List.ext_getElem
      · simp only [List.length_ofFn, Vector.length_toList]
      · intro i left right
        simp only [Vector.length_toList] at right
        simp only [List.getElem_ofFn, Vector.getElem_toList]
        exact getElem!_pos (⟨digest.toArray⟩ : ByteArray) i (by simpa only [ByteArray.size, Vector.size_toArray] using right)
    have split := List.ofFn_mul (m := 4) (n := 8)
      (fun i : Fin (4 * 8) => (⟨digest.toArray⟩ : ByteArray)[i.val]!)
    rw [view] at split
    simpa only [Nat.mul_comm] using split.symm
  rw [restored, Vector.toArray_toList]

/-- A canonical two-limb cell serializes its exact original limbs. -/
theorem cellBytes_ofLimbs (a b : K) :
    cellBytes (E.ofLimbs a b 0) = .ok (Commit.leafBytes [a, b]) := by
  simp [cellBytes, limb_ofLimbs]

/-- Concatenating serialized limb lists preserves their original byte order. -/
theorem leafBytes_append (first second : List K) :
    Commit.leafBytes (first ++ second) = Commit.leafBytes first ++ Commit.leafBytes second := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp only [Commit.leafBytes, List.flatMap_append, ByteArray.data_append,
    Array.toList_append, List.toList_toArray]

/-- The digest's canonical two-cell transport restores all thirty-two original bytes. -/
theorem digestScalars_bytes (digest : Commit.Digest) :
    ((Commit.digestScalars digest).foldlM
      (fun bytes cell => do return bytes ++ (← cellBytes cell)) ByteArray.empty : Except String ByteArray) =
      .ok ⟨digest.toArray⟩ := by
  simp only [Commit.digestScalars, List.foldlM_cons, List.foldlM_nil, cellBytes_ofLimbs]
  change Except.ok (Commit.leafBytes [_, _] ++ Commit.leafBytes [_, _]) = Except.ok _
  apply congrArg Except.ok
  rw [← leafBytes_append]
  exact digestWords_bytes digest

/-- Cell serialization retains an arbitrary byte prefix without inspecting or reordering it. -/
theorem cellBytes_foldlM_prefix (cells : List E) (initialBytes : ByteArray) :
    (cells.foldlM (fun bytes cell => do return bytes ++ (← cellBytes cell)) initialBytes : Except String ByteArray) =
      (cells.foldlM (fun bytes cell => do return bytes ++ (← cellBytes cell)) ByteArray.empty).map (initialBytes ++ ·) := by
  induction cells generalizing initialBytes with
  | nil =>
    change Except.ok initialBytes = Except.ok (initialBytes ++ ByteArray.empty)
    rw [ByteArray.append_empty]
  | cons cell cells ih =>
    cases encoded : cellBytes cell with
    | error message => simp [List.foldlM_cons, encoded, Except.map]
    | ok bytes =>
      simp only [List.foldlM_cons, encoded]
      change cells.foldlM _ (initialBytes ++ bytes) = Except.map _ (cells.foldlM _ bytes)
      rw [ih (initialBytes ++ bytes), ih bytes]
      generalize (cells.foldlM (fun bytes cell => do return bytes ++ (← cellBytes cell))
        ByteArray.empty : Except String ByteArray) = result
      cases result <;> simp only [Except.map, ByteArray.append_assoc]

/-- Canonical digest cells append their exact digest bytes to the existing statement header. -/
theorem digestScalars_bytes_prefix (digest : Commit.Digest) (initialBytes : ByteArray) :
    ((Commit.digestScalars digest).foldlM
      (fun bytes cell => do return bytes ++ (← cellBytes cell)) initialBytes : Except String ByteArray) =
      .ok (initialBytes ++ ⟨digest.toArray⟩) := by
  rw [cellBytes_foldlM_prefix, digestScalars_bytes]
  rfl

/-- The advised IV and three canonical digest pairs serialize in the statement's exact order. -/
theorem statementHeader_bytes (seed : List E) (iv xmss sphincs da : Commit.Digest)
    (encodedSeed : (seed.foldlM (fun bytes cell => do return bytes ++ (← cellBytes cell))
      ByteArray.empty : Except String ByteArray) = .ok ⟨iv.toArray⟩) :
    ((seed ++ Commit.digestScalars xmss ++ Commit.digestScalars sphincs ++ Commit.digestScalars da).foldlM
      (fun bytes cell => do return bytes ++ (← cellBytes cell)) ByteArray.empty : Except String ByteArray) =
      .ok ⟨iv.toArray ++ xmss.toArray ++ sphincs.toArray ++ da.toArray⟩ := by
  simp only [List.foldlM_append, encodedSeed, digestScalars_bytes_prefix]
  change Except.ok (((⟨iv.toArray⟩ : ByteArray) ++ ⟨xmss.toArray⟩) ++ ⟨sphincs.toArray⟩ ++ ⟨da.toArray⟩) = _
  apply congrArg Except.ok
  apply ByteArray.ext
  simp only [ByteArray.data_append]

/-- Canonical header cells and the carried claim produce the published statement's exact preimage. -/
theorem statementPreimage_bytes {setup : Setup} (statement : PublishedStatement setup) (seed : List E)
    (encodedSeed : (seed.foldlM (fun bytes cell => do return bytes ++ (← cellBytes cell))
      ByteArray.empty : Except String ByteArray) = .ok ⟨statement.iv.toArray⟩) :
    (do
      let header ← (seed ++ Commit.digestScalars (claimListDigest statement.xmss) ++
        Commit.digestScalars (claimListDigest statement.sphincs) ++ Commit.digestScalars statement.da).foldlM
          (fun bytes cell => do return bytes ++ (← cellBytes cell)) ByteArray.empty
      pure (header ++ Commit.leafBytes (Commit.extensionLeaf statement.carried.paddedWords)) : Except String ByteArray) =
      .ok statement.preimage := by
  rw [statementHeader_bytes seed statement.iv (claimListDigest statement.xmss)
    (claimListDigest statement.sphincs) statement.da encodedSeed]
  rfl

/-- Serializing the four decoded digest words restores the exact digest consumed by the wire reader. -/
theorem digestInput_bytes (digest : Commit.Digest) :
    Wire.publicInputBytes (digestInput digest) = ⟨digest.toArray⟩ := by
  change Commit.leafBytes (List.ofFn (fun i : Fin 4 =>
    wordLane (Commit.readWord ⟨digest.toArray⟩ (8 * i.val)))) = ⟨digest.toArray⟩
  exact digestWords_bytes digest

/-- The reader's total wire projection agrees with the statement's four-word digest projection. -/
theorem statementInput_digest (digest : Commit.Digest) :
    Wire.statementInput ⟨digest.toArray⟩ = digestInput digest := by
  apply Wire.statementInput_of_parse
  rw [← digestInput_bytes digest]
  exact Wire.parsePublicInput_bytes (digestInput digest)

/-- The reader's final hash comparison binds the decoded published statement to the actual execution input. -/
theorem statementInput_preimage {setup : Setup} (statement : PublishedStatement setup) :
    Wire.statementInput ⟨(Commit.hash statement.preimage).toArray⟩ = statement.publicInput :=
  statementInput_digest statement.digest

/-- The four canonical claim cells serialize the public key before the signed message. -/
theorem claimCells_bytes (claim : SignatureClaim) :
    (((Commit.digestScalars claim.publicKey ++ Commit.digestScalars claim.message).foldlM
      (fun bytes cell => do return bytes ++ (← cellBytes cell)) ByteArray.empty) : Except String ByteArray) =
      .ok ⟨claim.bytes.toArray⟩ := by
  simp only [List.foldlM_append, digestScalars_bytes_prefix]
  change Except.ok ((⟨claim.publicKey.toArray⟩ : ByteArray) ++ ⟨claim.message.toArray⟩) = _
  apply congrArg Except.ok
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp only [SignatureClaim.bytes, ByteArray.data_append, Array.toList_append,
    Vector.toList_toArray]

/-- Ordered claim occurrences retain their complete fixed-width bytes without sorting or merging. -/
theorem claimListCells_bytes (claims : List SignatureClaim) :
    (((claims.flatMap fun claim => Commit.digestScalars claim.publicKey ++
      Commit.digestScalars claim.message).foldlM
        (fun bytes cell => do return bytes ++ (← cellBytes cell)) ByteArray.empty) : Except String ByteArray) =
      .ok (claimListBytes claims) := by
  induction claims with
  | nil => rfl
  | cons claim claims ih =>
    rw [List.flatMap_cons, List.foldlM_append, claimCells_bytes]
    change (claims.flatMap _).foldlM _ (⟨claim.bytes.toArray⟩ : ByteArray) = _
    rw [cellBytes_foldlM_prefix, ih]
    apply congrArg Except.ok
    apply ByteArray.ext
    simp only [claimListBytes, List.flatMap_cons, List.append_toArray, ByteArray.data_append]

/-- The root input check hashes the decoded ordered statement using its original advised seed cells. -/
def checkStatementInput {setup : Setup} (input : PublicInput)
    (statement : PublishedStatement setup) (seed : List E) : Except String Unit := do
  let header := seed ++ Commit.digestScalars (claimListDigest statement.xmss) ++
    Commit.digestScalars (claimListDigest statement.sphincs) ++ Commit.digestScalars statement.da
  let headerBytes ← header.foldlM (fun bytes cell => do return bytes ++ (← cellBytes cell)) ByteArray.empty
  let preimage := headerBytes ++ Commit.leafBytes (Commit.extensionLeaf statement.carried.paddedWords)
  unless Wire.statementInput ⟨(Commit.hash preimage).toArray⟩ == input do
    throw "root statement/public-input hash"

/-- Acceptance of the exact root hash check binds the decoded statement to the actual input without injectivity. -/
theorem checkStatementInput_sound {setup : Setup} (input : PublicInput)
    (statement : PublishedStatement setup) (seed : List E)
    (encodedSeed : (seed.foldlM (fun bytes cell => do return bytes ++ (← cellBytes cell))
      ByteArray.empty : Except String ByteArray) = .ok ⟨statement.iv.toArray⟩)
    (checked : checkStatementInput input statement seed = .ok ()) : statement.publicInput = input := by
  have header := statementHeader_bytes seed statement.iv (claimListDigest statement.xmss)
    (claimListDigest statement.sphincs) statement.da encodedSeed
  unfold checkStatementInput at checked
  dsimp only at checked
  rw [header] at checked
  simp only [Except.bind_ok] at checked
  rw [← PublishedStatement.preimage] at checked
  rw [statementInput_preimage] at checked
  split at checked
  · rename_i same
    exact of_decide_eq_true same
  · cases checked

end LeanVmSecurity.Recursion.GuestReader
