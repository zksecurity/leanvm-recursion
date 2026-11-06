/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Statement

/-! Claim-list commitments and their adversary-dependent Keccak collision reduction.
Uniqueness concerns canonical sorted lists: permutations have the same commitment by design. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

@[expose] public section
namespace LeanVmSecurity.Application

open LeanVmSecurity.Recursion OracleComp
open scoped ENNReal

/-- The unique serialization order to which claim-list binding applies. -/
def CanonicalClaims (claims : List SignatureClaim) : Prop := claims = sortedClaims claims

/-- A collision consists of distinct byte strings with the same actual Keccak-256 digest. -/
def KeccakCollision (pair : ByteArray × ByteArray) : Prop :=
  pair.1 ≠ pair.2 ∧ Commit.hash pair.1 = Commit.hash pair.2

/-- Keccak-256 collision resistance at the explicit adversary and coin carrier in the bound. -/
def KeccakCollisionResistant {Coins : Type} [SampleableType Coins]
    (ε : (Coins → ByteArray × ByteArray) → ℝ≥0∞) : Prop :=
  ∀ A, Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[KeccakCollision (A c)] ≤ ε A

/-- Different sorted claim lists opening the same digest are a claim-list binding failure. -/
def ClaimListBindingFailure (pair : List SignatureClaim × List SignatureClaim) : Prop :=
  CanonicalClaims pair.1 ∧ CanonicalClaims pair.2 ∧ pair.1 ≠ pair.2 ∧
    claimListDigest pair.1 = claimListDigest pair.2

/-- The collision adversary serializes both purported list openings on the same coins. -/
def claimListCollisionAdversary {Coins : Type}
    (A : Coins → List SignatureClaim × List SignatureClaim) (c : Coins) : ByteArray × ByteArray :=
  (claimListBytes (A c).1, claimListBytes (A c).2)

/-- Each claim occupies exactly one 64-byte block. -/
theorem signatureClaim_bytes_length (claim : SignatureClaim) : claim.bytes.length = 64 := by
  simp only [SignatureClaim.bytes, List.length_append, Vector.length_toList]

/-- The two fixed-width digest fields uniquely determine a claim. -/
theorem signatureClaim_bytes_injective : Function.Injective SignatureClaim.bytes := by
  intro left right same
  obtain ⟨key, message⟩ := List.append_inj same (by
    simp only [Vector.length_toList])
  cases left
  cases right
  cases Vector.toList_inj.mp key
  cases Vector.toList_inj.mp message
  rfl

/-- Fixed-width framing preserves every claim and its multiplicity. -/
theorem signatureClaims_bytes_injective :
    Function.Injective (List.flatMap SignatureClaim.bytes) := by
  intro left
  induction left with
  | nil =>
      intro right same
      cases right with
      | nil => rfl
      | cons claim rest =>
          have lengths := congrArg List.length same
          simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil,
            List.length_append, signatureClaim_bytes_length] at lengths
          omega
  | cons claim rest ih =>
      intro right same
      cases right with
      | nil =>
          have lengths := congrArg List.length same
          simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil,
            List.length_append, signatureClaim_bytes_length] at lengths
          omega
      | cons next tail =>
          obtain ⟨head, tailEq⟩ := List.append_inj same (by
            rw [signatureClaim_bytes_length, signatureClaim_bytes_length])
          exact congrArg₂ List.cons (signatureClaim_bytes_injective head) (ih tailEq)

/-- Fixed 64-byte framing makes the serialization injective on canonical sorted lists. -/
theorem claimListBytes_injective (left right : List SignatureClaim)
    (leftCanonical : CanonicalClaims left) (rightCanonical : CanonicalClaims right)
    (same : claimListBytes left = claimListBytes right) : left = right := by
  apply signatureClaims_bytes_injective
  have serialized := congrArg (fun bytes : ByteArray => bytes.data.toList) same
  change (sortedClaims left).flatMap SignatureClaim.bytes =
    (sortedClaims right).flatMap SignatureClaim.bytes at serialized
  change left = sortedClaims left at leftCanonical
  change right = sortedClaims right at rightCanonical
  rwa [← leftCanonical, ← rightCanonical] at serialized

/-- Two different canonical lists with the same digest give a concrete Keccak-256 collision. -/
theorem claimList_collision (pair : List SignatureClaim × List SignatureClaim)
    (bad : ClaimListBindingFailure pair) :
    KeccakCollision (claimListBytes pair.1, claimListBytes pair.2) := by
  exact ⟨fun same => bad.2.2.1 (claimListBytes_injective _ _ bad.1 bad.2.1 same),
    bad.2.2.2⟩

/-- Except with the derived adversary's collision bound, a digest has a unique sorted opening. -/
theorem claimList_unique {Coins : Type} [SampleableType Coins]
    (A : Coins → List SignatureClaim × List SignatureClaim)
    (ε : (Coins → ByteArray × ByteArray) → ℝ≥0∞)
    (resistant : KeccakCollisionResistant ε) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[ClaimListBindingFailure (A c)] ≤
      ε (claimListCollisionAdversary A) := by
  refine (prEvent_mono ($ᵗ Coins : ProbComp Coins) _ _ ?_).trans
    (resistant (claimListCollisionAdversary A))
  intro c bad
  exact claimList_collision (A c) bad

/-- Two canonical statements at the same root bytes disagree about a published scheme list. -/
def RootListBindingFailure (setup : Setup) (pair : Statement setup × Statement setup) : Prop :=
  pair.1.Canonical ∧ pair.2.Canonical ∧
    (pair.1.xmss ≠ pair.2.xmss ∨ pair.1.sphincs ≠ pair.2.sphincs) ∧
    pair.1.digest = pair.2.digest

/-- Open a failed root binding at the outer statement hash, or at the differing inner list hash. -/
def rootListCollisionAdversary (setup : Setup) {Coins : Type}
    (A : Coins → Statement setup × Statement setup) (c : Coins) : ByteArray × ByteArray :=
  let pair := A c
  if claimListDigest pair.1.xmss = claimListDigest pair.2.xmss ∧ pair.1.xmss ≠ pair.2.xmss then
    (claimListBytes pair.1.xmss, claimListBytes pair.2.xmss)
  else if claimListDigest pair.1.sphincs = claimListDigest pair.2.sphincs ∧
      pair.1.sphincs ≠ pair.2.sphincs then
    (claimListBytes pair.1.sphincs, claimListBytes pair.2.sphincs)
  else (pair.1.preimage, pair.2.preimage)

/-- Equal production preimages have equal digests in each fixed-width claim-list field. -/
theorem statement_preimage_claimDigests {setup : Setup} (left right : Statement setup)
    (same : left.preimage = right.preimage) :
    claimListDigest left.xmss = claimListDigest right.xmss ∧
      claimListDigest left.sphincs = claimListDigest right.sphincs := by
  have bytes := congrArg (fun input : ByteArray => input.data.toList) same
  simp only [Statement.preimage, ByteArray.data_append, Array.toList_append,
    Vector.toList_toArray] at bytes
  have header := (List.append_inj bytes (by
    simp only [List.length_append, Vector.length_toList])).1
  have lists := (List.append_inj header (by
    simp only [List.length_append, Vector.length_toList])).1
  obtain ⟨first, sphincs⟩ := List.append_inj lists (by
    simp only [List.length_append, Vector.length_toList])
  have xmss := (List.append_inj first (by simp only [Vector.length_toList])).2
  exact ⟨Vector.toList_inj.mp xmss, Vector.toList_inj.mp sphincs⟩

/-- The outer public-input hash and both inner list hashes bind the root's canonical claim lists. -/
theorem root_claimLists_unique (setup : Setup) {Coins : Type} [SampleableType Coins]
    (A : Coins → Statement setup × Statement setup)
    (ε : (Coins → ByteArray × ByteArray) → ℝ≥0∞)
    (resistant : KeccakCollisionResistant ε) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[RootListBindingFailure setup (A c)] ≤
      ε (rootListCollisionAdversary setup A) := by
  refine (prEvent_mono ($ᵗ Coins : ProbComp Coins) _ _ ?_).trans
    (resistant (rootListCollisionAdversary setup A))
  intro c bad
  obtain ⟨⟨leftXmss, leftSphincs⟩, ⟨rightXmss, rightSphincs⟩, different, digestEq⟩ := bad
  dsimp only [rootListCollisionAdversary]
  split_ifs with xmss sphincs
  · exact claimList_collision ((A c).1.xmss, (A c).2.xmss)
      ⟨leftXmss, rightXmss, xmss.2, xmss.1⟩
  · exact claimList_collision ((A c).1.sphincs, (A c).2.sphincs)
      ⟨leftSphincs, rightSphincs, sphincs.2, sphincs.1⟩
  · refine ⟨?_, digestEq⟩
    intro same
    obtain ⟨sameXmss, sameSphincs⟩ := statement_preimage_claimDigests _ _ same
    rcases different with different | different
    · exact xmss ⟨sameXmss, different⟩
    · exact sphincs ⟨sameSphincs, different⟩

end LeanVmSecurity.Application
