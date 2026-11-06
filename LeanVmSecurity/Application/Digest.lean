/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Statement

/-! Claim-list commitments and their adversary-dependent Keccak collision reduction.
Uniqueness concerns canonical sorted lists: permutations have the same commitment by design. -/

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

/-- Fixed 64-byte framing makes the serialization injective on canonical sorted lists. -/
theorem claimListBytes_injective (left right : List SignatureClaim)
    (leftCanonical : CanonicalClaims left) (rightCanonical : CanonicalClaims right)
    (same : claimListBytes left = claimListBytes right) : left = right := by
  sorry

/-- Two different canonical lists with the same digest give a concrete Keccak-256 collision. -/
theorem claimList_collision (pair : List SignatureClaim × List SignatureClaim)
    (bad : ClaimListBindingFailure pair) :
    KeccakCollision (claimListBytes pair.1, claimListBytes pair.2) := by
  sorry

/-- Except with the derived adversary's collision bound, a digest has a unique sorted opening. -/
theorem claimList_unique {Coins : Type} [SampleableType Coins]
    (A : Coins → List SignatureClaim × List SignatureClaim)
    (ε : (Coins → ByteArray × ByteArray) → ℝ≥0∞)
    (resistant : KeccakCollisionResistant ε) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[ClaimListBindingFailure (A c)] ≤
      ε (claimListCollisionAdversary A) := by
  sorry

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

/-- The outer public-input hash and both inner list hashes bind the root's canonical claim lists. -/
theorem root_claimLists_unique (setup : Setup) {Coins : Type} [SampleableType Coins]
    (A : Coins → Statement setup × Statement setup)
    (ε : (Coins → ByteArray × ByteArray) → ℝ≥0∞)
    (resistant : KeccakCollisionResistant ε) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[RootListBindingFailure setup (A c)] ≤
      ε (rootListCollisionAdversary setup A) := by
  sorry

end LeanVmSecurity.Application
