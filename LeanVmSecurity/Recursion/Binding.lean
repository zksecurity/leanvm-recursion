/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Statement
public import LeanVmSecurity.Commit.Collision

/-! Binding of a published statement by its digest: equal digests give equal statements or
explicit Keccak collision bytes. -/

set_option autoImplicit false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
@[expose] public section
namespace LeanVmSecurity.Recursion
open LeanVmSecurity.Field Commit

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

/-- Fixed 64-byte framing preserves the exact order and multiplicity of arbitrary lists. -/
theorem claimListBytes_injective : Function.Injective claimListBytes := by
  intro left right same
  apply signatureClaims_bytes_injective
  exact congrArg (fun bytes : ByteArray => bytes.data.toList) same

/-- Full three-limb serialization determines every extension-field word. -/
theorem extensionLeaf_injective : Function.Injective Commit.extensionLeaf := by
  intro left
  induction left with
  | nil =>
    intro right same
    cases right with
    | nil => rfl
    | cons head tail => simp only [Commit.extensionLeaf, List.flatMap_cons,
        List.flatMap_nil, List.cons_append, List.nil_append, List.nil_eq, List.cons_ne_nil] at same
  | cons head tail ih =>
    intro right same
    cases right with
    | nil => simp only [Commit.extensionLeaf, List.flatMap_cons,
        List.flatMap_nil, List.cons_append, List.nil_append, List.cons_ne_nil] at same
    | cons next rest =>
      change [head.limb 0, head.limb 1, head.limb 2] ++ Commit.extensionLeaf tail =
        [next.limb 0, next.limb 1, next.limb 2] ++ Commit.extensionLeaf rest at same
      obtain ⟨limbs, remaining⟩ := List.append_inj same (by rfl)
      have word : head = next := by
        apply E.ext
        intro i
        simp only [List.cons.injEq, and_true] at limbs
        fin_cases i
        · exact limbs.1
        · exact limbs.2.1
        · exact limbs.2.2
      exact congrArg₂ List.cons word (ih remaining)

/-- Point/value serialization remains injective after the production even-scalar padding. -/
theorem Claim.paddedWords_injective {setup : Setup} :
    Function.Injective (Claim.paddedWords (setup := setup)) := by
  intro left right same
  have words := (List.append_inj same (by
    simp only [Claim.words, List.length_append, List.length_ofFn, List.length_cons, List.length_nil])).1
  obtain ⟨point, value⟩ := List.append_inj words (by simp only [List.length_ofFn])
  have pointEq : left.point = right.point := by
    funext i
    have coordinate := congrArg (fun xs : List E => xs[i.val]?) point
    simpa only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] using coordinate
  have valueEq : left.value = right.value := List.cons.inj value |>.1
  cases left
  cases right
  cases pointEq
  cases valueEq
  rfl

/-- Equal preimages determine the IV, both inner digests, DA digest and exact carried claim. -/
theorem PublishedStatement.preimage_fields {setup : Setup} (left right : PublishedStatement setup)
    (same : left.preimage = right.preimage) :
    left.iv = right.iv ∧ claimListDigest left.xmss = claimListDigest right.xmss ∧
      claimListDigest left.sphincs = claimListDigest right.sphincs ∧ left.da = right.da ∧
      left.carried = right.carried := by
  have bytes := congrArg (fun input : ByteArray => input.data.toList) same
  simp only [PublishedStatement.preimage, ByteArray.data_append, Array.toList_append,
    Vector.toList_toArray] at bytes
  obtain ⟨header, tail⟩ := List.append_inj bytes (by
    simp only [List.length_append, Vector.length_toList])
  obtain ⟨lists, da⟩ := List.append_inj header (by
    simp only [List.length_append, Vector.length_toList])
  obtain ⟨first, sphincs⟩ := List.append_inj lists (by
    simp only [List.length_append, Vector.length_toList])
  obtain ⟨iv, xmss⟩ := List.append_inj first (by simp only [Vector.length_toList])
  refine ⟨Vector.toList_inj.mp iv, Vector.toList_inj.mp xmss,
    Vector.toList_inj.mp sphincs, Vector.toList_inj.mp da, ?_⟩
  apply Claim.paddedWords_injective
  apply extensionLeaf_injective
  apply Commit.leafBytes_injective
  exact ByteArray.ext (Array.toList_inj.mp tail)

/-- The collision candidate for two statements: a differing inner list or the outer preimages. -/
def PublishedStatement.collision {setup : Setup} (left right : PublishedStatement setup) :
    ByteArray × ByteArray :=
  if claimListDigest left.xmss = claimListDigest right.xmss ∧ left.xmss ≠ right.xmss then
    (claimListBytes left.xmss, claimListBytes right.xmss)
  else if claimListDigest left.sphincs = claimListDigest right.sphincs ∧ left.sphincs ≠ right.sphincs then
    (claimListBytes left.sphincs, claimListBytes right.sphincs)
  else (left.preimage, right.preimage)

/-- Two payloads at the same VM public input are equal or exhibit explicit Keccak collision bytes. -/
theorem PublishedStatement.eq_or_collision {setup : Setup} (left right : PublishedStatement setup)
    (same : left.publicInput = right.publicInput) :
    left = right ∨ KeccakCollision (left.collision right).1 (left.collision right).2 := by
  have hashed : Commit.hash left.preimage = Commit.hash right.preimage := by
    simpa only [PublishedStatement.publicInput_digest, PublishedStatement.digest] using
      congrArg Compiled.publicInputDigest same
  by_cases xmss : claimListDigest left.xmss = claimListDigest right.xmss ∧ left.xmss ≠ right.xmss
  · right
    simp only [PublishedStatement.collision, ite_eq_left xmss, KeccakCollision]
    exact ⟨fun equal => xmss.2 (claimListBytes_injective equal), xmss.1⟩
  by_cases sphincs : claimListDigest left.sphincs = claimListDigest right.sphincs ∧ left.sphincs ≠ right.sphincs
  · right
    simp only [PublishedStatement.collision, ite_eq_right xmss, ite_eq_left sphincs,
      KeccakCollision]
    exact ⟨fun equal => sphincs.2 (claimListBytes_injective equal), sphincs.1⟩
  by_cases preimages : left.preimage = right.preimage
  · obtain ⟨iv, x, s, da, carried⟩ := left.preimage_fields right preimages
    have xEq : left.xmss = right.xmss := by tauto
    have sEq : left.sphincs = right.sphincs := by tauto
    left
    cases left
    cases right
    cases iv
    cases xEq
    cases sEq
    cases da
    cases carried
    rfl
  · exact Or.inr (by
      simp only [PublishedStatement.collision, ite_eq_right xmss, ite_eq_right sphincs]
      exact ⟨preimages, hashed⟩)

end LeanVmSecurity.Recursion
