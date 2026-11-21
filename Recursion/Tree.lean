/-
  Recursion.Tree

  Two facts about a node's public input and DA claims.
-/

module

public import RecursionStatement.Games
public import Recursion.Core
public import LeanVM.Guest.Binding
public import LeanDa.Security
public import LeanVM.Guest.DecoderProgram
public import LeanVM.Cost.Bounds.Guest.Budget

/-!
# A node's public input and DA claims

* `publicInputDigest_ofDigest`: the public input of a digest has that digest.
* `daClaimPreimage_injective`: two DA claims whose digests hash the same bytes are the same claim.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open scoped ENNReal

@[expose] public section

/-- The public input of a digest has that digest. -/
theorem publicInputDigest_ofDigest (d : Digest) :
    publicInputDigest (PublicInput.ofDigest d) = d := by
  apply Vector.ext
  intro i hi
  interval_cases i <;> rfl

/-- Two DA claims whose digests hash the same bytes are the same claim. -/
theorem daClaimPreimage_injective {c c' : DaClaim} (h : daClaimPreimage c = daClaimPreimage c') :
    c = c' := by
  unfold daClaimPreimage at h
  obtain ⟨h12, -⟩ := List.append_inj h (by simp [digestBytes_length, Guest.Binding.length_eBytes])
  obtain ⟨h1, h2⟩ := List.append_inj h12 (by simp [digestBytes_length])
  cases c; cases c'
  simp only [DaClaim.mk.injEq]
  exact ⟨digestBytes_injective h1, Guest.Binding.eBytes_inj h2⟩

end
end Recursion
