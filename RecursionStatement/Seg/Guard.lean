/-
  RecursionStatement.Seg.Guard

  After the first product read of the Keccak reduction, the doom at two segment functions is the
  guard saved at the start of the public input, at the segment functions, and leanVM's doom.
-/

module

public import RecursionStatement.Seg.Doom

/-!
# The guard of the public input

The Keccak reduction draws a segment challenge and five lane challenges and reads `committed`
(`upToCommitted`); its first layer then reads the first of the product polynomial's scalars. Up to
`committed` the doom at two segment functions tests the mismatch table of the two segments'
outputs and the first claim on the states twelve rounds into each segment. After it, the doom of
the reduction reads the states at the depths `1` to `12`, the committed column and the stack's
claims: leanVM's doom. The doom of the public input keeps the guard it checked at its start
(`Seg.pubGuardB`: the output lanes claimed at the table's point, no candidate satisfying the
program's claims, the public lines and the Keccak predicate there, and the stack's shape), which
reads the segment functions.

`SegmentDoomAfterProduct`: at a local history of the public input that has run the public-input
phase and, past it, the reduction beyond `committed` (`PastCommitted`), the doom at segment
functions `σ` is the guard at `σ` at the start of the public input and leanVM's doom of the public
input and the reduction (`Doom.pubPartB`, `Doom.keccakPartB`).

The doom at `σ` is therefore not leanVM's after this read, and a read of the prover can leave it.
An example at bijective segment functions, from `research/astra-uniform-sparsity.md` (S1,
"Reachable loss on a scalar read"): take Keccak's first segment, and Keccak's second segment
followed by flipping bit `0` of lane `0`. The program claims the output lanes at Keccak's values,
and the only candidate satisfies every other claim; at these functions its derived output lanes
differ from the claimed ones, so the guard holds. With the challenges selecting segment `1` and
lane `0` and `committed` read as `0`, the opening of the committed middle state holds and the first
claim on the states twelve rounds into each segment fails at these functions by the flipped bit,
so the doom holds after `committed`. After the first product scalar, the first layer tests the claim
on one round applied to the states eleven rounds into each segment, which are Keccak's
(`Doom.midKB`, `Doom.layerKB` at depth `0`): there the claim holds, the candidate survives, and the
doom does not hold. This reading of the doom at depth `0` is the code's; that such a history is
reachable for leanVM's verifier, with the bus, table and public-input checks passing on that
candidate, is the construction of that report and is not formalized here. The doom at two segment
functions therefore has no rule for reads, only bounds on its groups (`SegmentDoomSparse`).
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

namespace Seg

/-- **The Keccak reduction up to `committed`**: the segment challenge, the lane challenges, and the
read of `committed`. -/
def upToCommitted : VerifierProgram (List E × List E × E) := do
  let segment ← VerifierProgram.sampleChallenges 1
  let lanes ← VerifierProgram.sampleChallenges keccakLaneBits
  let committed ← VerifierProgram.readScalar
  return (segment, lanes, committed)

/-- **Past `committed`**: the local history of the reduction has run up to `committed` and has an
event after it. -/
def PastCommitted (l : List Ev) : Prop :=
  ∃ x l₁ l₂, l = l₁ ++ l₂ ∧ upToCommitted.after l₁ = some (.ret x) ∧ l₂ ≠ []

end Seg

/-- **After the first product read, the doom at two segment functions is the guard of the public
input and leanVM's doom**: at a local history of the public input past the public-input phase and
past `committed`, for every pair of segment functions. -/
def SegmentDoomAfterProduct : Prop :=
  ∀ (prog : LeanIsaProgram) (s : Sizes) (ρ : ℕ)
    (cs : List Ev → List (Column (verifierLayout prog s).stackLog)) (input : PublicInput)
    (cl : List Verifier.ColumnClaim)
    (dS : List Verifier.ColumnClaim → E × (List E → E) → List Ev → List Ev → Bool)
    (p₀ : List E) (pc : List Verifier.ColumnClaim) (h₀ l₁ l₂ : List Ev) (σ : Segments),
    Doom.pubPointOf cl = some p₀ →
    (Verifier.publicInputPhase (verifierLayout prog s) (publicInputDigest input)).after l₁ =
      some (.ret pc) →
    Seg.PastCommitted l₂ →
    let p := (vecOf (leanIsaInstance prog s).τmax p₀).toList.take (s.τ 5)
    Seg.restPubB σ prog s ρ cs input cl (Seg.keccakPartB σ prog s ρ cs dS) h₀ (l₁ ++ l₂) =
      (Seg.pubGuardB σ prog s ρ cs input cl p h₀ &&
        Doom.pubPartB prog s ρ cs input cl p (Doom.keccakPartB prog s ρ cs dS) h₀ (l₁ ++ l₂))

end
end Recursion
