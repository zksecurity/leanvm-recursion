/-
  RecursionStatement.Seg.Second

  The doom of the verifier with a second public digest at two segment functions: it reads them at
  the keys of a history, and its groups are sparse.
-/

module

public import RecursionStatement.Seg.Test
public import RecursionStatement.SecondDigest.Doom
public import RecursionStatement.SecondDigest.Seeded

/-!
# The doom for two digests at two segment functions

The doom of the verifier with a second public digest at segment functions `σ` (`doomAt₂`,
`RecursionStatement/SecondDigest/Doom.lean`) reads the segments on the rows of the candidates of
the stack's word, as leanVM's does: on those that hold the second digest up to the public input,
on all of them from the public input on. The keys of a history (`Seg.segmentKeys`,
`RecursionStatement/Seg/Keys.lean`) are computed from the history alone, so they and their bound
(`SegmentKeysBound`, at most `2^37`) serve both verifiers.

* `SegmentDoomReadsKeys₂`: along the group from `h`, two segment functions that agree at the keys
  of `h` give the same doom.
* `SegmentDoomSparse₂`: at any segment functions, bijective or not, from a doomed reachable
  boundary, the group escapes with probability at most `2^-128` after the discount of the proof of
  work before it.
* `LeanVmDoomDecides₂`: at Keccak's segments the computed doom is the doom of `leanVmCert₂` on
  every reachable history.

`Seg.splitDoom₂ prog input T` is the doom at the segment functions of a pair of permutations of the
split experiment (`Seg.pairSegments`). `Seg.seededAt₂ σ prog input` is the seeded verifier with a
second public digest with its doom at `σ`.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom Recursion.Split Recursion.SecondDigest
open scoped ENNReal

@[expose] public section

namespace Seg

/-- **The doom for two digests at the two halves**: the doom at the segment functions of the
pair. -/
def splitDoom₂ (prog : LeanIsaProgram) (input : PublicInput₂) (T : PermutationPair)
    (h : List Ev) : Prop :=
  doomAt₂ (pairSegments T) prog input h = true

/-- **The verifier with a second public digest with its doom at two segment functions**: the seeded
verifier `seededSecondDigest prog input` with the doom `doomAt₂ σ`. -/
abbrev seededAt₂ (σ : Segments) (prog : LeanIsaProgram) (input : PublicInput₂) :
    SeededVerifier :=
  { seededSecondDigest prog input with doom := fun h ↦ doomAt₂ σ prog input h = true }

end Seg

/-- **The doom for two digests reads the segment functions only at the keys**: along the group
from `h` (a continuation `h'` with no boundary after `h`), two segment functions that agree at the
keys of `h` give the same doom at `h'`. -/
def SegmentDoomReadsKeys₂ : Prop :=
  ∀ (prog : LeanIsaProgram) (input : PublicInput₂) (σ σ' : Segments) (h h' : List Ev),
    h <+: h' → NoBnd h h' → (∀ k ∈ Seg.segmentKeys prog h, σ k.1 k.2 = σ' k.1 k.2) →
    doomAt₂ σ prog input h' = doomAt₂ σ' prog input h'

/-- **The groups of the doom for two digests at two segment functions are sparse**: at any
segment functions, from a doomed reachable boundary, the group escapes with probability at most
`2^-128` after the discount of the proof of work before it. -/
def SegmentDoomSparse₂ : Prop :=
  ∀ (σ : Segments) (prog : LeanIsaProgram) (input : PublicInput₂) {h : List Ev}
    {p : VerifierProgram Bool}, (programOf₂ prog input).Reachable h → Boundary h →
    (programOf₂ prog input).after h = some p → doomAt₂ σ prog input h = true →
    (2⁻¹ : ℝ≥0∞) ^ min (grindBits h) 64 * esc (fun h ↦ doomAt₂ σ prog input h = true) h p ≤
      2⁻¹ ^ 128

/-- **The computed doom for two digests is the certificate's** at Keccak's segments, on reachable
histories. -/
def LeanVmDoomDecides₂ : Prop :=
  ∀ (prog : LeanIsaProgram) (input : PublicInput₂) (h : List Ev),
    (programOf₂ prog input).Reachable h →
    (doomAt₂ deployedSegments prog input h = true ↔ (leanVmCert₂ prog input).D h)

end
end Recursion
