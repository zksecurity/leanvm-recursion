/-
  RecursionStatement.Seg.Test

  The doom at the two halves of the split experiment, and the bound on its groups that makes
  it a group test.
-/

module

public import RecursionStatement.Seg.Keys
public import RecursionStatement.Split
public import LeanVM.Protocol.Keccak.Perm

/-!
# leanVM's doom at two ideal halves

In the split experiment (`RecursionStatement/Split.lean`) the permutation is `V ∘ U` for a pair
`T = (U, V)`. `splitDoom prog input T` is the doom at two segment functions at `U` and `V`
(`pairSegments`): segment `0` is `U`, segment `1` is `V`. It reads the pair at the forward
queries of the keys of the history (`splitKeys`, `segmentQuery`): `U` at the input states of the
candidates' steps, `V` at their committed middle states.

`SplitDoomSparse prog input`: at every pair of permutations, from a reachable boundary where
`splitDoom` holds, the escape probability of the group, discounted by the proof of work before it,
is at most `2^-128`. With it, `splitDoom` is a group test of the program reading at most `2^37` half
queries per group (`Recursion.Seg.splitTest`).

`SegmentDoomSparse`: the same bound for the doom at any two segment functions, bijective or not,
for every program and public input.
`keccakHalves`: the pair of Keccak-f[1600]'s two twelve-round segments as permutations of the state
(`keccakSegmentPerm`). `SplitDoomDecides T`: at `T`, `splitDoom` is leanVM's doom on reachable
histories.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.KeccakGkr Recursion.Split
open scoped ENNReal

@[expose] public section

namespace Seg

/-- **The segment functions of a pair of permutations**: segment `0` is `U`, segment `1` is `V`. -/
def pairSegments (T : PermutationPair) : Segments := fun m ↦ if m = 0 then T.1 else T.2

/-- The half query of a key: the forward query of `U` for segment `0`, of `V` for segment `1`. -/
def segmentQuery (k : Fin 2 × KeccakState) : HalfQuery :=
  .fwd (if k.1 = 0 then .u else .v) k.2

/-- **The half queries of a history**: the forward queries at its keys. -/
def splitKeys (prog : LeanIsaProgram) (h : List Ev) : Finset HalfQuery :=
  (segmentKeys prog h).image segmentQuery

/-- **The doom at the two halves**: the doom at the segment functions of the pair. -/
def splitDoom (prog : LeanIsaProgram) (input : PublicInput) (T : PermutationPair)
    (h : List Ev) : Prop :=
  doomAt (pairSegments T) prog input h = true

end Seg

/-- **The groups of leanVM's doom at two segment functions are sparse**: at any segment functions,
from a doomed reachable boundary, the group escapes with probability at most `2^-128` after the
discount of the proof of work before it. -/
def SegmentDoomSparse : Prop :=
  ∀ (σ : Segments) (prog : LeanIsaProgram) (input : PublicInput) {h : List Ev}
    {p : VerifierProgram Bool}, (programOf prog input).Reachable h → Boundary h →
    (programOf prog input).after h = some p → doomAt σ prog input h = true →
    (2⁻¹ : ℝ≥0∞) ^ min (grindBits h) 64 * esc (fun h ↦ doomAt σ prog input h = true) h p ≤
      2⁻¹ ^ 128

/-- **The groups of the doom at the two halves are sparse**: at every pair of permutations, from a
reachable boundary in the doom, the group escapes with probability at most `2^-128` after the
discount of the proof of work before it. -/
def SplitDoomSparse (prog : LeanIsaProgram) (input : PublicInput) : Prop :=
  ∀ (T : PermutationPair) {h : List Ev} {p : VerifierProgram Bool},
      (programOf prog input).Reachable h →
    Boundary h → (programOf prog input).after h = some p → Seg.splitDoom prog input T h →
    (2⁻¹ : ℝ≥0∞) ^ min (grindBits h) 64 * esc (Seg.splitDoom prog input T) h p ≤ 2⁻¹ ^ 128

/-- **Keccak-f's halves**: the pair `(U, V)` of Keccak-f[1600]'s two twelve-round segments, rounds
`0` to `11` and rounds `12` to `23`, as permutations of the state. -/
noncomputable def keccakHalves : PermutationPair := (keccakSegmentPerm 0, keccakSegmentPerm 1)

/-- **At the pair `T`, the doom at the two halves is leanVM's doom** on reachable
histories. -/
def SplitDoomDecides (T : PermutationPair) : Prop :=
  ∀ (prog : LeanIsaProgram) (input : PublicInput) (h : List Ev), (programOf prog input).Reachable h →
    (Seg.splitDoom prog input T h ↔ (LeanVM.Protocol.EndToEnd.Sound.leanVmCert prog input).D h)

end
end Recursion
