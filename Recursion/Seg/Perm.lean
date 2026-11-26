/-
  Recursion.Seg.Perm

  Keccak's halves compose to Keccak-f[1600], and the split experiment's test at them is leanVM's
  doom.
-/

module

public import Recursion.Seg.Test

/-!
# Keccak's halves

`keccakHalves` is the pair of Keccak-f[1600]'s two twelve-round segments as permutations of the
state (leanVM's `keccakSegmentPerm`, `LeanVM/Protocol/Keccak/Perm.lean`). Its segment functions are
`deployedSegments` (`keccakHalves_segments`), its composition `V ∘ U` is Keccak-f[1600]
(`keccakHalves_perm`), and the split experiment's test at it is leanVM's doom on reachable
histories (`splitDoomDecides`).
-/

namespace Recursion.Seg

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.Verifier Recursion.Split

@[expose] public section

/-- **The segment functions of Keccak's halves are Keccak's segments.** -/
theorem keccakHalves_segments : tableSegments keccakHalves = deployedSegments := by
  funext m s
  fin_cases m <;> rfl

/-- **Keccak's halves compose to Keccak-f[1600].** -/
theorem keccakHalves_perm : keccakHalves.perm = keccakF1600 := by
  funext s
  exact (keccakF_eq_segments s).symm

/-- **At Keccak's halves, the split experiment's test is leanVM's doom** on reachable
histories. -/
theorem splitDoomDecides : SplitDoomDecides keccakHalves :=
  fun prog input _ hr ↦ splitDoom_iff prog input keccakHalves_segments hr

end
end Recursion.Seg
