/-
  Recursion.Doom.Game

  The escape game at an executable doom decides `WitnessEscape`.
-/

module

public import Recursion.Doom.Cert
public import Recursion.Check
public import Recursion.Escape

/-!
# The escape game

With no collision among the listed inputs the listed answers are injective, so the listed history
is a run of the verifier (`reachable_extractedHistory_any`: the extracted history of any run, the
empty history where the run stops), and so are its prefixes, on which
`doomFrom deployedSegments cands dK` is leanVM's doom (`doomFrom_iff`). **`escapeGameWith_iff`**:
the escape game at `doomFrom deployedSegments cands dK` is
`true` exactly when there is no listed collision and `WitnessEscape` holds.
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa

@[expose] public section

/-- **The extracted history is a run**, accepted or not, when the hash answers are injective. -/
theorem reachable_extractedHistory_any {H : Bytes → Option Digest}
    {F : KeccakState → Option KeccakState} {σ : Seed} {P : VerifierProgram Bool} (π : Proof)
    (hH : AnswersInj H) : P.Reachable (extractedHistory H F σ P π) := by
  unfold extractedHistory extractedFrom
  split
  · split
    · next a s' hist hx =>
      exact reachable_xrun hH P _ [] hx (by simp [RootsInv, commits]) .nil
        (by simp [VerifierProgram.after])
    · exact .nil
  · exact .nil

/-- **The escape game decides `WitnessEscape`**, for a source listing the candidates and a doom `dK`
deciding the Keccak reduction and what follows it. -/
theorem escapeGameWith_iff {dK : Sizes → ℕ → List ColumnClaim → List Ev → List Ev → Bool}
    (prog : LeanIsaProgram) (input : PublicInput) {cands : CandSource prog}
    (hc : ListsStacks prog cands) (hK : KeccakDecides prog dK)
    (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState) (L : List Bytes)
    (π : Proof) :
    escapeGameWith prog input cands dK hash perm L π = true ↔
      ¬ Collision prog hash L ∧ WitnessEscape (seededLeanVm prog input) hash perm L π := by
  refine escapeCheck_iff _ prog input hash perm L π fun hcol h hp ↦ ?_
  have hr := reachable_extractedHistory_any (F := perm) (σ := seedOf prog input)
    (P := programOf prog input) π (answersInj_of_not_collision hcol)
  exact doomFrom_iff hc hK (reachable_of_prefix hr hp)

end
end Recursion.Doom
