/-
  Recursion.NodeExtractor.Gkr

  The verifier's sumcheck and the bus's GKR walk, state-passing, each equal to the run of its
  program.
-/

module

public import Recursion.NodeExtractor.Moves

/-!
# The sumcheck and the GKR walk, state-passing

* `sumcheckS claim count equalities`: one round per entry of `equalities`, each a round polynomial
  read and a challenge sampled (`sumcheck`, `vrun_sumcheck`);
* `gkrStepS step state`: one step of `step` levels of the bus's GKR walk (`gkrStep`,
  `vrun_gkrStep`): the combiner, the step's sumcheck at the state's point, the three children read,
  their products checked against the sumcheck's claim, the next point;
* `gkrLayersS depth state`: the walk's layers, one level when the remaining depth is odd, two
  otherwise (`gkrLayers`, `vrun_gkrLayers`);
* `gkrS depth`: the count root, the GKR point and the three trees' values there
  (`verifyGkrGrandProducts`, `vrun_verifyGkrGrandProducts`).
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open VerifierProgram

@[expose] public section

/-- **A sumcheck** from the claim `claim`, round polynomials of `count` coefficients, one round per
entry of `equalities`: the challenges in order and the final claim. -/
def sumcheckS (claim : E) (count : ℕ) :
    List (Option E) → VerifierProgramState → Option ((List E × E) × VerifierProgramState)
  | [], s => some (([], claim), s)
  | equality :: equalities, s =>
    match roundPolyS count claim equality s with
    | none => none
    | some (message, s1) =>
      match sampleS s1 with
      | (challenge, s2) =>
        let next := polyEval message challenge
        (sumcheckS next count equalities s2).map fun r ↦ ((challenge :: r.1.1, r.1.2), r.2)

/-- **A step of `step` levels of the GKR walk** from the state `g`. -/
def gkrStepS (step : ℕ) (g : GkrState) (s : VerifierProgramState) :
    Option (GkrState × VerifierProgramState) :=
  match sampleS s with
  | (combiner, s1) =>
    let claim := polyEval g.values combiner
    match sumcheckS claim (2 ^ step + 1) (g.point.map some) s1 with
    | none => none
    | some ((x, claim'), s2) =>
      match readNS (2 ^ step) s2 with
      | none => none
      | some (child0, s3) =>
        match readNS (2 ^ step) s3 with
        | none => none
        | some (child1, s4) =>
          match readNS (2 ^ step) s4 with
          | none => none
          | some (child2, s5) =>
            let products := [child0, child1, child2].map prodE
            if claim' = polyEval products combiner then
              match sampleNS step s5 with
              | (y, s6) => some (⟨[child0, child1, child2].map (multilinearEval · y), y ++ x⟩, s6)
            else none

/-- **The GKR walk's layers**: one level when the remaining depth is odd, two otherwise. -/
def gkrLayersS : ℕ → GkrState → VerifierProgramState → Option (GkrState × VerifierProgramState)
  | 0, gs, s => some (gs, s)
  | 1, gs, s =>
    match gkrStepS 1 gs s with
    | none => none
    | some (g1, s1) => gkrLayersS 0 g1 s1
  | n + 2, gs, s =>
    if n % 2 = 1 then
      match gkrStepS 1 gs s with
      | none => none
      | some (g1, s1) => gkrLayersS (n + 1) g1 s1
    else
      match gkrStepS 2 gs s with
      | none => none
      | some (g1, s1) => gkrLayersS n g1 s1

/-- **The GKR walk of `depth` levels**: the shared and count roots read, the layers walked; the
count root, the point and the three trees' values there. -/
def gkrS (depth : ℕ) (s : VerifierProgramState) :
    Option ((E × List E × List E) × VerifierProgramState) :=
  match readS s with
  | none => none
  | some (shared, s1) =>
    match readS s1 with
    | none => none
    | some (count, s2) =>
      (gkrLayersS depth ⟨[shared, shared, count], []⟩ s2).map fun r ↦ ((count, r.1.point, r.1.values), r.2)

section Eq

variable (H : Bytes → Option Digest)

theorem vrun_sumcheck (count : ℕ) : ∀ (equalities : List (Option E)) (claim : E)
    (s : VerifierProgramState),
    vrun H keccakPermAnswers (sumcheck claim count equalities) s = sumcheckS claim count equalities s
  | [], _, _ => rfl
  | eq :: eqs, claim, s => by
    simp only [sumcheck, sumcheckS, vrun_bind', vrun_sumcheckRoundPoly]
    rcases roundPolyS count claim eq s with _ | ⟨message, s1⟩
    · rfl
    · simp only [Option.bind_some, vrun_sampleChallenge, vrun_sumcheck count eqs]
      rcases sampleS s1 with ⟨c, s2⟩
      simp only
      cases sumcheckS (polyEval message c) count eqs s2 <;> rfl

theorem vrun_gkrStep (step : ℕ) (g : GkrState) (s : VerifierProgramState) :
    vrun H keccakPermAnswers (gkrStep step g) s = gkrStepS step g s := by
  simp only [gkrStep, gkrStepS, vrun_bind', vrun_sampleChallenge, Option.bind_some, vrun_sumcheck,
    vrun_readScalars, vrun_require, vrun_sampleChallenges, vrun_pure]
  repeat' split
  all_goals simp_all

theorem vrun_gkrLayers : ∀ (depth : ℕ) (gs : GkrState) (s : VerifierProgramState),
    vrun H keccakPermAnswers (gkrLayers depth gs) s = gkrLayersS depth gs s
  | 0, _, _ => rfl
  | 1, gs, s => by
    simp only [gkrLayers, gkrLayersS, vrun_bind', vrun_gkrStep]
    cases gkrStepS 1 gs s <;> rfl
  | n + 2, gs, s => by
    simp only [gkrLayers, gkrLayersS]
    split
    · simp only [vrun_bind', vrun_gkrStep]
      rcases gkrStepS 1 gs s with _ | ⟨g1, s1⟩
      · rfl
      · exact vrun_gkrLayers (n + 1) g1 s1
    · simp only [vrun_bind', vrun_gkrStep]
      rcases gkrStepS 2 gs s with _ | ⟨g1, s1⟩
      · rfl
      · exact vrun_gkrLayers n g1 s1

theorem vrun_verifyGkrGrandProducts (depth : ℕ) (s : VerifierProgramState) :
    vrun H keccakPermAnswers (verifyGkrGrandProducts depth) s = gkrS depth s := by
  simp only [verifyGkrGrandProducts, gkrS, vrun_bind', vrun_readScalar, vrun_gkrLayers, vrun_pure]
  repeat' split
  all_goals simp_all

end Eq

end

end Recursion.NodeExtractor
