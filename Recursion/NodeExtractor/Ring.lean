/-
  Recursion.NodeExtractor.Ring

  The verifier's public-input phase for two digests and its ring switching, state-passing, equal to
  the run of their programs.
-/

module

public import Recursion.NodeExtractor.Keccak
public import RecursionStatement.SecondDigest.Verifier

/-!
# The public input for two digests and ring switching, state-passing

* `pubLimbsD`: a digest's three limbs on a line at a challenge (`publicInputPhase₂`'s `limbsOf`);
* `publicPhaseS`: the public-input phase for two digests at the memory's variable count
  (`publicInputPhase₂`, `vrun_publicInputPhase₂`);
* `ringSwitchS`: ring switching, the target and the Frobenius coefficients of the drawn map, the
  weight `ringWeight point · coefficients` left as data (`ringSwitch`, `vrun_ringSwitch`).
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash Recursion.SecondDigest
open VerifierProgram

@[expose] public section

/-! ## The public input for two digests -/

/-- **A digest's three limbs** on the lines through its halves, at `r`. -/
def pubLimbsD (digest : Digest) (r : E) : List E :=
  let a0 := ofK (K.ofLane digest[0])
  let a1 := ofK (K.ofLane digest[1])
  let b0 := ofK (K.ofLane digest[2])
  let b1 := ofK (K.ofLane digest[3])
  [multilinearEval [a0, b0] [r], multilinearEval [a1, b1] [r], multilinearEval [ofK 0, ofK 0] [r]]

theorem pubLimbsD_eq (digest : Digest) (r : E) :
    pubLimbsD digest r = ([0, 1, 2] : List (Fin 3)).map fun limb ↦
      multilinearEval [ofK ((digestHalves digest).1.limb limb),
        ofK ((digestHalves digest).2.limb limb)] [r] := by
  simp only [pubLimbsD, digestHalves, List.map_cons, List.map_nil, limb_ofLimbs]
  rfl

/-- **The public-input phase for two digests** (`publicInputPhase₂`) at the memory's variable
count `mv`. -/
def publicPhaseS (mv : ℕ) (publicInput second : Digest) (s : VerifierProgramState) :
    Option (List ColumnClaim × VerifierProgramState) :=
  if 2 ≤ mv then
    match sampleS s with
    | (r, s1) =>
      let publicPoint := r :: List.replicate (mv - 1) 0
      let secondPoint := r :: 1 :: List.replicate (mv - 2) 0
      some (List.zipWith (fun column value ↦ (⟨column, publicPoint, value⟩ : ColumnClaim))
          [0, 1, 2] (pubLimbsD publicInput r) ++
        List.zipWith (fun column value ↦ (⟨column, secondPoint, value⟩ : ColumnClaim))
          [0, 1, 2] (pubLimbsD second r), s1)
  else none

/-! ## Ring switching -/

/-- **`ring_map`** (`phiMap`), the shifts as data. -/
def phiMapD (value : E) (challenges : List E) : E :=
  (List.zip challenges [32, 16, 8, 4, 2, 1]).foldl
    (fun value (challenge, shift) ↦
      let frobenius := value ^ (2 ^ shift)
      let scaled := challenge * frobenius
      value + scaled) value

theorem phiMapD_eq (value : E) (challenges : List E) :
    phiMapD value challenges = phiMap value challenges := rfl

/-- **A stage's bit of a Frobenius exponent**: `k &&& shift ≠ 0` for a power of two `shift`. -/
theorem and_ne_zero_iff (k : ℕ) (hk : k < 64) :
    ∀ shift ∈ ringMapShifts, (k &&& shift ≠ 0) ↔ k / shift % 2 = 1 := by
  revert k
  decide

/-- **The Frobenius coefficients** of the drawn map (`ringCoefficients`). -/
def ringCoefficientsD (challenges : List E) : List E :=
  (List.range 64).map fun k ↦
    ((List.zip challenges [32, 16, 8, 4, 2, 1]).filter fun (_, s) ↦ k / s % 2 = 1).foldl
      (fun acc (f, s) ↦
        let power := f ^ (2 ^ (k % s))
        acc * power) 1

theorem ringCoefficientsD_eq (challenges : List E) :
    ringCoefficientsD challenges = ringCoefficients challenges := by
  unfold ringCoefficientsD ringCoefficients
  refine List.map_congr_left fun k hk ↦ ?_
  have hk' : k < 64 := List.mem_range.1 hk
  congr 1
  refine List.filter_congr fun x hx ↦ ?_
  have hs : x.2 ∈ ringMapShifts := (List.of_mem_zip hx).2
  simp only [decide_eq_decide]
  exact (and_ne_zero_iff k hk' x.2 hs).symm

/-- **Ring switching** (`ringSwitch`): the drawn map's challenges, the target and the Frobenius
coefficients. -/
def ringSwitchS (s : List E) (st : VerifierProgramState) : (E × List E) × VerifierProgramState :=
  match sampleNS 6 st with
  | (challenges, st1) =>
    let coefficients := ringCoefficientsD challenges
    let target := polyEval (s.map (phiMapD · challenges)) gen
    ((target, coefficients), st1)

/-! ## The equalities -/

section Eq

variable (H : Bytes → Option Digest)

theorem publicPhaseS_eq (mv : ℕ) (publicInput second : Digest) (s : VerifierProgramState) :
    publicPhaseS mv publicInput second s =
      if 2 ≤ mv then
        some (List.zipWith (fun column value ↦
            (⟨column, (sampleS s).1 :: List.replicate (mv - 1) 0, value⟩ : ColumnClaim))
            [0, 1, 2] (pubLimbsD publicInput (sampleS s).1) ++
          List.zipWith (fun column value ↦
            (⟨column, (sampleS s).1 :: 1 :: List.replicate (mv - 2) 0, value⟩ : ColumnClaim))
            [0, 1, 2] (pubLimbsD second (sampleS s).1), (sampleS s).2)
      else none := by
  unfold publicPhaseS
  generalize sampleS s = p
  rcases p with ⟨r, s1⟩
  rfl

theorem vrun_publicInputPhase₂ (layout : Layout) (publicInput second : Digest)
    (s : VerifierProgramState) :
    vrun H keccakPermAnswers (publicInputPhase₂ layout publicInput second) s =
      publicPhaseS (layout.placement memory0).variableCount publicInput second s := by
  rw [publicPhaseS_eq]
  unfold publicInputPhase₂
  simp only [vrun_bind', vrun_require]
  by_cases hm : MemoryHasFourWords layout
  · have hm' : 2 ≤ (layout.placement memory0).variableCount := hm
    simp only [hm, hm', ↓reduceIte, Option.bind_some, vrun_sampleChallenge, vrun_pure,
      pubLimbsD_eq]
    rfl
  · have hm' : ¬2 ≤ (layout.placement memory0).variableCount := hm
    simp only [hm, hm', ↓reduceIte, Option.bind_none]

theorem ringSwitchS_eq (s : List E) (st : VerifierProgramState) :
    ringSwitchS s st = ((polyEval (s.map (phiMapD · (sampleNS 6 st).1)) gen,
      ringCoefficientsD (sampleNS 6 st).1), (sampleNS 6 st).2) := by
  unfold ringSwitchS
  generalize sampleNS 6 st = p
  rcases p with ⟨c, st1⟩
  rfl

theorem vrun_ringSwitch (point s : List E) (st : VerifierProgramState) :
    vrun H keccakPermAnswers (ringSwitch point s) st =
      some (((ringSwitchS s st).1.1, fun rPrime ↦ ringWeight point rPrime (ringSwitchS s st).1.2),
        (ringSwitchS s st).2) := by
  rw [ringSwitchS_eq]
  simp only [ringSwitch, vrun_bind', vrun_sampleChallenges, show ringMapShifts.length = 6 from rfl,
    Option.bind_some, vrun_pure, ringCoefficientsD_eq, phiMapD_eq]

end Eq

end

end Recursion.NodeExtractor
