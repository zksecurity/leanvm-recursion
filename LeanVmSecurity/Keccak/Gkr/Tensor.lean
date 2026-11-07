/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Keccak.Gkr.Executable

/-! Equality tensor expansion with one multiplication per adjacent pair. -/

set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
set_option maxRecDepth 8192

@[expose] public section
namespace LeanVmSecurity.Keccak.Gkr

/-- Share the high half's products when computing the complementary equality weights. -/
def cubeWeightsShared {R : Type*} [CommRing R] :
    {n : Nat} → (Fin n → R) → Vector R (2^n)
  | 0, _ => #v[1]
  | n+1, point =>
    let previous := cubeWeightsShared (fun i : Fin n => point i.castSucc)
    let last := point (Fin.last n)
    let high := previous.map (fun a => a * last)
    Vector.ofFn fun i : Fin (2^(n+1)) =>
      if small : i.val < 2^n then previous[i.val] - high[i.val]
      else high[i.val-2^n]'(by
        have bound : i.val < 2^n*2 := by simpa only [pow_succ] using i.isLt
        omega)

/-- Complementary tensor weights equal the exact original equality tensor. -/
@[csimp] theorem cubeWeights_shared : @cubeWeights = @cubeWeightsShared := by
  funext R inst n point
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cubeWeights.eq_2, cubeWeightsShared.eq_2, ← ih]
    apply Vector.ext
    intro j hj
    simp only [Vector.getElem_ofFn]
    split_ifs
    · rw [Vector.getElem_map]
      ring
    · rw [Vector.getElem_map]

/-- Construct the next GKR claim with complementary tensor products shared in native code. -/
def nextClaimShared {R : Type} [CommRing R] [CharP R 2] {p : Nat}
    (transcript : LayerTranscript R p) : Claim R p :=
  let weights := cubeWeightsShared transcript.positionPoint
  let betaSquared := transcript.beta ^ 2
  { value := transcript.evaluations 0 + transcript.beta * transcript.evaluations 1 +
      betaSquared * transcript.evaluations 2
    mu := muAt transcript.point
    point := transcript.packPoint
    weights := linearTransposeFast fun j =>
      weights[(⟨j.val, by have := j.isLt; omega⟩ : Fin (2^11))] +
      transcript.beta * weights[(⟨(along j 4).val, by have := (along j 4).isLt; omega⟩ : Fin (2^11))] +
      betaSquared * weights[(⟨(along j 3).val, by have := (along j 3).isLt; omega⟩ : Fin (2^11))] }

/-- Exposing the tensor constructor preserves every next-claim field. -/
@[csimp] theorem nextClaim_shared : @nextClaimFast = @nextClaimShared := by
  funext R inst characteristic p transcript
  simp only [nextClaimFast, nextClaimShared, ← cubeWeights_shared]

end LeanVmSecurity.Keccak.Gkr
