/-
Copyright (c) 2026 zkSecurity.
Adapted from leanEthereum/leanMultisig (Apache-2.0), revision 9d8bce818aa7c7e18e67026e522a9b1539d0a57d.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Keccak.Native
public import LeanVmSecurity.Prover.Bus.Packed8

/-! Eight-lane transposed position factors and exact cubic message accumulation. -/
set_option maxRecDepth 32768
@[expose] public section
namespace LeanVmSecurity.Prover.Keccak
open BF64
open LeanVmSecurity.Prover.Bus (Scalar8 Triple8)

/-- The ordered scalar position-coefficient update. -/
@[inline] def positionCoefficientStep (weights : Array W) (t : Array (Array W)) (kappa : W)
    (state : W × W × W) (row : Nat) : W × W × W :=
  let offset := 2*row
  let w := weights[offset]!
  let dw := WordExt3.add w weights[offset+1]!
  let a := (t[0]!)[offset]!
  let da := WordExt3.add a (t[0]!)[offset+1]!
  let b := (t[1]!)[offset]!
  let db := WordExt3.add b (t[1]!)[offset+1]!
  let c := (t[2]!)[offset]!
  let dc := WordExt3.add c (t[2]!)[offset+1]!
  let h0 := WordExt3.add (WordExt3.mul kappa a) (WordExt3.mul (WordExt3.add kappa b) c)
  let h1 := WordExt3.add (WordExt3.add (WordExt3.mul kappa da)
    (WordExt3.mul (WordExt3.add kappa b) dc)) (WordExt3.mul db c)
  let h2 := WordExt3.mul db dc
  let p0 := WordExt3.mul w h0
  let p2 := WordExt3.add (WordExt3.mul w h2) (WordExt3.mul dw h1)
  let p3 := WordExt3.mul dw h2
  (WordExt3.add state.1 p0,WordExt3.add state.2.1 p2,WordExt3.add state.2.2 p3)

/-- Scalar position rows are the exact ordered suffix of coefficient updates. -/
theorem positionRows_as_fold (weights : Array W) (t : Array (Array W)) (kappa : W) (row : Nat)
    (z0 z1 z2 q0 q1 q2 c0 c1 c2 : UInt64) :
    positionRows weights t kappa row z0 z1 z2 q0 q1 q2 c0 c1 c2 =
      let p := (List.range' row (weights.size/2-row)).foldl (positionCoefficientStep weights t kappa)
        ((⟨⟨z0⟩,⟨z1⟩,⟨z2⟩⟩ : W),(⟨⟨q0⟩,⟨q1⟩,⟨q2⟩⟩ : W),(⟨⟨c0⟩,⟨c1⟩,⟨c2⟩⟩ : W))
      #[p.1,p.2.1,p.2.2] := by
  rw [positionRows]
  split
  · rename_i bound
    have remaining : weights.size/2-row = (weights.size/2-(row+1))+1 := by omega
    rw [positionRows_as_fold,remaining,List.range'_succ,List.foldl_cons]
    rfl
  · have remaining : weights.size/2-row = 0 := by omega
    rw [remaining]
    rfl
termination_by weights.size/2-row

/-- Eight adjacent low factors and their three slopes, with equality weights. -/
structure PositionFactors8 where
  /-- Equality weights at zero. -/
  w : Scalar8
  /-- Equality-weight slopes. -/
  dw : Scalar8
  /-- First low factor. -/
  a : Scalar8
  /-- First factor slopes. -/
  da : Scalar8
  /-- Second low factor. -/
  b : Scalar8
  /-- Second factor slopes. -/
  db : Scalar8
  /-- Third low factor. -/
  c : Scalar8
  /-- Third factor slopes. -/
  dc : Scalar8

/-- Load one transposed position block, padding unused final lanes with the first pair. -/
def loadPositionFactors8 (weights : Array W) (t : Array (Array W)) (block : Nat) : PositionFactors8 :=
  let offsets := Vector.ofFn fun lane : Fin 8 =>
    if block*8+lane.val < weights.size/2 then 2*(block*8+lane.val) else 0
  let w := Scalar8.ofFn fun lane => weights[offsets[lane]]!
  let a := Scalar8.ofFn fun lane => (t[0]!)[offsets[lane]]!
  let b := Scalar8.ofFn fun lane => (t[1]!)[offsets[lane]]!
  let c := Scalar8.ofFn fun lane => (t[2]!)[offsets[lane]]!
  ⟨w,Scalar8.ofFn (fun lane => WordExt3.add (w.get lane) weights[offsets[lane]+1]!),
    a,Scalar8.ofFn (fun lane => WordExt3.add (a.get lane) (t[0]!)[offsets[lane]+1]!),
    b,Scalar8.ofFn (fun lane => WordExt3.add (b.get lane) (t[1]!)[offsets[lane]+1]!),
    c,Scalar8.ofFn (fun lane => WordExt3.add (c.get lane) (t[2]!)[offsets[lane]+1]!)⟩

/-- Accumulate the three transmitted cubic coefficients from a fixed scratch lane. -/
@[inline] def positionLane8 (kappa : W) (packed : PositionFactors8) (lane : Fin 8)
    (state : W × W × W) : W × W × W :=
  let w := packed.w.get lane
  let dw := packed.dw.get lane
  let a := packed.a.get lane
  let da := packed.da.get lane
  let b := packed.b.get lane
  let db := packed.db.get lane
  let c := packed.c.get lane
  let dc := packed.dc.get lane
  let h0 := WordExt3.add (WordExt3.mul kappa a) (WordExt3.mul (WordExt3.add kappa b) c)
  let h1 := WordExt3.add (WordExt3.add (WordExt3.mul kappa da)
    (WordExt3.mul (WordExt3.add kappa b) dc)) (WordExt3.mul db c)
  let h2 := WordExt3.mul db dc
  let p0 := WordExt3.mul w h0
  let p2 := WordExt3.add (WordExt3.mul w h2) (WordExt3.mul dw h1)
  let p3 := WordExt3.mul dw h2
  (WordExt3.add state.1 p0,WordExt3.add state.2.1 p2,WordExt3.add state.2.2 p3)

/-- Position messages traverse eight transposed factor lanes per block. -/
def positionRoundEight (weights : Array W) (t : Array (Array W)) (kappa : W) : Array W :=
  let p := foldEightLoaded (weights.size/2) (loadPositionFactors8 weights t) (positionLane8 kappa)
    (lane 0,lane 0,lane 0)
  #[p.1,p.2.1,p.2.2]

/-- Eight-lane position scratch preserves the complete transmitted cubic message. -/
theorem positionRoundEight_eq (weights : Array W) (t : Array (Array W)) (kappa : W) :
    positionRoundEight weights t kappa = positionRound weights t kappa := by
  unfold positionRoundEight positionRound
  rw [positionRows_as_fold]
  have same (block : Nat) (lane : Fin 8) (bound : block*8+lane.val < weights.size/2)
      (state : W × W × W) :
      positionLane8 kappa (loadPositionFactors8 weights t block) lane state =
        positionCoefficientStep weights t kappa state (block*8+lane.val) := by
    simp only [positionLane8,loadPositionFactors8,Scalar8.get_ofFn,Fin.getElem_fin,Vector.getElem_ofFn,
      bound,ite_true,positionCoefficientStep]
  rw [foldEightLoaded_eq _ _ _ (fun state i => positionCoefficientStep weights t kappa state i.val) same,
    foldFinRange,← List.range_eq_range']
  rfl

/-- Compiled position messages use the certified transposed factor scratch. -/
@[csimp] theorem positionRound_code : @positionRound = @positionRoundEight := by
  funext weights t kappa
  exact (positionRoundEight_eq weights t kappa).symm

end LeanVmSecurity.Prover.Keccak
