/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.PcsTransport

/-! State correspondence at the production writer's native duplex boundary. -/
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.Prover.PcsTransport
open LeanVmSecurity.Field CompStark.Keccak.Duplex

/-- Unit-observed duplex states are determined by their lane array and pending cursor. -/
theorem state_ext (a b : State rate Unit) (lanes : a.lanes = b.lanes)
    (pending : a.pending = b.pending) : a = b := by
  cases a with
  | mk av aw ap ab ao =>
    cases b with
    | mk bv bw bp bb bo =>
      dsimp only at lanes pending
      cases lanes
      cases pending
      cases ao
      cases bo
      rfl

/-- Squeezing a materialized production state carries exactly the native writer's capacity. -/
theorem flush_transport (s : Transcript.State) :
    (flushWith CompStark.Keccak.f1600 fast_width rate (fun _ _ _ => ()) (duplexState s)).2 =
      duplexState (Bus.squeeze s).2 := by
  apply state_ext
  · apply Array.ext
    · simp only [flushWith, Array.size_mapIdx, fast_width, duplexState, Array.size_ofFn]
    · intro i hi hj
      have bound : i < 25 := by simpa only [flushWith, Array.size_mapIdx, fast_width] using hi
      simp only [flushWith, Array.getElem_mapIdx, duplexState, Array.getElem_ofFn,
        Bus.squeeze, rate]
      by_cases h : i < 16
      · simp only [h, ↓reduceIte, ↓reduceDIte]
        have hz : ∀ j : Fin 16, (Transcript.rateBlock [])[j.val]! = 0 := by decide
        exact (hz ⟨i, h⟩).symm
      · simp only [h, ↓reduceIte, ↓reduceDIte]
        have index : 16 + (i-16) = i := by omega
        let output := CompStark.Keccak.f1600 (duplexState s).lanes
        change output[i] = output[16+(i-16)]!
        rw [index]
        exact (getElem!_pos output i (by rw [fast_width]; exact bound)).symm
  · rfl

/-- Reading a three-lane sample preserves each selected output word. -/
theorem extract_three (output : Array UInt64) (width : output.size = 25) (i : Fin 3) :
    (output.extract 0 3)[i.val]! = output[i.val]! := by
  have size : (output.extract 0 3).size = 3 := by
    simp only [Array.size_extract, width]; decide
  have hi : i.val < output.size := by rw [width]; omega
  rw [getElem!_pos (output.extract 0 3) i.val (by rw [size]; exact i.isLt),
    getElem!_pos output i.val hi, Array.getElem_extract]
  simp only [Nat.zero_add]

/-- Sampling the native duplex returns the production scalar and materialized successor state. -/
theorem sample_transport (s : Transcript.State) :
    let result := sample rate (fun _ _ _ => ()) (duplexState s) 3 (by decide)
    (E.ofLimbs (Semantics.wordLane result.1[0]!)
      (Semantics.wordLane result.1[1]!) (Semantics.wordLane result.1[2]!), result.2) =
      ((Bus.squeeze s).1, duplexState (Bus.squeeze s).2) := by
  apply Prod.ext
  · let output := CompStark.Keccak.f1600 (duplexState s).lanes
    change E.ofLimbs (Semantics.wordLane (output.extract 0 3)[0]!)
      (Semantics.wordLane (output.extract 0 3)[1]!) (Semantics.wordLane (output.extract 0 3)[2]!) =
      E.ofLimbs (Semantics.wordLane output[0]!)
        (Semantics.wordLane output[1]!) (Semantics.wordLane output[2]!)
    have h0 := extract_three output (fast_width _) ⟨0, by decide⟩
    have h1 := extract_three output (fast_width _) ⟨1, by decide⟩
    have h2 := extract_three output (fast_width _) ⟨2, by decide⟩
    change (output.extract 0 3)[0]! = output[0]! at h0
    change (output.extract 0 3)[1]! = output[1]! at h1
    change (output.extract 0 3)[2]! = output[2]! at h2
    rw [h0, h1, h2]
  · exact flush_transport s

/-- A complete item fits in an available production slot without a permutation. -/
theorem absorb_four_ready (state : State rate Unit) (a b c d : UInt64)
    (h : state.pending + 4 ≤ 16) :
    let next := absorb rate (fun _ _ _ => ()) state #[a,b,c,d]
    next.lanes = (((state.lanes.set! state.pending a).set! (state.pending+1) b).set!
      (state.pending+2) c).set! (state.pending+3) d ∧ next.pending = state.pending+4 := by
  have h0 : state.pending ≠ 16 := by omega
  have h1 : state.pending+1 ≠ 16 := by omega
  have h2 : state.pending+1+1 ≠ 16 := by omega
  have h3 : state.pending+1+1+1 ≠ 16 := by omega
  simp only [absorb, absorbWith, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, absorbLaneWith,
    rate, h0, h1, h2, h3, ↓reduceIte]
  constructor <;> trivial

end LeanVmSecurity.Prover.PcsTransport
