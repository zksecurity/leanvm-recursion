/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Pcs.Encoding
public import ArkLib.ProofSystem.Whir.Coding

/-! # Classical proximity lists for the WHIR knowledge certificate -/

@[expose] public section

open LeanVmSecurity.Field
namespace LeanVmSecurity.Pcs

/-- All K-valued multilinears whose interleaved encoding is close to the received word.
Classical finite enumeration fixes a duplicate-free list without a decoding-cost bound. -/
noncomputable def classicalDecoder (vars rate lanes : ℕ) (h : vars + rate ≤ 64)
    (gamma : ℝ) : Whir.ListDecoder (E := K) (encoding vars rate h) lanes := by
  classical
  exact ⟨fun word => (Finset.univ.filter fun f =>
    Whir.Close gamma word ((encoding vars rate h).interleave (RingHom.id K) f)).toList⟩

/-- Classical proximity lists satisfy the exact real Johnson bound without a row factor. -/
theorem classicalDecoder_correct (vars rate lanes : ℕ) (h : vars + rate ≤ 64)
    (sec : Whir.LevelSecurity) (valid : sec.Valid (encoding vars rate h)) :
    (classicalDecoder vars rate lanes h (Whir.radius (encoding vars rate h) sec)).Correct
      (RingHom.id K) (Whir.radius (encoding vars rate h) sec)
      (Whir.listBound (encoding vars rate h) sec) := by
  classical
  refine ⟨fun _ => Finset.nodup_toList _, ?_, ?_⟩
  · intro word f
    simp only [classicalDecoder, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_univ, true_and]
  · exact (Whir.nearbyDecoder_correct (encoding vars rate h) (RingHom.id K)
      (baseEncodingContract vars rate h valid.2.1) sec valid lanes).length_le

/-- The classical list discharges the initial-decoder contract at a final encoded level. -/
theorem classicalDecoder_last_correct (vars rate lanes queries : ℕ) (h : vars + rate ≤ 64)
    (sec : Whir.LevelSecurity) (valid : sec.Valid (encoding vars rate h)) :
    Whir.InitialDecoder.Correct (s := .last lanes vars (encoding vars rate h) queries)
      (classicalDecoder vars rate lanes h (Whir.radius (encoding vars rate h) sec)) sec :=
  classicalDecoder_correct vars rate lanes h sec valid

/-- The classical list discharges the head contract independently of the remaining schedule. -/
theorem classicalDecoder_more_correct (vars rate lanes queries : ℕ) (h : vars + rate ≤ 64)
    (rest : Whir.Schedule K vars) (sec : Whir.LevelSecurity)
    (suffixSec : Whir.SecurityParameters rest) (valid : sec.Valid (encoding vars rate h)) :
    Whir.InitialDecoder.Correct (s := .more lanes (encoding vars rate h) queries rest)
      (classicalDecoder vars rate lanes h (Whir.radius (encoding vars rate h) sec))
      (sec, suffixSec) :=
  classicalDecoder_correct vars rate lanes h sec valid

end LeanVmSecurity.Pcs
