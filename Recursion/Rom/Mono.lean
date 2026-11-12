/-
  Recursion.Rom.Mono

  More answers keep an accepting run: the compiled run, the seeded verifier and the extracted
  history under larger answer tables.
-/

module

public import Recursion.Rom.Listed
public import LeanVM.Protocol.Compile.Rom.Final

/-!
# More answers keep a run

A run in `Option` stops at a missing answer; with more answers it is the same run. leanVM proves
this for climbs and openings (`climb_mono`, `openOne_mono`); here for the sponge (`absorb_mono`,
`squeeze_mono`), the compiled run (`runWithHash_mono`), the seeded verifier's acceptance
(`accepted_mono`) and, with the hash answers fixed, the extracted history
(`extractedHistory_mono`).
-/

namespace Recursion.Rom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom

@[expose] public section

/- The enumerations of `Digest` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

variable {H H' : Bytes → Option Digest} {F F' : KeccakState → Option KeccakState}

theorem absorb_mono (hF : ∀ s u, F s = some u → F' s = some u) {sp sp' : Sponge} {x : E}
    {tag : ℕ} (h : Compile.absorb (m := Option) F sp x tag = some sp') :
    Compile.absorb (m := Option) F' sp x tag = some sp' := by
  rw [absorb_option] at h ⊢
  split at h <;> split
  · obtain ⟨u, hu, rfl⟩ := h
    exact ⟨u, hF _ _ hu, rfl⟩
  · contradiction
  · contradiction
  · exact h

theorem squeeze_mono (hF : ∀ s u, F s = some u → F' s = some u) {sp : Sponge} {r : E × Sponge}
    (h : squeeze (m := Option) F sp = some r) : squeeze (m := Option) F' sp = some r := by
  rw [squeeze_option] at h ⊢
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨u, hF _ _ hu, rfl⟩

/-- **More answers keep a compiled run.** -/
theorem runWithHash_mono (hH : ∀ x v, H x = some v → H' x = some v)
    (hF : ∀ s u, F s = some u → F' s = some u) {α : Type} :
    ∀ (p : VerifierProgram α) (s : VerifierProgramState) {r : α × VerifierProgramState},
      runWithHash (m := Option) H F p s = some (some r) →
        runWithHash (m := Option) H' F' p s = some (some r)
  | .ret a, s, r, h => h
  | .fail, s, r, h => by simp [runWithHash, pure] at h
  | .read k, s, r, h => by
    simp only [runWithHash] at h ⊢
    split at h
    · simp [pure] at h
    · simp only [bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨sp, hsp, h⟩ := h
      exact ⟨sp, absorb_mono hF hsp, runWithHash_mono hH hF _ _ h⟩
  | .sample k, s, r, h => by
    simp only [runWithHash, bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨q, hq, h⟩ := h
    exact ⟨q, squeeze_mono hF hq, runWithHash_mono hH hF _ _ h⟩
  | .grind bits k, s, r, h => by
    simp only [runWithHash] at h ⊢
    split at h
    · simp [pure] at h
    · simp only [bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨sp, hsp, q, hq, h⟩ := h
      refine ⟨sp, absorb_mono hF hsp, q, squeeze_mono hF hq, ?_⟩
      split at h
      · rename_i hp
        simp only [hp, ↓reduceIte]
        exact runWithHash_mono hH hF _ _ h
      · simp [pure] at h
  | .commit height width k, s, r, h => by
    simp only [runWithHash] at h ⊢
    split at h
    · simp only [bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨sp0, h0, sp1, h1, h⟩ := h
      refine ⟨sp0, absorb_mono hF h0, sp1, absorb_mono hF h1, ?_⟩
      split at h
      · exact runWithHash_mono hH hF _ _ h
      · simp [pure] at h
    · simp [pure] at h
  | .query i ps k, s, r, h => by
    simp only [runWithHash] at h ⊢
    split at h
    · simp only [bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨o, ho, h⟩ := h
      rcases o with _ | rows
      · simp [pure] at h
      · exact ⟨some rows, openPhase_moves (fun _ _ h ↦ openOne_mono hH h) _ _ ho,
          runWithHash_mono hH hF _ _ h⟩
    · simp [pure] at h

theorem hsRun_mono (hH : ∀ x v, H x = some v → H' x = some v) :
    ∀ (fs : List (List Digest → Bytes)) (ds : List Digest) {ds' : List Digest},
      Seed.hsRun (m := Option) H fs ds = some ds' → Seed.hsRun (m := Option) H' fs ds = some ds'
  | [], _, _, h => h
  | f :: fs, ds, _, h => by
    simp only [Seed.hsRun, bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨d, hd, h⟩ := h
    exact ⟨d, hH _ _ hd, hsRun_mono hH fs _ h⟩

theorem seedRun_mono (hH : ∀ x v, H x = some v → H' x = some v)
    (hF : ∀ s u, F s = some u → F' s = some u) {σ : Seed} {seed : KeccakState}
    (h : σ.run (m := Option) H F = some seed) : σ.run (m := Option) H' F' = some seed := by
  simp only [Seed.run, bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨ds, hds, h⟩ := h
  exact ⟨ds, hsRun_mono hH _ _ hds, hF _ _ h⟩

/-- **More answers keep an accepted proof.** -/
theorem accepted_mono (hH : ∀ x v, H x = some v → H' x = some v)
    (hF : ∀ s u, F s = some u → F' s = some u) {σ : Seed} {P : VerifierProgram Bool} {π : Proof}
    (h : Rom.verify H F σ P π = some true) : Rom.verify H' F' σ P π = some true := by
  simp only [Rom.verify, bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨seed, hs, h⟩ := h
  refine ⟨seed, seedRun_mono hH hF hs, ?_⟩
  simp only [runProofWithHash, bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨o, ho, h⟩ := h
  rcases o with _ | r
  · simp [pure] at h
  · exact ⟨some r, runWithHash_mono hH hF _ _ ho, h⟩

/-- More permutation answers keep a run with its history. -/
theorem xrun_mono (hF : ∀ s u, F s = some u → F' s = some u) {α : Type} :
    ∀ (p : VerifierProgram α) (s : VerifierProgramState) (h : List Ev)
      {r : α × VerifierProgramState × List Ev},
      xrun H F p s h = some r → xrun H F' p s h = some r
  | .ret a, s, h, r, hx => hx
  | .fail, s, h, r, hx => by simp [xrun] at hx
  | .read k, s, h, r, hx => by
    simp only [xrun] at hx ⊢
    split at hx
    · simp at hx
    · simp only [Option.bind_eq_some_iff] at hx ⊢
      obtain ⟨sp, hsp, hx⟩ := hx
      exact ⟨sp, absorb_mono hF hsp, xrun_mono hF _ _ _ hx⟩
  | .sample k, s, h, r, hx => by
    simp only [xrun, Option.bind_eq_some_iff] at hx ⊢
    obtain ⟨q, hq, hx⟩ := hx
    exact ⟨q, squeeze_mono hF hq, xrun_mono hF _ _ _ hx⟩
  | .grind bits k, s, h, r, hx => by
    simp only [xrun] at hx ⊢
    split at hx
    · simp at hx
    · simp only [Option.bind_eq_some_iff] at hx ⊢
      obtain ⟨sp, hsp, q, hq, hx⟩ := hx
      refine ⟨sp, absorb_mono hF hsp, q, squeeze_mono hF hq, ?_⟩
      split at hx
      · rename_i hp
        simp only [hp, ↓reduceIte]
        exact xrun_mono hF _ _ _ hx
      · simp at hx
  | .commit height width k, s, h, r, hx => by
    simp only [xrun] at hx ⊢
    split at hx
    · simp only [Option.bind_eq_some_iff] at hx ⊢
      obtain ⟨sp0, h0, sp1, h1, hx⟩ := hx
      refine ⟨sp0, absorb_mono hF h0, sp1, absorb_mono hF h1, ?_⟩
      split at hx
      · exact xrun_mono hF _ _ _ hx
      · simp at hx
    · simp at hx
  | .query i ps k, s, h, r, hx => by
    simp only [xrun] at hx ⊢
    split at hx
    · split at hx
      · exact xrun_mono hF _ _ _ hx
      · simp at hx
    · simp at hx

/-- **More permutation answers keep the extracted history of an accepted proof.** -/
theorem extractedHistory_mono (hF : ∀ s u, F s = some u → F' s = some u) {σ : Seed}
    {P : VerifierProgram Bool} {π : Proof} (h : Rom.verify H F σ P π = some true) :
    extractedHistory H F σ P π = extractedHistory H F' σ P π := by
  obtain ⟨seed, s, hs, hx⟩ := xrun_of_verify h
  have hs' := seedRun_mono (H' := H) (fun _ _ h ↦ h) hF hs
  have hx' := xrun_mono hF _ _ _ hx
  have hx2 := hx
  unfold extractedHistory at hx2 hx'
  unfold extractedHistory extractedFrom
  rw [hs, hs']
  simp only [hx2, hx']

end
end Recursion.Rom
