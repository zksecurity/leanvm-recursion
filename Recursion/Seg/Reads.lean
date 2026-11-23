/-
  Recursion.Seg.Reads

  The doom at two segment functions reads them only at the keys of the history, and along a group
  only at the keys of its boundary.
-/

module

public import Recursion.Seg.Keys

/-!
# The doom reads the segments at the keys

`doomAt_congr`: two segment functions that agree at the keys of a history give it the same doom.
After the announced sizes, the doom is `realB` at the announced sizes, a conjunction over the
candidates of the first word with their views (`formD_realB`); the views agree where the segment
functions agree at the candidates' keys (`view_eq_iff`), which are among the history's
(`mem_segmentKeys`). Before the announced sizes the doom does not read them.
`doomAt_readsKeys`: along the group from `h`, the keys are those of `h`
(`segmentKeys_of_noBnd`).
-/

namespace Recursion.Seg

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open Recursion.Doom (bindB sizesOf stackCands firstCandsWith noneB keccakPartB realB leanVmB
  doomFrom leanVmWith)

@[expose] public section

variable (prog : LeanIsaProgram)

theorem mem_candKeys {s : Sizes} {L : List (Column (verifierLayout prog s).stackLog)}
    {q : Column (verifierLayout prog s).stackLog} (hq : q ∈ L) {k : Fin 2 × KeccakState}
    (hk : k ∈ rowKeys prog s q) : k ∈ candKeys prog s L := by
  induction L with
  | nil => simp at hq
  | cons q' L ih =>
    unfold candKeys at ih ⊢
    rw [List.foldr_cons, Finset.mem_union]
    rcases List.mem_cons.1 hq with rfl | hq
    · exact .inl hk
    · exact .inr (ih hq)

/-- After the announced sizes and the first word, the keys of a history are those of the
candidates of the first word. -/
theorem segmentKeys_eq {H : List Ev} {a : Verifier.Layout × ℕ} {s : Sizes} {W : Word}
    (ha : announcedOf prog H = some a) (hs : sizesOf a.1 = some s) (hW : firstWord H = some W) :
    segmentKeys prog H = candKeys prog s (stackCands prog s a.2 W) := by
  simp only [segmentKeys, ha, Option.bind_some, hs, hW, Option.map_some, Option.getD_some]

/-- The keys of a candidate of the first word, at the announced sizes, are keys of the
history. The candidate list is generalized before the membership is closed: a term elaborated at
the type `k ∈ candKeys prog s (stackCands prog s a.2 W)` reduces the list. -/
theorem mem_segmentKeys {H : List Ev} {a : Verifier.Layout × ℕ} {s : Sizes} {W : Word}
    (ha : announcedOf prog H = some a) (hs : sizesOf a.1 = some s) (hW : firstWord H = some W)
    {q : Column (verifierLayout prog s).stackLog} (hq : q ∈ stackCands prog s a.2 W)
    {k : Fin 2 × KeccakState} (hk : k ∈ rowKeys prog s q) : k ∈ segmentKeys prog H := by
  rw [segmentKeys_eq prog ha hs hW]
  generalize stackCands prog s a.2 W = L at hq ⊢
  exact mem_candKeys prog hq hk

/-- **Two segment functions that agree at the keys of a history give it the same doom.** -/
theorem doomAt_congr (input : PublicInput) (H : List Ev) {σ σ' : Segments}
    (hk : ∀ k ∈ segmentKeys prog H, σ k.1 k.2 = σ' k.1 k.2) :
    doomAt σ prog input H = doomAt σ' prog input H := by
  have key : ∀ X, X <+: H →
      bindB (readAnnouncedSizes (bytecodeWords prog)) (fun _ _ ↦ false) (fun a ↦
        match sizesOf a.1 with
        | some s => realB σ prog input (stackCands prog) s a.2 fun cl ↦
            keccakPartB σ prog s a.2 (firstCandsWith (stackCands prog s a.2)) (fun cl y ↦
              Doom.stackedWithB (verifierLayout prog s).stackLog a.2 (Doom.stackClaims prog s cl y)
                (stackCands prog s a.2) (Doom.whirTail prog s a.2 cl y)) cl
        | none => fun _ _ ↦ false) [] X =
      bindB (readAnnouncedSizes (bytecodeWords prog)) (fun _ _ ↦ false) (fun a ↦
        match sizesOf a.1 with
        | some s => realB σ' prog input (stackCands prog) s a.2 fun cl ↦
            keccakPartB σ' prog s a.2 (firstCandsWith (stackCands prog s a.2)) (fun cl y ↦
              Doom.stackedWithB (verifierLayout prog s).stackLog a.2 (Doom.stackClaims prog s cl y)
                (stackCands prog s a.2) (Doom.whirTail prog s a.2 cl y)) cl
        | none => fun _ _ ↦ false) [] X := by
    intro X hX
    rcases hs : (readAnnouncedSizes (bytecodeWords prog)).retSplit X with _ | ⟨a, l₁, l₂⟩
    · simp only [bindB, hs]
    · by_cases hl₂ : l₂ = []
      · simp only [bindB, hs, hl₂, List.isEmpty_nil, ↓reduceIte]
      have hne : l₂.isEmpty = false := by simpa using hl₂
      simp only [bindB, hs, hne, Bool.false_eq_true, ↓reduceIte]
      rcases hsz : sizesOf a.1 with _ | s
      · rfl
      dsimp only
      obtain ⟨rfl, -⟩ := VerifierProgram.retSplit_eq_some_iff.1 hs
      obtain ⟨t, rfl⟩ := hX
      have ha : announcedOf prog ((l₁ ++ l₂) ++ t) = some a := by
        rw [announcedOf, VerifierProgram.retSplit_append t hs]
        rfl
      have hF := formD_realB (prog := prog) (cands := stackCands prog) (s := s) (ρ := a.2)
        (H := (l₁ ++ l₂) ++ t) input (dK := fun σ cl ↦ keccakPartB σ prog s a.2
          (firstCandsWith (stackCands prog s a.2)) (fun cl y ↦
            Doom.stackedWithB (verifierLayout prog s).stackLog a.2 (Doom.stackClaims prog s cl y)
              (stackCands prog s a.2) (Doom.whirTail prog s a.2 cl y)) cl)
        (fun cl' ↦ formD_keccakPartB _ cl') ([] ++ l₁) l₂ (by simp)
      refine hF.eq ?_
      unfold viewsAt candsAt
      rcases hW : firstWord ((l₁ ++ l₂) ++ t) with _ | W
      · rfl
      · refine List.map_congr_left fun q hq ↦ ?_
        rw [view_eq_iff.2 fun k hk' ↦ hk k (mem_segmentKeys prog ha hsz hW hq hk')]
  unfold doomAt leanVmWith doomFrom leanVmB
  rcases hs : (verifyExecutionClaims computedBytecodeValue (bytecodeWords prog)
      (publicInputDigest input)).retSplit H with _ | ⟨u, l₁, l₂⟩
  · simp only [bindB, hs]
    exact key H (List.prefix_refl H)
  · obtain ⟨rfl, -⟩ := VerifierProgram.retSplit_eq_some_iff.1 hs
    by_cases hl₂ : l₂ = []
    · subst hl₂
      simp only [bindB, hs, List.isEmpty_nil, ↓reduceIte]
      exact key l₁ (List.prefix_append _ _)
    · have hne : l₂.isEmpty = false := by simpa using hl₂
      simp only [bindB, hs, hne, Bool.false_eq_true, ↓reduceIte]

/-- **Along the group from `h`, the doom reads the segment functions only at the keys of `h`.** -/
theorem doomAt_readsKeys : SegmentDoomReadsKeys :=
  fun prog input _ _ _ h' hp hn hk ↦
    doomAt_congr prog input h' fun k hk' ↦ hk k (segmentKeys_of_noBnd prog hp hn ▸ hk')

end
end Recursion.Seg
