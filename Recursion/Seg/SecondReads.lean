/-
  Recursion.Seg.SecondReads

  The doom for two digests reads the segment functions at the keys of a history.
-/

module

public import RecursionStatement.Seg.Second
public import Recursion.Seg.Reads

/-!
# The doom for two digests reads the segments at the keys

The doom for two digests at segment functions `σ` (`doomAt₂ σ`) is, after the announced sizes, a
conjunction over the candidates of the first word with their views (`formD_realB₂`), as leanVM's
(`Recursion/Seg/Support.lean`): the parts on the candidates that hold the second digest are
conjunctions over a filter of that list (`viewsAt_holding`), so over the list itself
(`allForm_filter`), and the public input for two digests tests each candidate's claims and Keccak
predicate at `σ`, which are local (`formD_pubPartB₂`). Hence `doomAt₂_congr` and, along a group,
`doomAt₂_readsKeys` (`SegmentDoomReadsKeys₂`).
-/

namespace Recursion.Seg

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open Recursion.SecondDigest
open Recursion.Doom (bindB sizesOf stackCands firstCandsWith noneB frameB sampleB CandSource
  pubPostB pubPointOf pubGuardB keccakPhaseKB)

@[expose] public section

/-! ## A filtered list -/

theorem all_filter_eq {γ : Type} (p f : γ → Bool) :
    ∀ L : List γ, (L.filter p).all f = L.all fun x ↦ !p x || f x
  | [] => rfl
  | x :: L => by
    rw [List.filter_cons, List.all_cons, ← all_filter_eq p f L]
    cases p x <;> simp

/-- **A conjunction over a filter of a list is one over the list.** -/
theorem allForm_filter {Θ γ : Type} {L : Θ → List γ} (p : γ → Bool) {A : Θ → Bool}
    (hA : AllForm (fun θ ↦ (L θ).filter p) A) : AllForm L A := by
  obtain ⟨b, f, hf⟩ := hA
  exact ⟨b, fun x ↦ !p x || f x, fun θ ↦ by rw [hf θ, all_filter_eq]⟩

section Forms

variable {prog : LeanIsaProgram} {cands : CandSource prog} {s : Sizes} {ρ : ℕ} {H : List Ev}

/-- The candidates that hold the second digest, with their views, are a filter of the
candidates with their views. -/
theorem viewsAt_holding (second : PublicInput) (σ : Segments) :
    viewsAt prog (holdingSource prog second cands) s ρ H σ =
      (viewsAt prog cands s ρ H σ).filter fun x ↦
        decide (StackHoldsSecondDigest prog s second (toI prog s x.1)) := by
  unfold viewsAt candsAt holdingSource
  rcases firstWord H with _ | W
  · rfl
  · simp only [List.filter_map]
    rfl

theorem viewsAt_holding_eq (second : PublicInput) :
    viewsAt prog (holdingSource prog second cands) s ρ H = fun σ ↦
      (viewsAt prog cands s ρ H σ).filter fun x ↦
        decide (StackHoldsSecondDigest prog s second (toI prog s x.1)) :=
  funext (viewsAt_holding second)

/-- **A doom over the candidates that hold the second digest is a doom over the candidates.** -/
theorem formD_holding (second : PublicInput) {d : Segments → List Ev → List Ev → Bool}
    (hd : FormD (viewsAt prog (holdingSource prog second cands) s ρ H) H d) :
    FormD (viewsAt prog cands s ρ H) H d := by
  rw [viewsAt_holding_eq] at hd
  exact fun h₀ l hH ↦ allForm_filter _ (hd h₀ l hH)

/-- **A history predicate over the candidates that hold the second digest is one over the
candidates.** -/
theorem formH_holding (second : PublicInput) {P : Segments → List Ev → Bool}
    (hP : FormH (viewsAt prog (holdingSource prog second cands) s ρ H) H P) :
    FormH (viewsAt prog cands s ρ H) H P := by
  rw [viewsAt_holding_eq] at hP
  exact fun h hh ↦ allForm_filter _ (hP h hh)

/-! ## The public input for two digests -/

variable (input : PublicInput₂) (cl : List Verifier.ColumnClaim)

theorem formD_pubPartB₂ (p : List E)
    {dK : Segments → List Verifier.ColumnClaim → List Ev → List Ev → Bool}
    (hK : ∀ cl', FormD (viewsAt prog cands s ρ H) H fun σ ↦ dK σ cl') :
    FormD (viewsAt prog cands s ρ H) H fun σ ↦
      pubPartB₂ σ prog s ρ (firstCandsWith (cands s ρ)) input cl p (dK σ) := by
  unfold pubPartB₂ pubPhaseB₂ pubPostB
  refine FormD.ite _ ?_ (formD_const _)
  refine formD_bindB _ (formD_frameB (formH_const _) ?_) fun pc _ ↦ ?_
  · refine formD_bindB _ formD_noneB fun _ _ ↦ ?_
    exact formD_bindB _ (formD_sampleB fun r ↦ formH_cands (local_pubPost cl _ p)) fun _ _ ↦
      formD_noneB
  · exact FormD.ite _ (hK _) (formD_const _)

theorem formD_restPubB₂ {dK : Segments → List Verifier.ColumnClaim → List Ev → List Ev → Bool}
    (hK : ∀ cl', FormD (viewsAt prog cands s ρ H) H fun σ ↦ dK σ cl') :
    FormD (viewsAt prog cands s ρ H) H fun σ ↦
      restPubB₂ σ prog s ρ (firstCandsWith (cands s ρ)) input
        (firstCandsWith (holdingSource prog input.second cands s ρ)) cl (dK σ) := by
  unfold restPubB₂
  rcases pubPointOf cl with _ | p₀
  · exact formD_const _
  · intro h₀ l hH
    exact ((formH_holding input.second (formH_pubGuardB (cands := holdingSource prog
      input.second cands) input.first cl _) h₀ ((List.prefix_append h₀ l).trans hH)).and
      (formD_pubPartB₂ input cl _ hK h₀ l hH)).congr fun _ ↦ rfl

/-! ## The Keccak reduction for two digests -/

theorem formD_keccakPartB₂
    (dS : List ColumnClaim → E × (List E → E) → List Ev → List Ev → Bool) (cl : List ColumnClaim) :
    FormD (viewsAt prog cands s ρ H) H fun σ ↦
      keccakPartB₂ σ prog s ρ (firstCandsWith (cands s ρ)) dS cl := by
  unfold keccakPartB₂ keccakPhaseKB
  dsimp only
  refine formD_bindB _ (formD_frameB (formH_const _) ?_) fun _ _ ↦ formD_const _
  refine formD_bindB _ formD_noneB fun _ _ ↦ ?_
  refine FormD.ite _ (FormD.ite _ ?_ (formD_const _)) (formD_const _)
  exact formD_bindB _ (formD_gkrKB _ _ _) fun _ _ ↦ formD_noneB

/-! ## After the announced sizes -/

theorem formD_realB₂ {dK : Segments → List Verifier.ColumnClaim → List Ev → List Ev → Bool}
    (hK : ∀ cl', FormD (viewsAt prog cands s ρ H) H fun σ ↦ dK σ cl') :
    FormD (viewsAt prog cands s ρ H) H fun σ ↦ realB₂ σ prog input cands s ρ (dK σ) := by
  unfold realB₂ restB₂
  refine formD_bindB _ (formD_holding input.second (formD_commitB input.first)) fun _ _ ↦ ?_
  refine formD_bindB _ (formD_frameB (formH_const _)
    (formD_holding input.second (formD_busTableB input.first))) fun cl' _ ↦ ?_
  exact FormD.ite _ (formD_restPubB₂ input cl' hK) (formD_const _)

end Forms

/-! ## The keys -/

section Keys

variable (prog : LeanIsaProgram)

/-- **Two segment functions that agree at the keys of a history give it the same doom for two
digests.** -/
theorem doomAt₂_congr (input : PublicInput₂) (H : List Ev) {σ σ' : Segments}
    (hk : ∀ k ∈ segmentKeys prog H, σ k.1 k.2 = σ' k.1 k.2) :
    doomAt₂ σ prog input H = doomAt₂ σ' prog input H := by
  have key : ∀ X, X <+: H →
      bindB (readAnnouncedSizes (bytecodeWords prog)) (fun _ _ ↦ false) (fun a ↦
        match sizesOf a.1 with
        | some s => realB₂ σ prog input (stackCands prog) s a.2 fun cl ↦
            keccakPartB₂ σ prog s a.2 (firstCandsWith (stackCands prog s a.2)) (fun cl y ↦
              Doom.stackedWithB (verifierLayout prog s).stackLog a.2 (Doom.stackClaims prog s cl y)
                (stackCands prog s a.2) (Doom.whirTail prog s a.2 cl y)) cl
        | none => fun _ _ ↦ false) [] X =
      bindB (readAnnouncedSizes (bytecodeWords prog)) (fun _ _ ↦ false) (fun a ↦
        match sizesOf a.1 with
        | some s => realB₂ σ' prog input (stackCands prog) s a.2 fun cl ↦
            keccakPartB₂ σ' prog s a.2 (firstCandsWith (stackCands prog s a.2)) (fun cl y ↦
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
      have hF := formD_realB₂ (prog := prog) (cands := stackCands prog) (s := s) (ρ := a.2)
        (H := (l₁ ++ l₂) ++ t) input (dK := fun σ cl ↦ keccakPartB₂ σ prog s a.2
          (firstCandsWith (stackCands prog s a.2)) (fun cl y ↦
            Doom.stackedWithB (verifierLayout prog s).stackLog a.2 (Doom.stackClaims prog s cl y)
              (stackCands prog s a.2) (Doom.whirTail prog s a.2 cl y)) cl)
        (fun cl' ↦ formD_keccakPartB₂ _ cl') ([] ++ l₁) l₂ (by simp)
      refine hF.eq ?_
      unfold viewsAt candsAt
      rcases hW : firstWord ((l₁ ++ l₂) ++ t) with _ | W
      · rfl
      · refine List.map_congr_left fun q hq ↦ ?_
        rw [view_eq_iff.2 fun k hk' ↦ hk k (mem_segmentKeys prog ha hsz hW hq hk')]
  unfold doomAt₂ leanVmWith₂ leanVmB₂
  rcases hs : (verifyExecutionClaims₂ computedBytecodeValue (bytecodeWords prog)
      (publicInputDigest input.first) (publicInputDigest input.second)).retSplit H with
    _ | ⟨u, l₁, l₂⟩
  · simp only [bindB, hs]
    exact key H (List.prefix_refl H)
  · obtain ⟨rfl, -⟩ := VerifierProgram.retSplit_eq_some_iff.1 hs
    by_cases hl₂ : l₂ = []
    · subst hl₂
      simp only [bindB, hs, List.isEmpty_nil, ↓reduceIte]
      exact key l₁ (List.prefix_append _ _)
    · have hne : l₂.isEmpty = false := by simpa using hl₂
      simp only [bindB, hs, hne, Bool.false_eq_true, ↓reduceIte]

/-- **Along the group from `h`, the doom for two digests reads the segment functions only at the
keys of `h`.** -/
theorem doomAt₂_readsKeys : SegmentDoomReadsKeys₂ :=
  fun prog input _ _ _ h' hp hn hk ↦
    doomAt₂_congr prog input h' fun k hk' ↦ hk k (segmentKeys_of_noBnd prog hp hn ▸ hk')

end Keys

end
end Recursion.Seg
