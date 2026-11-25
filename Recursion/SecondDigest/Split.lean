/-
  Recursion.SecondDigest.Split

  Where a run of the verifier with a second public digest sits in its computed doom: in the front,
  where the doom is a conjunction over the first word's candidates, or in the stacked opening's
  WHIR opening; and the density of its bad challenges.
-/

module

public import Recursion.SecondDigest.Front
public import Recursion.Density
public import RecursionStatement.Seg.Second

/-!
# The front and the opening, for two digests

The computed doom `leanVmWith₂ σ` at segment functions `σ` has the nest of leanVM's
(`Recursion.Density.Nest`) phase by phase: the candidates that hold the second digest are the
source's candidates filtered by a test of the stack (`formD_holding`), so a conjunction over them
is one over the source's (`splitD_keccakPart₂`, `splitD_pubPart₂`, `splitD_restPub₂`,
`splitD_rest₂`, `splitD_real₂`). So every run is in the front or in the opening (`doom_split₂`),
and at a constant source `leanVmWith₂ σ` decides `frontSpec₂ σ` (`decides_frontSpecWith₂`). It is a
computed doom of the verifier with its doom at `σ` (`computedDoomAt₂`), and at Keccak's segments of
the verifier with its certificate's doom, which it is on reachable histories (`leanVmWith₂_iff`,
`secondDigestComputedDoom`).

**`badChallengesRareAt₂`**: the density of the bad challenges of the verifier with a second public
digest with its doom at any segment functions `σ` (`computedDoomAt₂`, `Seg.seededAt₂`), and
**`secondDigestBadChallengesRare`** with the doom of its certificate
(`secondDigestComputedDoom`).
-/

namespace Recursion.SecondDigest

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open Recursion.Doom Recursion.Density

@[expose] public section

/-! ## A filtered source -/

theorem all_filter {γ : Type} (p f : γ → Bool) :
    ∀ L : List γ, (L.filter p).all f = L.all fun q ↦ !p q || f q
  | [] => rfl
  | q :: L => by
    rw [List.filter_cons, List.all_cons, ← all_filter p f L]
    cases p q <;> simp

section Filter

variable {prog : LeanIsaProgram} {s : Sizes} {ρ : ℕ} (second : PublicInput)

/-- **A doom over the source's candidates that hold the second digest** is a doom over the
source's. -/
theorem formD_holding {d : SourceTail prog → List Ev → List Ev → Bool}
    (hd : FormD (fun o ↦ holdingSource prog second o.1 s ρ) d) : FormD (rdAt prog s ρ) d := by
  intro h₀ l
  obtain ⟨b, f, H⟩ := hd h₀ l
  refine ⟨b, fun q ↦ !decide (StackHoldsSecondDigest prog s second (toI prog s q)) || f q,
    fun i h₀' l' r W h0 hl hW ↦ ?_⟩
  rw [H i h₀' l' r W h0 hl hW]
  simp only [holdingSource, all_filter, rdAt]

/-- **A history predicate over the source's candidates that hold the second digest** is one over
the source's. -/
theorem formH_holding {g : SourceTail prog → List Ev → Bool}
    (hg : FormH (fun o ↦ holdingSource prog second o.1 s ρ) g) : FormH (rdAt prog s ρ) g := by
  intro h
  obtain ⟨b, f, H⟩ := hg h
  refine ⟨b, fun q ↦ !decide (StackHoldsSecondDigest prog s second (toI prog s q)) || f q,
    fun i h' r W hs hW ↦ ?_⟩
  rw [H i h' r W hs hW]
  simp only [holdingSource, all_filter, rdAt]

end Filter

/-! ## The nest -/

section Nest

variable (σ : Segments) (prog : LeanIsaProgram) (s : Sizes) (ρ : ℕ) (input : PublicInput₂)

/-- What follows the public input for two digests, from the source and with the tail of `o`. -/
noncomputable abbrev keccakAt₂ (o : SourceTail prog) (cl : List ColumnClaim) :
    List Ev → List Ev → Bool :=
  keccakPartB₂ σ prog s ρ (firstCandsWith (o.1 s ρ)) (stackedAt prog s ρ o) cl

theorem formD_pubPhaseB₂ (cl : List ColumnClaim) (p : List E) :
    FormD (rdAt prog s ρ) fun o ↦
      pubPhaseB₂ σ prog s (firstCandsWith (o.1 s ρ)) input cl p := by
  unfold pubPhaseB₂ pubPostB
  repeat
    with_reducible
      first
      | exact formH_firstCandsWith _
      | form_step

/-- **The Keccak reduction for two digests, ring switching and the stacked opening.** -/
theorem splitD_keccakPart₂ (cl : List ColumnClaim) :
    SplitD prog s ρ (keccakProg (prog := prog) (s := s) (ρ := ρ) cl)
      fun o ↦ keccakAt₂ σ prog s ρ o cl := by
  unfold keccakAt₂ keccakPartB₂
  exact splitD_bindB _ _ (formD_stackShape (formD_keccakPhaseKB σ prog s cl))
    fun r _ _ ↦
    (splitD_ite_false (splitD_ringPart prog s ρ r.1 r.2.1 r.2.2)).ne

/-- **The public input for two digests at a point, then the Keccak reduction.** -/
theorem splitD_pubPart₂ (cl : List ColumnClaim) (p : List E) :
    SplitD prog s ρ (pubProg₂ (prog := prog) (s := s) (ρ := ρ) input cl)
      fun o ↦ pubPartB₂ σ prog s ρ (firstCandsWith (o.1 s ρ)) input cl p
        (keccakAt₂ σ prog s ρ o) := by
  unfold pubPartB₂
  exact splitD_ite_false (splitD_bindB _ _ (formD_stackShape
    (formD_pubPhaseB₂ σ prog s ρ input cl p))
    fun pc _ _ ↦ (splitD_ite_false (splitD_keccakPart₂ σ prog s ρ (cl ++ pc))).ne)

/-- **The public input for two digests at the table point, then the Keccak reduction.** -/
theorem splitD_restPub₂ (cl : List ColumnClaim) :
    SplitD prog s ρ (pubProg₂ (prog := prog) (s := s) (ρ := ρ) input cl)
      fun o ↦ restPubB₂ σ prog s ρ (firstCandsWith (o.1 s ρ)) input
        (firstCandsWith (holdingSource prog input.second o.1 s ρ)) cl (keccakAt₂ σ prog s ρ o) := by
  unfold restPubB₂ pubGuardB
  rcases pubPointOf cl with _ | p₀
  · exact fun h₀ l ↦ .inl (formD_false h₀ l)
  · dsimp only
    exact splitD_andH (formH_and (formH_and (formH_const _ fun _ _ _ ↦ rfl)
      (formH_holding input.second (formH_pubPreB σ prog s cl input.first _)))
      (formH_stackShapeB _ _))
      (splitD_pubPart₂ σ prog s ρ input cl _)

/-- **The bus phase and the table sumcheck, then the public input for two digests.** -/
theorem splitD_rest₂ :
    SplitD prog s ρ ((verifyBusBalance computedBytecodeValue (verifierLayout prog s)).bind fun bus ↦
        (tablePhaseClaims (verifierLayout prog s) bus).bind fun cl ↦
          pubProg₂ (prog := prog) (s := s) (ρ := ρ) input cl)
      fun o ↦ restB₂ σ prog input o.1 s ρ (keccakAt₂ σ prog s ρ o) := by
  refine splitD_congr (VerifierProgram.bind_assoc _ _ _) ?_
  unfold restB₂
  exact splitD_bindB _ _ (formD_stackShape (formD_holding input.second
    (formD_map (φ := fun q _ ↦ toI prog s q) (formD_busTableB σ prog s input.first))))
    fun cl _ _ ↦ (splitD_ite_false (splitD_restPub₂ σ prog s ρ input cl)).ne

/-- **The stack's root, then the rest**: the opening's prefix holds the stack's root. -/
theorem splitD_real₂ :
    ∀ h₀ l, FormAt (rdAt prog s ρ)
      (fun o ↦ realB₂ σ prog input o.1 s ρ (keccakAt₂ σ prog s ρ o)) h₀ l ∨
      ∃ m, TailAtM prog s ρ (veBody₂ (publicInputDigest input.first)
          (publicInputDigest input.second) (verifierLayout prog s) ρ)
        (fun o ↦ realB₂ σ prog input o.1 s ρ (keccakAt₂ σ prog s ρ o)) h₀ l m ∧
        (firstWord (l.take m)).isSome := by
  intro h₀ l
  have hS : FormD (rdAt prog s ρ) fun o ↦
      commitB σ prog input.first (holdingSource prog input.second o.1)
        (verifierLayout prog s, ρ) :=
    formD_holding input.second
      (formD_commitB σ prog input.first (cands := fun o : SourceTail prog ↦
        holdingSource prog input.second o.1) s ρ)
  unfold realB₂
  rcases hs : (commitStack (verifierLayout prog s).stackLog ρ).retSplit l with _ | ⟨u, l₁, l₂⟩
  · exact .inl (formAt_bindB_none hs (hS h₀ l))
  · by_cases hl₂ : l₂ = []
    · subst hl₂
      exact .inl (formAt_bindB_nil hs (hS h₀ l₁))
    · obtain ⟨hl, ha⟩ := VerifierProgram.retSplit_eq_some_iff.1 hs
      rcases splitD_rest₂ σ prog s ρ input (h₀ ++ l₁) l₂ with hf | ⟨m, ht⟩
      · exact .inl (formAt_bindB_cons hs hl₂ hf)
      · refine .inr ⟨_, tailAtM_bindB_cons hs ht, ?_⟩
        obtain ⟨level, rest, W, -, rfl⟩ := commitStack_after_ret ha
        rw [hl, take_add_of_append]
        simp [firstWord, commits]

end Nest

/-! ## Every run is in the front or in the opening -/

section Split

variable (σ : Segments) (prog : LeanIsaProgram) (input : PublicInput₂)

theorem shapedHist_take_of_reachable₂ {h : List Ev} (hr : (programOf₂ prog input).Reachable h)
    (k : ℕ) : ShapedHist (h.take k) := by
  have hs := shapedHist_of_reach (VerifierProgram.reach_nil_iff.2 hr)
    (by simp [ShapedHist, commits])
  rw [List.nil_append, ← List.take_append_drop k h, shapedHist_append] at hs
  exact hs.1

/-- **Where the program follows the history, the doom is the one after the announced sizes**: the
verifier's run has not returned before the history's end. -/
theorem leanVmWith₂_eq (cands : CandSource prog) (tail : DoomTail prog) {h : List Ev}
    (hne : (programOf₂ prog input).after h ≠ none) :
    leanVmWith₂ σ prog input cands tail h =
      bindB (readAnnouncedSizes (bytecodeWords prog)) (fun _ _ ↦ false)
        (fun a ↦ match sizesOf a.1 with
          | some s =>
            realB₂ σ prog input cands s a.2 (keccakAt₂ σ prog s a.2 (cands, tail))
          | none => fun _ _ ↦ false) [] h := by
  unfold leanVmWith₂ leanVmB₂
  rcases hs : (verifyExecutionClaims₂ computedBytecodeValue (bytecodeWords prog)
      (publicInputDigest input.first) (publicInputDigest input.second)).retSplit h with
    _ | ⟨u, l₁, l₂⟩
  · simp only [bindB, hs]
    rfl
  · obtain ⟨rfl, ha⟩ := VerifierProgram.retSplit_eq_some_iff.1 hs
    rcases l₂ with _ | ⟨e, l₂⟩
    · simp only [List.append_nil] at hs ⊢
      simp only [bindB, hs, List.isEmpty_nil, ↓reduceIte]
      rfl
    · exfalso
      apply hne
      rw [programOf₂, leanVmProgram₂_eq, VerifierProgram.after_bind_append _ ha]
      cases e <;> rfl

/-- **Every run is in the front or in the opening.** -/
theorem doom_split₂ (h : List Ev) (hr : (programOf₂ prog input).Reachable h) :
    FrontAtD prog (programOf₂ prog input) (leanVmWith₂ σ prog input) h ∨
      TailAtD prog (programOf₂ prog input) (leanVmWith₂ σ prog input) h := by
  have hreach := VerifierProgram.reach_nil_iff.2 hr
  have hne : (programOf₂ prog input).after h ≠ none := after_ne_none_of_reach hreach
  have hne' : ∀ h', SameH h h' → (programOf₂ prog input).after h' ≠ none := fun h' hs ↦ by
    rwa [← after_sameH hs]
  rcases hs : (readAnnouncedSizes (bytecodeWords prog)).retSplit h with _ | ⟨a, la, l₂⟩
  · refine .inl (.inl fun c t h' hs' ↦ ?_)
    rw [leanVmWith₂_eq σ prog input c t (hne' h' hs')]
    simp only [bindB, retSplit_none_sameH hs' _ hs]
  · obtain ⟨hl, ha⟩ := VerifierProgram.retSplit_eq_some_iff.1 hs
    by_cases hl₂ : l₂ = []
    · subst hl₂
      rw [List.append_nil] at hl
      subst hl
      refine .inl (.inl fun c t h' hs' ↦ ?_)
      rw [leanVmWith₂_eq σ prog input c t (hne' h' hs')]
      simp only [bindB, retSplit_nil_sameH hs hs', List.isEmpty_nil, ↓reduceIte]
    · obtain ⟨s, hg⟩ := good_of_readSizes prog ha
      have hsz : sizesOf a.1 = some s := sizesOf_good hg
      have hadm : Whir.Admissible (verifierLayout prog s).stackLog a.2 := by
        rw [← hg.1]
        exact hg.2.2.1
      -- The doom at a history whose announced sizes are alike is the doom after them.
      have hval : ∀ c t h', (programOf₂ prog input).after h' ≠ none →
          SameH la (h'.take la.length) → la.length < h'.length →
          leanVmWith₂ σ prog input c t h' =
            realB₂ σ prog input c s a.2 (keccakAt₂ σ prog s a.2 (c, t))
            (h'.take la.length) (h'.drop la.length) := by
        intro c t h' hn h1 hlen
        rw [leanVmWith₂_eq σ prog input c t hn]
        have hs' : (readAnnouncedSizes (bytecodeWords prog)).retSplit h' =
            some (a, h'.take la.length, h'.drop la.length) :=
          VerifierProgram.retSplit_eq_some_iff.2
            ⟨(List.take_append_drop _ _).symm, by rw [← after_sameH h1]; exact ha⟩
        have hne₂ : (h'.drop la.length).isEmpty = false := by
          rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, List.length_drop]
          omega
        simp only [bindB, hs', hne₂, Bool.false_eq_true, ↓reduceIte, hsz, List.nil_append]
      -- The run of `veBody` after the announced sizes.
      have hvb : (veBody₂ (publicInputDigest input.first) (publicInputDigest input.second) a.1 a.2).Reach la l₂ := by
        have h0 := hreach
        rw [programOf₂, leanVmProgram₂_eq] at h0
        have h1 := reach_of_reach_bind_const h0
        rw [verifyExecution₂_eq] at h1
        simpa using (VerifierProgram.reach_of_reach_bind_of_retSplit h1 hs).2
      rcases splitD_real₂ σ prog s a.2 input la l₂ with ⟨b, f, H⟩ |
          ⟨m, ⟨hm, cl, y, ρ', b, f, hafter, hml, H⟩, hfw⟩
      · refine .inl (.inr ⟨s, a.2, b, f, ?_, fun _ ↦ hadm, fun c t h' W hs' hW ↦ ?_⟩)
        · -- The stack's root is the first event after the announced sizes.
          rw [hl]
          refine isSome_firstWord_append_left la ?_
          rcases hcs : (commitStack a.1.stackLog a.2).retSplit l₂ with _ | ⟨u, lc, lr⟩
          · rcases commitStack_reach (VerifierProgram.reach_of_reach_bind hvb hcs) with
              h0 | ⟨ht, w, W, h0⟩
            · exact absurd h0 hl₂
            · simp [h0, firstWord, commits]
          · obtain ⟨rfl, hc⟩ := VerifierProgram.retSplit_eq_some_iff.1 hcs
            obtain ⟨level, rest, W, -, rfl⟩ := commitStack_after_ret hc
            simp [firstWord, commits]
        · rw [hl] at hs'
          obtain ⟨h1, h2, h3⟩ := hs'.split
          rw [hval c t h' (hne' h' (hl ▸ hs')) h1 (by
            have := hs'.length_eq
            simp only [List.length_append] at this
            have : 0 < l₂.length := List.length_pos_iff.2 hl₂
            omega)]
          exact H (c, t) _ _ [] W h1 h2 (by rw [List.append_nil, ← h3]; exact hW)
      · -- The tail: the event `k` is the opening's first.
        have hlay := hg.1
        set k := la.length + m with hk
        have htk : h.take k = la ++ l₂.take m := by rw [hl, take_add_of_append]
        have hkl : k < h.length := by
          rw [hl, List.length_append]
          omega
        have hvk : (verifyExecutionClaims₂ computedBytecodeValue (bytecodeWords prog)
            (publicInputDigest input.first) (publicInputDigest input.second)).after (h.take k) =
              some (whirAt prog s a.2 cl y ρ') := by
          rw [verifyExecution₂_eq, htk, VerifierProgram.after_bind_append _ ha, hlay]
          exact hafter
        have hpk : (programOf₂ prog input).after (h.take k) =
            some ((whirAt prog s a.2 cl y ρ').bind fun _ ↦ .ret true) := by
          rw [programOf₂, leanVmProgram₂_eq]
          exact VerifierProgram.after_bind_of_after _ _ _ hvk
        have hpk' : ∀ h', SameH (h.take k) (h'.take k) → (programOf₂ prog input).after h' =
            ((whirAt prog s a.2 cl y ρ').after (h'.drop k)).map (·.bind fun _ ↦ .ret true) := by
          intro h' hpre
          conv_lhs => rw [← List.take_append_drop k h']
          rw [VerifierProgram.after_append, ← after_sameH hpre, hpk, Option.bind_some,
            after_bind_const_ret]
        have hreach' : ∀ h', SameH (h.take k) (h'.take k) → (programOf₂ prog input).Reachable h' →
            (whirAt prog s a.2 cl y ρ').Reach (h'.take k) (h'.drop k) := by
          intro h' hpre hr'
          have := reach_after (VerifierProgram.reach_nil_iff.2 hr')
            (List.take_append_drop k h').symm (by rw [← after_sameH hpre]; exact hpk)
          exact reach_of_reach_bind_const (by simpa using this)
        refine .inr ⟨s, a.2, cl, y, ρ', k, b, f, hkl, ?_, ?_,
          fun _ ↦ ⟨hadm, openingClaims_multiaffine _ y cl hml⟩,
          fun h' hpre hlen ↦ ⟨?_, hpk' h' hpre,
            fun hr' ↦ ⟨hreach' h' hpre hr', shapedHist_take_of_reachable₂ prog input hr' k⟩⟩⟩
        · rw [htk]
          exact isSome_firstWord_append_left la hfw
        · -- The opening's head is a read.
          have hw := after_ne_none_of_reach (hreach' h (sameH_refl _) hr)
          obtain ⟨kr, hkr⟩ := verifyWhirT_read hadm (batchedT (stackClaims prog s cl y) ρ')
            (batchedW (stackClaims prog s cl y) ρ')
          rcases hd : h.drop k with _ | ⟨e, rest⟩
          · have := congrArg List.length hd
            simp only [List.length_drop, List.length_nil] at this
            omega
          · rw [hd, ← List.singleton_append, VerifierProgram.after_append] at hw
            have hk' : h[k]? = some e := by
              have h0 : (h.drop k)[0]? = some e := by rw [hd]; rfl
              rwa [List.getElem?_drop, Nat.add_zero] at h0
            cases e with
            | read x => exact ⟨x, hk'⟩
            | _ => exact absurd (by simp [whirAt, hkr, VerifierProgram.after]) hw
        · -- The doom where the program follows the history.
          intro hn c t W hW
          rw [htk] at hpre
          obtain ⟨h1, h2, -⟩ := hpre.split
          rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take,
            Nat.add_sub_cancel_left] at *
          rw [hval c t h' hn h1 (by omega)]
          have H' := H (c, t) _ _ [] W h1 h2 (by simp only [List.length_drop]; omega) (by
            rw [List.append_nil, List.take_append_drop]; exact hW)
          dsimp only at H'
          rw [H', ← List.take_add, List.drop_drop, ← hk]


end Split

/-! ## The density of the bad challenges -/

/-- **The computed doom of the verifier with a second public digest at `σ`** is a computed doom of
the verifier with its doom at `σ`. -/
theorem computedDoomAt₂ (σ : Segments) (prog : LeanIsaProgram) (input : PublicInput₂) :
    ComputedDoom (Seg.seededAt₂ σ prog input) (leanVmWith₂ σ prog input) where
  dm_iff _ _ := Iff.rfl
  doom_nil h := by
    change leanVmWith₂ σ prog input (stackCands prog) (whirTail prog) [] = true at h
    rw [leanVmWith₂, leanVmB₂_nil] at h
    exact Bool.false_ne_true h
  grind_le _ hr := grindBits_le_of_reachable₂ _ _ _ hr
  front Cl hCl := ⟨frontSpec₂ σ prog input Cl hCl, decides_frontSpecWith₂ σ prog input Cl hCl⟩
  split h hr := doom_split₂ σ prog input h hr

/-- **The bad challenges of the verifier with a second public digest at two segment functions are
rare**: at every `σ` and every reachable boundary, the share of the challenges that are bad on it
for the doom at `σ`, discounted by the proof of work before the group, is at most `2^-128`. -/
theorem badChallengesRareAt₂ (σ : Segments) (prog : LeanIsaProgram) (input : PublicInput₂) :
    BadChallengesDensity (Seg.seededAt₂ σ prog input) :=
  badChallenges_rare_of (computedDoomAt₂ σ prog input)

/-- **The computed doom of the verifier with a second public digest** at Keccak's segments is a
computed doom of it, as the density reads it. -/
theorem secondDigestComputedDoom (prog : LeanIsaProgram) (input : PublicInput₂) :
    ComputedDoom (seededSecondDigest prog input) (leanVmWith₂ deployedSegments prog input) where
  dm_iff _ hr := leanVmWith₂_iff (listsStacks_stackCands prog) hr
  doom_nil := by
    intro h
    change (leanVmCert₂ prog input).D [] at h
    rw [show (leanVmCert₂ prog input).D = (leanVmSpec₂ prog input).D [] from
      Spec.toCert_D _] at h
    exact leanVmSpec₂_D_nil prog input h
  grind_le _ hr := grindBits_le_of_reachable₂ _ _ _ hr
  front Cl hCl := ⟨frontSpec₂ deployedSegments prog input Cl hCl,
    decides_frontSpecWith₂ deployedSegments prog input Cl hCl⟩
  split h hr := doom_split₂ deployedSegments prog input h hr

/-- **The bad challenges of the verifier with a second public digest are rare**: at every
reachable boundary, the share of the challenges that are bad on it, discounted by the proof of
work before the group, is at most `2^-128`. -/
theorem secondDigestBadChallengesRare (prog : LeanIsaProgram) (input : PublicInput₂) :
    BadChallengesDensity (seededSecondDigest prog input) :=
  badChallenges_rare_of (secondDigestComputedDoom prog input)

end
end Recursion.SecondDigest
