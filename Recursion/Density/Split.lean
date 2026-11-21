/-
  Recursion.Density.Split

  Where a run of the verifier sits in the computed doom: in the front, where the doom is a
  conjunction over the first word's candidates, or in the stacked opening's WHIR opening.
-/

module

public import Recursion.Density.Nest

/-!
# Where a history sits

`Doom.leanVmWith deployedSegments prog input cands tail` is leanVM's doom computed with the
candidates of the stack's word from the source `cands`, and the doom `tail` after the stacked
opening's batching challenge. On every run of the verifier (`doom_split`):

* **`FrontAt`**: at the history and at every history alike up to the committed words (`SameH`), the
  doom with any source and tail is `false`; or the history has a first word and the doom is a
  conjunction `b && (cands s ρ W).all f` over the candidates of the first word `W` at one sizes
  and rate, admissible on a run.
* **`TailAt`**: the history has passed the stacked opening's batching challenge `ρ'` at event `k`,
  after the stack's root, and the opening's first event (a read) is event `k`. On every history
  whose first `k` events are alike, the doom is such a conjunction and the tail on the rest
  (where the program follows the history), the program is the opening's after its own events, and
  a run is a run of the opening.

The proof follows the nest of the doom (`Recursion.Density.Nest`): before the announced sizes
return the doom is `false`; after them, the doom at the sizes they announce is `splitD_real`'s.
-/

namespace Recursion.Density

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa Recursion.Doom
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

/-- **The front of a run of the program `P`** for the doom computed by `dm` from a source of
candidates and a tail: at `h` and at every history alike up to the words, the doom with any source
and any tail is `false`, or `h` has a first word and the doom is a conjunction over the candidates
of the first word at one sizes and rate. -/
def FrontAtD (prog : LeanIsaProgram) (P : VerifierProgram Bool)
    (dm : CandSource prog → DoomTail prog → List Ev → Bool) (h : List Ev) : Prop :=
  (∀ (cands : CandSource prog) (tail : DoomTail prog) h', SameH h h' → dm cands tail h' = false) ∨
  ∃ (s : Sizes) (ρ : ℕ) (b : Bool) (f : Column (verifierLayout prog s).stackLog → Bool),
    (firstWord h).isSome ∧
    (P.Reachable h → Whir.Admissible (verifierLayout prog s).stackLog ρ) ∧
    ∀ (cands : CandSource prog) (tail : DoomTail prog) h' W, SameH h h' → firstWord h' = some W →
      dm cands tail h' = (b && (cands s ρ W).all f)

/-- **The opening of a run of the program `P`** for the doom computed by `dm`: `h` has passed the
stacked opening's batching challenge `ρ'` after the stack's root, the event `k` is the opening's
first (a read), and on every history whose first `k` events are alike up to the words the doom is
a conjunction over the candidates and the tail where the program follows the history, the program
is the opening's after its own events, and a reachable one is a run of the opening. -/
def TailAtD (prog : LeanIsaProgram) (P : VerifierProgram Bool)
    (dm : CandSource prog → DoomTail prog → List Ev → Bool) (h : List Ev) : Prop :=
  ∃ (s : Sizes) (ρ : ℕ) (cl : List ColumnClaim) (y : E × (List E → E)) (ρ' : E) (k : ℕ) (b : Bool)
    (f : Column (verifierLayout prog s).stackLog → Bool),
    k < h.length ∧ (firstWord (h.take k)).isSome ∧ (∃ x, h[k]? = some (Ev.read x)) ∧
    (P.Reachable h → Whir.Admissible (verifierLayout prog s).stackLog ρ ∧
      ∀ c ∈ stackClaims prog s cl y,
        Whir.Sound.IsMultiaffine (verifierLayout prog s).stackLog c.1) ∧
    ∀ h', SameH (h.take k) (h'.take k) → k < h'.length →
      (P.after h' ≠ none →
        ∀ (cands : CandSource prog) (tail : DoomTail prog) W, firstWord h' = some W →
          dm cands tail h' =
            ((b && (cands s ρ W).all f) && tail s ρ cl y ρ' (h'.take k) (h'.drop k))) ∧
      P.after h' =
        ((verifyWhirT (verifierLayout prog s).stackLog ρ (batchedT (stackClaims prog s cl y) ρ')
          (batchedW (stackClaims prog s cl y) ρ')).after (h'.drop k)).map
            (·.bind fun _ ↦ .ret true) ∧
      (P.Reachable h' →
        (verifyWhirT (verifierLayout prog s).stackLog ρ (batchedT (stackClaims prog s cl y) ρ')
          (batchedW (stackClaims prog s cl y) ρ')).Reach (h'.take k) (h'.drop k) ∧
        ShapedHist (h'.take k))

variable (prog : LeanIsaProgram) (input : PublicInput)

/-- **The front of a run of leanVM's verifier**, for its computed doom. -/
abbrev FrontAt : List Ev → Prop :=
  FrontAtD prog (programOf prog input) (leanVmWith deployedSegments prog input)

/-- **The opening of a run of leanVM's verifier**, for its computed doom. -/
abbrev TailAt : List Ev → Prop :=
  TailAtD prog (programOf prog input) (leanVmWith deployedSegments prog input)

/-! ## The doom after the verifier's run -/

theorem isSome_firstWord_iff {h : List Ev} : (firstWord h).isSome ↔ commits h ≠ [] := by
  unfold firstWord
  cases commits h <;> simp

theorem isSome_firstWord_append_left (h₁ : List Ev) {h₂ : List Ev}
    (h : (firstWord h₂).isSome) : (firstWord (h₁ ++ h₂)).isSome := by
  rw [isSome_firstWord_iff, commits_append_hist] at *
  simp [h]

/-- **Where the program follows the history, the doom is the one after the announced sizes**: the
verifier's run has not returned before the history's end. -/
theorem leanVmWith_eq (cands : CandSource prog) (tail : DoomTail prog) {h : List Ev}
    (hne : (programOf prog input).after h ≠ none) :
    leanVmWith deployedSegments prog input cands tail h =
      bindB (readAnnouncedSizes (bytecodeWords prog)) (fun _ _ ↦ false)
        (fun a ↦ match sizesOf a.1 with
          | some s =>
            realB deployedSegments prog input cands s a.2 (keccakAt prog s a.2 (cands, tail))
          | none => fun _ _ ↦ false) [] h := by
  unfold leanVmWith doomFrom leanVmB
  rcases hs : (verifyExecutionClaims computedBytecodeValue (bytecodeWords prog)
      (publicInputDigest input)).retSplit h with _ | ⟨u, l₁, l₂⟩
  · simp only [bindB, hs]
    rfl
  · obtain ⟨rfl, ha⟩ := VerifierProgram.retSplit_eq_some_iff.1 hs
    rcases l₂ with _ | ⟨e, l₂⟩
    · simp only [List.append_nil] at hs ⊢
      simp only [bindB, hs, List.isEmpty_nil, ↓reduceIte]
      rfl
    · exfalso
      apply hne
      rw [programOf, leanVmProgram_eq, VerifierProgram.after_bind_append _ ha]
      cases e <;> rfl

/-- **The head of the WHIR opening is a read** at an admissible shape. -/
theorem verifyWhirT_read {μ R : ℕ} (hw : Whir.Admissible μ R) (t : E) (w : List E → E) :
    ∃ k, verifyWhirT μ R t w = VerifierProgram.read k := by
  obtain ⟨q₀, rest, hc, -⟩ := Whir.Complete.exists_ladder hw
  unfold verifyWhirT
  rw [hc]
  exact ⟨_, rfl⟩

theorem shapedHist_take_of_reachable {h : List Ev} (hr : (programOf prog input).Reachable h)
    (k : ℕ) : ShapedHist (h.take k) := by
  have hs := shapedHist_of_reach (VerifierProgram.reach_nil_iff.2 hr)
    (by simp [ShapedHist, commits])
  rw [List.nil_append, ← List.take_append_drop k h, shapedHist_append] at hs
  exact hs.1

/-- **Every run is in the front or in the opening.** -/
theorem doom_split (h : List Ev) (hr : (programOf prog input).Reachable h) :
    FrontAt prog input h ∨ TailAt prog input h := by
  have hreach := VerifierProgram.reach_nil_iff.2 hr
  have hne : (programOf prog input).after h ≠ none := after_ne_none_of_reach hreach
  have hne' : ∀ h', SameH h h' → (programOf prog input).after h' ≠ none := fun h' hs ↦ by
    rwa [← after_sameH hs]
  rcases hs : (readAnnouncedSizes (bytecodeWords prog)).retSplit h with _ | ⟨a, la, l₂⟩
  · refine .inl (.inl fun c t h' hs' ↦ ?_)
    rw [leanVmWith_eq prog input c t (hne' h' hs')]
    simp only [bindB, retSplit_none_sameH hs' _ hs]
  · obtain ⟨hl, ha⟩ := VerifierProgram.retSplit_eq_some_iff.1 hs
    by_cases hl₂ : l₂ = []
    · subst hl₂
      rw [List.append_nil] at hl
      subst hl
      refine .inl (.inl fun c t h' hs' ↦ ?_)
      rw [leanVmWith_eq prog input c t (hne' h' hs')]
      simp only [bindB, retSplit_nil_sameH hs hs', List.isEmpty_nil, ↓reduceIte]
    · obtain ⟨s, hg⟩ := good_of_readSizes prog ha
      have hsz : sizesOf a.1 = some s := sizesOf_good hg
      have hadm : Whir.Admissible (verifierLayout prog s).stackLog a.2 := by
        rw [← hg.1]
        exact hg.2.2.1
      -- The doom at a history whose announced sizes are alike is the doom after them.
      have hval : ∀ c t h', (programOf prog input).after h' ≠ none →
          SameH la (h'.take la.length) → la.length < h'.length →
          leanVmWith deployedSegments prog input c t h' =
            realB deployedSegments prog input c s a.2 (keccakAt prog s a.2 (c, t))
            (h'.take la.length) (h'.drop la.length) := by
        intro c t h' hn h1 hlen
        rw [leanVmWith_eq prog input c t hn]
        have hs' : (readAnnouncedSizes (bytecodeWords prog)).retSplit h' =
            some (a, h'.take la.length, h'.drop la.length) :=
          VerifierProgram.retSplit_eq_some_iff.2
            ⟨(List.take_append_drop _ _).symm, by rw [← after_sameH h1]; exact ha⟩
        have hne₂ : (h'.drop la.length).isEmpty = false := by
          rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, List.length_drop]
          omega
        simp only [bindB, hs', hne₂, Bool.false_eq_true, ↓reduceIte, hsz, List.nil_append]
      -- The run of `veBody` after the announced sizes.
      have hvb : (veBody (publicInputDigest input) a.1 a.2).Reach la l₂ := by
        have h0 := hreach
        rw [programOf, leanVmProgram_eq] at h0
        have h1 := reach_of_reach_bind_const h0
        rw [verifyExecution_eq] at h1
        simpa using (VerifierProgram.reach_of_reach_bind_of_retSplit h1 hs).2
      rcases splitD_real prog s a.2 input la l₂ with ⟨b, f, H⟩ |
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
        have hvk : (verifyExecutionClaims computedBytecodeValue (bytecodeWords prog)
            (publicInputDigest input)).after (h.take k) = some (whirAt prog s a.2 cl y ρ') := by
          rw [verifyExecution_eq, htk, VerifierProgram.after_bind_append _ ha, hlay]
          exact hafter
        have hpk : (programOf prog input).after (h.take k) =
            some ((whirAt prog s a.2 cl y ρ').bind fun _ ↦ .ret true) := by
          rw [programOf, leanVmProgram_eq]
          exact VerifierProgram.after_bind_of_after _ _ _ hvk
        have hpk' : ∀ h', SameH (h.take k) (h'.take k) → (programOf prog input).after h' =
            ((whirAt prog s a.2 cl y ρ').after (h'.drop k)).map (·.bind fun _ ↦ .ret true) := by
          intro h' hpre
          conv_lhs => rw [← List.take_append_drop k h']
          rw [VerifierProgram.after_append, ← after_sameH hpre, hpk, Option.bind_some,
            after_bind_const_ret]
        have hreach' : ∀ h', SameH (h.take k) (h'.take k) → (programOf prog input).Reachable h' →
            (whirAt prog s a.2 cl y ρ').Reach (h'.take k) (h'.drop k) := by
          intro h' hpre hr'
          have := reach_after (VerifierProgram.reach_nil_iff.2 hr')
            (List.take_append_drop k h').symm (by rw [← after_sameH hpre]; exact hpk)
          exact reach_of_reach_bind_const (by simpa using this)
        refine .inr ⟨s, a.2, cl, y, ρ', k, b, f, hkl, ?_, ?_,
          fun _ ↦ ⟨hadm, openingClaims_multiaffine _ y cl hml⟩,
          fun h' hpre hlen ↦ ⟨?_, hpk' h' hpre,
            fun hr' ↦ ⟨hreach' h' hpre hr', shapedHist_take_of_reachable prog input hr' k⟩⟩⟩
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

/-! ## The computed doom of a seeded verifier -/

/-- **`dm` is a computed doom of the seeded verifier `V`**, as the density of its bad challenges
reads it: `dm` computes a doom from a source of candidates and a tail; at the decoder's candidates
(`stackCands`) and the WHIR opening as the tail it is the verifier's doom on reachable histories;
the doom does not hold at the empty history; the proofs of work of a reachable history have at
most `64` bits; at every source given by a list of at most `listMax`
stacks per sizes and rate, and the tail `true`, `dm` decides a specification of the program whose
groups escape with at most `2^-128`; and every reachable history is in the front or in the opening
for `dm`. -/
structure ComputedDoom (V : SeededVerifier)
    (dm : CandSource V.prog → DoomTail V.prog → List Ev → Bool) : Prop where
  /-- At the decoder's candidates and the WHIR opening, the verifier's doom. -/
  dm_iff : ∀ h, V.program.Reachable h →
    (dm (stackCands V.prog) (whirTail V.prog) h = true ↔ V.doom h)
  /-- No doom at the empty history. -/
  doom_nil : ¬ V.doom []
  /-- A reachable history's proofs of work have at most `64` bits. -/
  grind_le : ∀ h, V.program.Reachable h → grindBits h ≤ 64
  /-- At a constant source and the tail `true`, the computed doom decides a specification. -/
  front : ∀ (Cl : (s : Sizes) → ℕ → List (Column (verifierLayout V.prog s).stackLog)),
    (∀ s ρ, Whir.Admissible (verifierLayout V.prog s).stackLog ρ →
      {q | q ∈ Cl s ρ}.ncard ≤ (code₀ (verifierLayout V.prog s).stackLog ρ).listMax) →
    ∃ S : Spec V.program (fun _ ↦ False) (fun _ _ ↦ True) εLean 0 0,
      Decides (· = []) (fun _ l ↦ dm (fun s ρ _ ↦ Cl s ρ) (fun _ _ _ _ _ _ _ ↦ true) l) V.program
        S.D
  /-- Every reachable history is in the front or in the opening. -/
  split : ∀ h, V.program.Reachable h →
    FrontAtD V.prog V.program dm h ∨ TailAtD V.prog V.program dm h

end
end Recursion.Density
