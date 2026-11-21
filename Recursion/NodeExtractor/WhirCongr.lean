/-
  Recursion.NodeExtractor.WhirCongr

  The WHIR opening reads the answers only at a Merkle node's 64 bytes and at a leaf's 384 or 512.
-/

module

public import Recursion.NodeExtractor.FrontCost
public import Recursion.NodeExtractor.WhirCost

/-!
# The opening's answers

The WHIR opening hashes Merkle nodes of `64` bytes and leaves of `8` bytes a word, a root's width of
words. **`whirS_congr`**: on a state whose roots have widths `48` or `64` (`RootsW`), at a shape
whose levels after the first fold `4` variables (so that the opening's own roots have width
`3 · 2^4 = 48`), two answers that agree at `64`, `384` and `512` bytes (`Agrees`) give one
opening.
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash

@[expose] public section

/-- **Two answers agree at the Merkle lengths**: `64`, `384` and `512` bytes. -/
def Agrees (H H' : Bytes → Option Digest) : Prop :=
  ∀ x : Bytes, (x.length = 64 ∨ x.length = 384 ∨ x.length = 512) → H x = H' x

/-- **Every root has width `48` or `64`.** -/
def RootsW (s : VerifierProgramState) : Prop :=
  ∀ r ∈ s.roots, r.2.2 = 48 ∨ r.2.2 = 64

section Congr

variable {H H' : Bytes → Option Digest} (hA : Agrees H H')
include hA

theorem climbS_congr : ∀ (node : Digest) (q : ℕ) (path : List Digest),
    climbS H node q path = climbS H' node q path
  | _, _, [] => rfl
  | node, q, s :: ss => by
    have h64 : ∀ a b : Digest, (digestBytes a ++ digestBytes b).length = 64 := fun a b ↦ by
      simp [digestBytes_length]
    simp only [climbS]
    split
    · rw [hA _ (Or.inl (h64 _ _))]
      congr 1
      funext parent
      exact climbS_congr parent (q / 2) ss
    · rw [hA _ (Or.inl (h64 _ _))]
      congr 1
      funext parent
      exact climbS_congr parent (q / 2) ss

theorem openOneS_congr {width : ℕ} (hw : width = 48 ∨ width = 64) (root : Digest) (height q : ℕ)
    (o : Opening) : openOneS H root height width q o = openOneS H' root height width q o := by
  unfold openOneS
  split
  · rename_i hs
    have hl : o.leaf.length = width := by
      simp only [shapeOk, lengthIs_eq, Bool.and_eq_true, decide_eq_true_eq] at hs
      exact hs.1
    have hb : (o.leaf.flatMap K.toBytes).length = 384 ∨ (o.leaf.flatMap K.toBytes).length = 512 := by
      rw [Extraction.MerkleProofs.length_flatMap_kBytes, hl]
      omega
    rw [hA _ (Or.inr hb)]
    congr 1
    funext ld
    rw [climbS_congr hA]
  · rfl

theorem openAllS_congr {width : ℕ} (hw : width = 48 ∨ width = 64) (root : Digest) (height : ℕ) :
    ∀ (qs : List ℕ) (os : List Opening),
      openAllS H root height width qs os = openAllS H' root height width qs os
  | [], _ => rfl
  | _ :: _, [] => rfl
  | q :: qs, o :: os => by
    simp only [openAllS, openOneS_congr hA hw, openAllS_congr hw root height qs os]

theorem queryS_congr {s : VerifierProgramState} (hR : RootsW s) (i : ℕ) (ps : List ℕ) :
    queryS H i ps s = queryS H' i ps s := by
  unfold queryS
  split
  · rename_i root height width phase rest e _
    have hw := hR _ (List.mem_of_getElem? e)
    simp only [openPhaseS, openAllS_congr hA hw]
  · rfl

end Congr

/-! ## The moves keep the roots -/

theorem readS_roots {s : VerifierProgramState} {r : E × VerifierProgramState}
    (hr : readS s = some r) : r.2.roots = s.roots := by
  unfold readS at hr
  split at hr
  · simp at hr
  · obtain rfl := Option.some.inj hr; rfl

theorem readNS_roots : ∀ (n : ℕ) {s : VerifierProgramState} {r : List E × VerifierProgramState},
    readNS n s = some r → r.2.roots = s.roots
  | 0, s, r, hr => by simp only [readNS, Option.some.injEq] at hr; subst hr; rfl
  | n + 1, s, r, hr => by
    simp only [readNS] at hr
    obtain ⟨r1, h1, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
    exact (readNS_roots n ht).trans (readS_roots h1)

theorem sampleNS_roots : ∀ (n : ℕ) (s : VerifierProgramState), (sampleNS n s).2.roots = s.roots
  | 0, _ => rfl
  | n + 1, s => (sampleNS_roots n (sampleS s).2).trans (sampleS_roots s)

theorem roundPlainS_roots {count : ℕ} {claim : E} {s : VerifierProgramState}
    {r : List E × VerifierProgramState} (hr : roundPlainS count claim s = some r) :
    r.2.roots = s.roots := by
  unfold roundPlainS at hr
  obtain ⟨r1, h1, hr⟩ := Option.bind_eq_some_iff.1 hr
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
  exact (readNS_roots _ ht).trans (readS_roots h1)

theorem grindS_roots {bits : ℕ} {s s' : VerifierProgramState} (hr : grindS bits s = some s') :
    s'.roots = s.roots := by
  unfold grindS at hr
  split at hr
  · obtain rfl := Option.some.inj hr; rfl
  · split at hr
    · simp at hr
    · split at hr
      rename_i c sp _
      split at hr
      · obtain rfl := Option.some.inj hr; rfl
      · simp at hr

theorem sampleQueriesS_roots (depth : ℕ) : ∀ (n remaining : ℕ) (s : VerifierProgramState),
    (sampleQueriesS depth n remaining s).2.roots = s.roots
  | 0, _, _ => rfl
  | n + 1, remaining, s => by
    unfold sampleQueriesS
    split
    · rfl
    · exact (sampleQueriesS_roots depth n _ _).trans (sampleS_roots s)

theorem foldRoundsS_roots : ∀ (n : ℕ) (d : WhirD) (lf : List E) (s : VerifierProgramState)
    {r : (WhirD × List E) × VerifierProgramState}, foldRoundsS n d lf s = some r →
    r.2.roots = s.roots
  | 0, _, _, s, r, hr => by simp only [foldRoundsS, Option.some.injEq] at hr; subst hr; rfl
  | n + 1, d, lf, s, r, hr => by
    simp only [foldRoundsS] at hr
    split at hr
    · rename_i quad s2 e2
      exact ((foldRoundsS_roots n _ _ _ hr).trans (roundPlainS_roots e2)).trans (sampleS_roots s)
    · simp at hr

theorem queryS_roots (H : Bytes → Option Digest) {i : ℕ} {ps : List ℕ} {s : VerifierProgramState}
    {r : List (List K) × VerifierProgramState} (hr : queryS H i ps s = some r) :
    r.2.roots = s.roots := by
  unfold queryS at hr
  split at hr
  · obtain ⟨rows, -, rfl⟩ := Option.map_eq_some_iff.1 hr; rfl
  · simp at hr

theorem rootsW_commitS {height : ℕ} {s s' : VerifierProgramState} (hR : RootsW s)
    (hr : commitS height 48 s = some s') : RootsW s' := by
  obtain ⟨root, hroots⟩ := commitS_roots hr
  intro r hr'
  rw [hroots] at hr'
  rcases List.mem_append.1 hr' with hr' | hr'
  · exact hR r hr'
  · rw [List.mem_singleton.1 hr']; exact Or.inl rfl

/-! ## The levels -/

section Levels

variable {H H' : Bytes → Option Digest} (hA : Agrees H H')
include hA

theorem midStepS_congr (μ i : ℕ) (level next : Whir.Level) (len : ℕ) (lf : List E)
    {s : VerifierProgramState} (hR : RootsW s) (hn : next.fold = 4) :
    midStepS H μ i level next len lf s = midStepS H' μ i level next len lf s := by
  unfold midStepS
  rw [hn]
  rcases h1 : commitS (μ - len - 4 + next.logInvRate) (3 * 2 ^ 4) s with _ | s1
  · rfl
  dsimp only
  have hR1 := rootsW_commitS hR h1
  have e2 := sampleNS_roots (μ - len) s1
  generalize sampleNS (μ - len) s1 = r2 at e2 ⊢
  rcases r2 with ⟨z, s2⟩
  dsimp only at e2 ⊢
  rcases h3 : readS s2 with _ | ⟨y, s3⟩
  · rfl
  dsimp only
  rcases h4 : roundPlainS 3 y s3 with _ | ⟨hy, s4⟩
  · rfl
  dsimp only
  rcases h5 : grindS Whir.queryGrindingBits s4 with _ | s5
  · rfl
  dsimp only
  have e6 := sampleQueriesS_roots (μ - len + level.logInvRate) level.queries level.queries s5
  generalize sampleQueriesS (μ - len + level.logInvRate) level.queries level.queries s5 = r6
    at e6 ⊢
  rcases r6 with ⟨qs, s6⟩
  dsimp only at e6 ⊢
  have e7 := sampleS_roots s6
  generalize sampleS s6 = r7 at e7 ⊢
  rcases r7 with ⟨lam, s7⟩
  dsimp only at e7 ⊢
  have hR7 : RootsW s7 := by
    intro r hr
    rw [e7, e6, grindS_roots h5, roundPlainS_roots h4, readS_roots h3, e2] at hr
    exact hR1 r hr
  rw [queryS_congr hA hR7]


theorem finStepS_congr (μ i : ℕ) (level : Whir.Level) (len : ℕ) {s : VerifierProgramState}
    (hR : RootsW s) : finStepS H μ i level len s = finStepS H' μ i level len s := by
  unfold finStepS
  rcases h1 : readNS (2 ^ (μ - len)) s with _ | ⟨residual, s1⟩
  · rfl
  dsimp only
  rcases h2 : grindS Whir.queryGrindingBits s1 with _ | s2
  · rfl
  dsimp only
  have e3 := sampleQueriesS_roots (μ - len + level.logInvRate) level.queries level.queries s2
  generalize sampleQueriesS (μ - len + level.logInvRate) level.queries level.queries s2 = r3
    at e3 ⊢
  rcases r3 with ⟨qs, s3⟩
  dsimp only at e3 ⊢
  have e4 := sampleS_roots s3
  generalize sampleS s3 = r4 at e4 ⊢
  rcases r4 with ⟨lam, s4⟩
  dsimp only at e4 ⊢
  have hR4 : RootsW s4 := by
    intro r hr
    rw [e4, e3, grindS_roots h2, readNS_roots _ h1] at hr
    exact hR r hr
  rw [queryS_congr hA hR4]

theorem levelFinS_congr (μ ℓ₀ : ℕ) (cs : List StackD) (ρ : E) (i : ℕ) (level : Whir.Level)
    (d : WhirD) {s : VerifierProgramState} (hR : RootsW s) :
    levelFinS H μ ℓ₀ cs ρ i level d s = levelFinS H' μ ℓ₀ cs ρ i level d s := by
  unfold levelFinS
  rcases h1 : foldRoundsS level.fold d [] s with _ | ⟨⟨d1, lf⟩, s1⟩
  · rfl
  dsimp only
  have hR1 : RootsW s1 := fun r hr ↦ hR r (by rw [foldRoundsS_roots _ _ _ _ h1] at hr; exact hr)
  rw [finStepS_congr hA μ i level _ hR1]

theorem levelMidS_congr (μ i : ℕ) (level next : Whir.Level) (d : WhirD) {s : VerifierProgramState}
    (hR : RootsW s) (hn : next.fold = 4) :
    levelMidS H μ i level next d s = levelMidS H' μ i level next d s := by
  unfold levelMidS
  rcases h1 : foldRoundsS level.fold d [] s with _ | ⟨⟨d1, lf⟩, s1⟩
  · rfl
  dsimp only
  have hR1 : RootsW s1 := fun r hr ↦ hR r (by rw [foldRoundsS_roots _ _ _ _ h1] at hr; exact hr)
  rw [midStepS_congr hA μ i level next _ lf hR1 hn]

end Levels

/-- **A level with a next commitment of fold `4`** adds a root of width `48`. -/
theorem midStepS_rootsW (H : Bytes → Option Digest) (μ i : ℕ) (level next : Whir.Level) (len : ℕ)
    (lf : List E) {s : VerifierProgramState} (hR : RootsW s) (hn : next.fold = 4)
    {r : MidValues × VerifierProgramState} (hr : midStepS H μ i level next len lf s = some r) :
    RootsW r.2 := by
  unfold midStepS at hr
  rw [hn] at hr
  split at hr
  · simp at hr
  rename_i s1 e1
  have hR1 := rootsW_commitS hR e1
  try dsimp only at hr
  split at hr
  · simp at hr
  rename_i y s3 e3
  split at hr
  · simp at hr
  rename_i hy s4 e4
  split at hr
  · simp at hr
  rename_i s5 e5
  split at hr
  · simp at hr
  rename_i rows s8 e8
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
  intro x hx
  have e8' := queryS_roots H e8
  simp only at hx
  rw [roundPlainS_roots ht, e8', sampleS_roots, sampleQueriesS_roots, grindS_roots e5,
    roundPlainS_roots e4, readS_roots e3, sampleNS_roots] at hx
  exact hR1 x hx


theorem levelMidS_rootsW (H : Bytes → Option Digest) (μ i : ℕ) (level next : Whir.Level) (d : WhirD)
    {s : VerifierProgramState} (hR : RootsW s) (hn : next.fold = 4)
    {r : (List E × WhirD) × VerifierProgramState} (hr : levelMidS H μ i level next d s = some r) :
    RootsW r.2 := by
  unfold levelMidS at hr
  split at hr
  · simp at hr
  rename_i d1 lf s1 e1
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
  have hR1 : RootsW s1 := fun r hr ↦ hR r (by rw [foldRoundsS_roots _ _ _ _ e1] at hr; exact hr)
  exact midStepS_rootsW H μ i level next _ lf hR1 hn ht

theorem levelsS_congr {H H' : Bytes → Option Digest} (hA : Agrees H H') (μ ℓ₀ : ℕ)
    (cs : List StackD) (ρ : E) :
    ∀ (i : ℕ) (levels : List Whir.Level) (d : WhirD) (s : VerifierProgramState),
      (∀ l ∈ levels.tail, l.fold = 4) → RootsW s →
      levelsS H μ ℓ₀ cs ρ i levels d s = levelsS H' μ ℓ₀ cs ρ i levels d s
  | _, [], _, _, _, _ => rfl
  | i, [level], d, s, _, hR => levelFinS_congr hA μ ℓ₀ cs ρ i level d hR
  | i, level :: next :: rest, d, s, hf, hR => by
    have hn : next.fold = 4 := hf next (by simp)
    simp only [levelsS]
    rw [levelMidS_congr hA μ i level next d hR hn]
    rcases h1 : levelMidS H' μ i level next d s with _ | ⟨⟨lf, d2⟩, s2⟩
    · rfl
    dsimp only
    rw [levelsS_congr hA μ ℓ₀ cs ρ (i + 1) (next :: rest) d2 s2
      (fun l hl ↦ hf l (by simp only [List.tail_cons] at hl ⊢; exact List.mem_cons_of_mem _ hl))
      (levelMidS_rootsW H' μ i level next d hR hn h1)]

/-- **The admissible ladders**: the first level folds `6` variables, every later one `4`. -/
def FoldsOk : Option (List Whir.Level) → Bool
  | some (l :: rest) => l.fold == 6 && rest.all (·.fold == 4)
  | _ => true

theorem foldsOk_table : ∀ μ < 31, ∀ R < 5, FoldsOk (Whir.ladder μ R) = true := by
  decide +kernel

theorem ladder_folds {μ R : ℕ} (hμ : μ ≤ 30) (hR : R ≤ 4) {levels : List Whir.Level}
    (h : Whir.ladder μ R = some levels) :
    (∀ l ∈ levels.head?, l.fold = 6) ∧ ∀ l ∈ levels.tail, l.fold = 4 := by
  have := foldsOk_table μ (by omega) R (by omega)
  rw [h] at this
  rcases levels with _ | ⟨l, rest⟩
  · simp
  · simp only [FoldsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at this
    exact ⟨by simpa using this.1, fun x hx ↦ this.2 x hx⟩

/-- **The WHIR opening reads the answers only at the Merkle lengths**: on a state whose roots have
widths `48` or `64`, at a stack of at most `2^30` rows and a rate exponent of at most `4`, two
answers that agree at `64`, `384` and `512` bytes give one opening. -/
theorem whirS_congr {H H' : Bytes → Option Digest} (hA : Agrees H H') (μ R : ℕ) (cs : List StackD)
    (ρ : E) {s : VerifierProgramState} (hR : RootsW s) (hμ : μ ≤ 30) (hR4 : R ≤ 4) :
    whirS H μ R cs ρ s = whirS H' μ R cs ρ s := by
  unfold whirS
  rcases hl : Whir.ladder μ R with _ | levels
  · rfl
  dsimp only
  rcases h1 : roundPlainS 3 (batchedTD cs ρ) s with _ | ⟨quad, s1⟩
  · rfl
  dsimp only
  exact levelsS_congr hA μ _ cs ρ 0 levels _ s1 (ladder_folds hμ hR4 hl).2
    (fun r hr ↦ hR r (by rw [roundPlainS_roots h1] at hr; exact hr))


/-! ## The roots the opening adds -/

theorem tailRoundsS_roots : ∀ (n : ℕ) (target : E) (quad : List E) (s : VerifierProgramState)
    {r : (List E × E) × VerifierProgramState}, tailRoundsS n target quad s = some r →
    r.2.roots = s.roots
  | 0, _, _, s, r, hr => by simp only [tailRoundsS, Option.some.injEq] at hr; subst hr; rfl
  | n + 1, target, quad, s, r, hr => by
    simp only [tailRoundsS] at hr
    split at hr
    · obtain rfl := Option.some.inj hr; exact sampleS_roots s
    · split at hr
      · rename_i quad' s2 e2
        obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
        exact ((tailRoundsS_roots n _ _ _ ht).trans (roundPlainS_roots e2)).trans (sampleS_roots s)
      · simp at hr

theorem levelFinS_roots (H : Bytes → Option Digest) (μ ℓ₀ : ℕ) (cs : List StackD) (ρ : E) (i : ℕ)
    (level : Whir.Level) (d : WhirD) {s : VerifierProgramState} {r : WhirOut × VerifierProgramState}
    (hr : levelFinS H μ ℓ₀ cs ρ i level d s = some r) : r.2.roots = s.roots := by
  unfold levelFinS at hr
  split at hr
  · simp at hr
  rename_i d1 lf s1 e1
  split at hr
  · simp at hr
  rename_i f s2 e2
  obtain ⟨s3, h3, rfl⟩ := Option.map_eq_some_iff.1 hr
  have r2 : s2.roots = s1.roots := by
    unfold finStepS at e2
    split at e2
    · simp at e2
    rename_i residual t1 g1
    split at e2
    · simp at e2
    rename_i t2 g2
    obtain ⟨t, ht, he⟩ := Option.map_eq_some_iff.1 e2
    rw [← (Prod.mk.inj he).2, queryS_roots H ht]
    dsimp only
    rw [sampleQueriesS_roots, grindS_roots g2, readNS_roots _ g1]
  have r3 : s3.roots = s2.roots := by
    unfold finFinishS at h3
    split at h3
    · simp at h3
    rename_i hq t1 g1
    dsimp only at h3
    split at h3
    · simp at h3
    rename_i tail target t2 g2
    split at h3
    · obtain rfl := Option.some.inj h3
      rw [tailRoundsS_roots _ _ _ _ g2, roundPlainS_roots g1]
    · simp at h3
  rw [r3, r2, foldRoundsS_roots _ _ _ _ e1]

theorem levelsS_rootsW (H : Bytes → Option Digest) (μ ℓ₀ : ℕ) (cs : List StackD) (ρ : E) :
    ∀ (i : ℕ) (levels : List Whir.Level) (d : WhirD) (s : VerifierProgramState)
      {r : WhirOut × VerifierProgramState}, (∀ l ∈ levels.tail, l.fold = 4) → RootsW s →
      levelsS H μ ℓ₀ cs ρ i levels d s = some r → RootsW r.2
  | _, [], _, _, _, _, _, hr => by simp [levelsS] at hr
  | i, [level], d, s, r, _, hR, hr => fun x hx ↦
    hR x (by rw [levelFinS_roots H μ ℓ₀ cs ρ i level d hr] at hx; exact hx)
  | i, level :: next :: rest, d, s, r, hf, hR, hr => by
    have hn : next.fold = 4 := hf next (by simp)
    simp only [levelsS] at hr
    split at hr
    · simp at hr
    rename_i lf d2 s2 e2
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
    have := levelsS_rootsW H μ ℓ₀ cs ρ (i + 1) (next :: rest) d2 s2
      (fun l hl ↦ hf l (by simp only [List.tail_cons] at hl ⊢; exact List.mem_cons_of_mem _ hl))
      (levelMidS_rootsW H μ i level next d hR hn e2) ht
    exact this

/-- **The opening adds roots of width `48`**: from a state whose roots have widths `48` or `64`,
at a stack of at most `2^30` rows and a rate exponent of at most `4`. -/
theorem whirS_rootsW (H : Bytes → Option Digest) (μ R : ℕ) (cs : List StackD) (ρ : E)
    {s : VerifierProgramState} (hR : RootsW s) (hμ : μ ≤ 30) (hR4 : R ≤ 4)
    {r : WhirOut × VerifierProgramState} (hr : whirS H μ R cs ρ s = some r) : RootsW r.2 := by
  unfold whirS at hr
  split at hr
  · simp at hr
  rename_i levels hl
  split at hr
  · simp at hr
  rename_i quad s1 e1
  exact levelsS_rootsW H μ _ cs ρ 0 levels _ s1 (ladder_folds hμ hR4 hl).2
    (fun x hx ↦ hR x (by rw [roundPlainS_roots e1] at hx; exact hx)) hr

end

end Recursion.NodeExtractor
