/-
  Recursion.Density.Front

  At a boundary in the front of the run, the share of bad challenges is at most leanVM's bound:
  leanVM's specification at one candidate family bounds it.
-/

module

public import Recursion.Density.FrontDecides
public import Recursion.Density.Alike
public import Recursion.Density.Split
public import Recursion.BadChallenges
public import Recursion.Escape
public import Recursion.Doom

/-!
# The density of bad challenges in the front

At a reachable boundary `h` that is in the front of the run (`FrontAt`) and not in the opening
(`TailAt`), every reachable reading `r` of `h` with fewer columns is doomed iff
`b && (stackCands s ρ W_r).all f` (`leanVmDoomDecides`). `frontCands` collects, at every sizes and
rate, the candidates of `h`'s first word that are candidates of a doomed reading's first word: at
most `listMax` of them (`frontCands_ncard`, via `candidates_mono`). leanVM's specification at that
family (`frontSpec`) is doomed at `h` (`frontSpec_D`), and no bad challenge leaves it in doom: a
group end `h ++ g` past a doomed reading that is not doomed after `g` is in the front again
(`doom_split`; a `TailAt (h ++ g)` would put its read inside `h`), where the specification's doom
at `h ++ g` would make the reading's doom after `g` hold (`frontSpec_not_D`). So the share of bad
challenges is at most the escape probability of the specification's doom (`esc_le_esc`), which
`Spec.esc_le_V` and the specification's bound make at most `2^-128` (`frontDensity`).
-/

namespace Recursion.Density

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa LeanVM.Protocol.Whir.Sound
open Recursion.Doom
open scoped ENNReal

@[expose] public section

/-! ## Readings -/

/-- A reading with fewer columns is alike up to the words. -/
theorem sameH_of_readsFewer {r h : List Ev} (hf : ReadsFewer r h) : SameH h r :=
  (List.Forall₂.flip hf).imp fun {e e₀} he ↦ by
    rcases he with rfl | ⟨ht, w, W, W', rfl, rfl, -⟩
    · exact sameEv_refl _
    · exact .inr ⟨ht, w, W', W, rfl, rfl⟩

/-- **The first word of a reading lists fewer columns** than the first word of the history. -/
theorem listsFewer_firstWord : ∀ {r h : List Ev}, ReadsFewer r h → ∀ {W W' : Word},
    firstWord r = some W → firstWord h = some W' → ListsFewer W W'
  | _, _, .nil => by simp [firstWord, commits]
  | _, _, .cons (a := e₀) (b := e) he hs => by
    intro h1 h2
    rcases he with rfl | ⟨ht, w, V, V', rfl, rfl, hl⟩
    · cases e₀ with
      | commit ht w V =>
        simp only [firstWord, commits, List.head?_cons, Option.map_some, Option.some.injEq] at h1 h2
        subst h1 h2
        exact fun _ ↦ .inr rfl
      | read _ | sample _ | grind _ | query _ =>
        exact listsFewer_firstWord hs (by simpa [firstWord, commits] using h1)
          (by simpa [firstWord, commits] using h2)
    · simp only [firstWord, commits, List.head?_cons, Option.map_some, Option.some.injEq] at h1 h2
      subst h1 h2
      exact hl

/-- **The candidates of a reading are candidates of the history**, at an admissible shape. -/
theorem mem_stackCands_of_listsFewer {prog : LeanIsaProgram} {s : Sizes} {ρ : ℕ}
    (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ) {W W' : Word} (hl : ListsFewer W W')
    {q : Column (verifierLayout prog s).stackLog} (hq : q ∈ stackCands prog s ρ W) :
    q ∈ stackCands prog s ρ W' := by
  rw [stackCands, mem_candList_thrOf hw] at hq ⊢
  refine candidates_mono (fun v hv ↦ ?_) hq
  rcases hl v with h0 | h0
  · simp [Listed, h0] at hv
  · exact h0.symm

/-- The computed candidates of a word are at most `listMax`, at an admissible shape. -/
theorem stackCands_ncard_le {prog : LeanIsaProgram} {s : Sizes} {ρ : ℕ}
    (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ) (W : Word) :
    {q | q ∈ stackCands prog s ρ W}.ncard ≤
      (code₀ (verifierLayout prog s).stackLog ρ).listMax := by
  obtain ⟨level, rest, hc⟩ := Sound.exists_ladder hw
  obtain ⟨-, hμ, hκ, hR, -⟩ := Whir.Params.deployed_spec_hyps hw hc
  have he : {q | q ∈ stackCands prog s ρ W} = Candidates (verifierLayout prog s).stackLog ρ
      (code₀ (verifierLayout prog s).stackLog ρ).thr W := by
    ext q
    exact mem_candList_thrOf hw W q
  rw [he]
  exact candidates_ncard_le _ hκ hR hμ W

/-- Samples extend a reachable reading alike to a reachable history. -/
theorem reachable_append_samples {P : VerifierProgram Bool} {r h : List Ev} (hs : SameH h r)
    (hr : P.Reachable r) : ∀ g : List Ev, (∀ e ∈ g, ∃ c, e = Ev.sample c) →
      P.Reachable (h ++ g) → P.Reachable (r ++ g) := by
  intro g
  induction g using List.reverseRecOn with
  | nil => intro _ _; simpa using hr
  | append_singleton g e ih =>
    intro hg hrg
    obtain ⟨c, rfl⟩ := hg e (by simp)
    rw [← List.append_assoc] at hrg ⊢
    have hrg' := reachable_of_snoc hrg
    have ih' := ih (fun e he ↦ hg e (List.mem_append_left _ he)) hrg'
    obtain ⟨q, hq⟩ := VerifierProgram.Reach.after_isSome (VerifierProgram.reach_nil_iff.2 hrg)
    obtain ⟨p, hp⟩ := VerifierProgram.Reach.after_isSome (VerifierProgram.reach_nil_iff.2 hrg')
    rw [VerifierProgram.after_snoc _ hp] at hq
    cases p with
    | sample k =>
      refine .sample (k := k) c ih' ?_
      rw [← after_sameH (hs.append (sameH_refl g)), hp]
    | _ => simp [VerifierProgram.after] at hq

/-! ## Escape probabilities along challenges -/

/-- Every event of `g` is a challenge or an opening. -/
def SamplesQueries (g : List Ev) : Prop :=
  ∀ e ∈ g, (∃ c, e = Ev.sample c) ∨ ∃ rows, e = Ev.query rows

/-- **A doom that holds wherever another does has the smaller escape probability**, along the
challenges and openings after a reachable history. -/
theorem esc_le_esc {P : VerifierProgram Bool} {D D' : List Ev → Prop} {h : List Ev}
    (H : ∀ l, P.Reachable (h ++ l) → SamplesQueries l → D' (h ++ l) → D (h ++ l)) :
    ∀ (q : VerifierProgram Bool) (l : List Ev), P.Reachable (h ++ l) →
      P.after (h ++ l) = some q → SamplesQueries l → esc D (h ++ l) q ≤ esc D' (h ++ l) q
  | .ret true, l, hl, _, hg => by
    simp only [esc]
    by_cases hD' : D' (h ++ l)
    · simp [H l hl hg hD', hD']
    · simp only [hD', ↓reduceIte]; split_ifs <;> simp
  | .ret false, l, _, _, _ => by simp [esc]
  | .fail, l, _, _, _ => by simp [esc]
  | .read k, l, hl, _, hg => by
    simp only [esc]
    by_cases hD' : D' (h ++ l)
    · simp [H l hl hg hD', hD']
    · simp only [hD', ↓reduceIte]; split_ifs <;> simp
  | .grind b k, l, hl, _, hg => by
    simp only [esc]
    by_cases hD' : D' (h ++ l)
    · simp [H l hl hg hD', hD']
    · simp only [hD', ↓reduceIte]; split_ifs <;> simp
  | .commit ht w k, l, hl, _, hg => by
    simp only [esc]
    by_cases hD' : D' (h ++ l)
    · simp [H l hl hg hD', hD']
    · simp only [hD', ↓reduceIte]; split_ifs <;> simp
  | .sample k, l, hl, ha, hg => by
    simp only [esc]
    gcongr with c
    have hl' : P.Reachable (h ++ (l ++ [Ev.sample c])) := by
      rw [← List.append_assoc]; exact .sample c hl ha
    have hh := esc_le_esc H (k c) (l ++ [Ev.sample c]) hl'
      (by rw [← List.append_assoc, VerifierProgram.after_snoc _ ha]; simp [VerifierProgram.after])
      (fun e he ↦ by
        rcases List.mem_append.1 he with he | he
        · exact hg e he
        · exact .inl ⟨c, List.mem_singleton.1 he⟩)
    rwa [← List.append_assoc] at hh
  | .query i ps k, l, hl, ha, hg => by
    simp only [esc]
    split
    · rename_i rows hans
      have hl' : P.Reachable (h ++ (l ++ [Ev.query rows])) := by
        rw [← List.append_assoc]; exact .query hl ha hans
      have hh := esc_le_esc H (k rows) (l ++ [Ev.query rows]) hl'
        (by rw [← List.append_assoc, VerifierProgram.after_snoc _ ha]; simp [VerifierProgram.after])
        (fun e he ↦ by
          rcases List.mem_append.1 he with he | he
          · exact hg e he
          · exact .inr ⟨rows, List.mem_singleton.1 he⟩)
      rwa [← List.append_assoc] at hh
    · exact le_rfl

/-! ## The candidate family of a boundary -/

variable (prog : LeanIsaProgram) (input : PublicInput)

/-- **A doomed reading of `h`**: a reachable history with fewer columns than `h`, doomed for
leanVM's certificate. -/
def DoomedReading (h r : List Ev) : Prop :=
  ReadsFewer r h ∧ (programOf prog input).Reachable r ∧ (leanVmCert prog input).D r

open Classical in
/-- **The front's candidate family at `h`**: at sizes `s` and rate `ρ`, the candidates of the
word `W` that are candidates of the first word of a doomed reading of `h`. -/
noncomputable def frontCands (h : List Ev) (W : Word) (s : Sizes) (ρ : ℕ) :
    List (Column (verifierLayout prog s).stackLog) :=
  (stackCands prog s ρ W).filter fun q ↦
    decide (∃ r W', DoomedReading prog input h r ∧ firstWord r = some W' ∧
      q ∈ stackCands prog s ρ W')

/-- The front's candidate family has at most `listMax` members at an admissible shape. -/
theorem frontCands_ncard (h : List Ev) (W : Word) (s : Sizes) (ρ : ℕ)
    (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ) :
    {q | q ∈ frontCands prog input h W s ρ}.ncard ≤
      (code₀ (verifierLayout prog s).stackLog ρ).listMax :=
  (Set.ncard_le_ncard (fun _ hq ↦ List.mem_of_mem_filter hq)
    (List.finite_toSet _)).trans (stackCands_ncard_le hw W)

open Classical in
/-- A candidate of a doomed reading's first word lies in the front's candidate family, at an
admissible shape. -/
theorem mem_frontCands {h r : List Ev} {W W' : Word} (hd : DoomedReading prog input h r)
    (hW : firstWord h = some W) (hW' : firstWord r = some W') {s : Sizes} {ρ : ℕ}
    (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    {q : Column (verifierLayout prog s).stackLog} (hq : q ∈ stackCands prog s ρ W') :
    q ∈ frontCands prog input h W s ρ := by
  refine List.mem_filter.2 ⟨mem_stackCands_of_listsFewer hw
    (listsFewer_firstWord hd.1 hW' hW) hq, decide_eq_true ⟨r, W', hd, hW', hq⟩⟩

open Classical in
/-- A member of the front's candidate family is a candidate of a doomed reading's first word. -/
theorem exists_of_mem_frontCands {h : List Ev} {W : Word} {s : Sizes} {ρ : ℕ}
    {q : Column (verifierLayout prog s).stackLog} (hq : q ∈ frontCands prog input h W s ρ) :
    ∃ r W', DoomedReading prog input h r ∧ firstWord r = some W' ∧
      q ∈ stackCands prog s ρ W' :=
  of_decide_eq_true (List.mem_filter.1 hq).2

/-! ## The front's density -/

/-- **An opening reached by challenges is reached before them**: a `TailAt` at `h ++ g`, `g` only
challenges, has its read inside `h`. -/
theorem tailAt_of_append {h g : List Ev} (hrg : (programOf prog input).Reachable (h ++ g))
    (hg : ∀ e ∈ g, ∃ c, e = Ev.sample c) (hT : TailAt prog input (h ++ g)) :
    TailAt prog input h := by
  obtain ⟨s, ρ, cl, y, ρ', k, b, f, -, hfk, ⟨x, hx⟩, hA, hQ⟩ := hT
  have hkh : k < h.length := by
    by_contra hk
    rw [List.getElem?_append_right (by omega)] at hx
    obtain ⟨c, hc⟩ := hg _ (List.mem_of_getElem? hx)
    cases hc
  rw [List.take_append_of_le_length hkh.le] at hfk hQ
  exact ⟨s, ρ, cl, y, ρ', k, b, f, hkh, hfk, ⟨x, by rwa [List.getElem?_append_left hkh] at hx⟩,
    fun _ ↦ hA hrg, hQ⟩

/-- A bad challenge on `h` has a doomed reading of `h`. -/
theorem doomedReading_of_bad {h h_e : List Ev} (hb : BadChallenges (seededLeanVm prog input) h h_e) :
    ∃ r, DoomedReading prog input h r := by
  obtain ⟨-, -, r, hrf, hrr, hD, -⟩ := hb
  exact ⟨r, hrf, hrr, hD⟩

/-- A boundary without a doomed reading has no bad challenges: their share is `0`. -/
theorem badShare_eq_zero {h : List Ev} {p : VerifierProgram Bool}
    (hr : (programOf prog input).Reachable h) (hp : (programOf prog input).after h = some p)
    (hex : ¬ ∃ r, DoomedReading prog input h r) : badShare (seededLeanVm prog input) h p = 0 := by
  have hle := esc_le_esc (P := programOf prog input)
    (D := fun h_e ↦ ¬ BadChallenges (seededLeanVm prog input) h h_e) (D' := fun _ ↦ True) (h := h)
    (fun _ _ _ _ hb ↦ hex (doomedReading_of_bad prog input hb)) p []
    (by rwa [List.append_nil]) (by rwa [List.append_nil]) (by simp [SamplesQueries])
  rw [List.append_nil] at hle
  exact le_antisymm (hle.trans (Spec.esc_le_V (Spec.forever (Pre := fun _ ↦ False) (εmax := 0)
    (L := 0)) p hr hp)) zero_le

/-- **The doom of a doomed reading of a boundary in the front** is the front's conjunction at
the reading's first word. -/
theorem doom_of_doomedReading {h r : List Ev} {s : Sizes} {ρ : ℕ} {b : Bool}
    {f : Column (verifierLayout prog s).stackLog → Bool}
    (hform : ∀ (cands : CandSource prog) (tail : DoomTail prog) h' W, SameH h h' →
      firstWord h' = some W →
        leanVmWith deployedSegments prog input cands tail h' = (b && (cands s ρ W).all f))
    (hsome : (firstWord h).isSome) (hd : DoomedReading prog input h r) :
    ∃ W, firstWord r = some W ∧ b = true ∧ ∀ q ∈ stackCands prog s ρ W, f q = true := by
  obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1
    (by rw [← isSome_firstWord_sameH (sameH_of_readsFewer hd.1)]; exact hsome)
  have h1 := (leanVmDoomDecides prog input r hd.2.1).2 hd.2.2
  rw [leanVmDoom, doomAt, hform _ _ r W (sameH_of_readsFewer hd.1) hW] at h1
  simp only [Bool.and_eq_true, List.all_eq_true] at h1
  exact ⟨W, hW, h1.1, h1.2⟩

/-- **The density of bad challenges in the front**: at a reachable boundary in the front of the
run and not in the opening, the share of bad challenges, discounted by the proof of work before
the group, is at most `2^-128`. -/
theorem frontDensity (h : List Ev) (p : VerifierProgram Bool)
    (hr : (programOf prog input).Reachable h) (hb : Boundary h)
    (hp : (programOf prog input).after h = some p) (hF : FrontAt prog input h)
    (hT : ¬ TailAt prog input h) :
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * badShare (seededLeanVm prog input) h p ≤ (2 : ℝ≥0∞)⁻¹ ^ 128 := by
  by_cases hex : ∃ r, DoomedReading prog input h r
  swap
  · rw [badShare_eq_zero prog input hr hp hex, mul_zero]
    exact zero_le
  obtain ⟨r₀, hd₀⟩ := hex
  rcases hF with hF | ⟨s, ρ, b, f, hsome, hadm, hform⟩
  · have h1 := (leanVmDoomDecides prog input r₀ hd₀.2.1).2 hd₀.2.2
    rw [leanVmDoom, doomAt, hF _ _ r₀ (sameH_of_readsFewer hd₀.1)] at h1
    cases h1
  have hne : h ≠ [] := by
    rintro rfl
    have hl := hd₀.1.length_eq
    rw [List.length_nil, List.length_eq_zero_iff] at hl
    subst hl
    exact leanVmCert_D_nil hd₀.2.2
  obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 hsome
  have hdec := decides_frontSpecWith prog input (frontCands prog input h W)
    (frontCands_ncard prog input h W)
  -- The specification is doomed at `h`.
  have hDh : (frontSpec prog input (frontCands prog input h W)
      (frontCands_ncard prog input h W)).D [] h := by
    refine (hdec [] h rfl (VerifierProgram.reach_nil_iff.2 hr) hne).1 ?_
    beta_reduce
    rw [hform _ _ h W (sameH_refl h) hW]
    obtain ⟨_, _, hb1, _⟩ := doom_of_doomedReading prog input hform hsome hd₀
    simp only [hb1, Bool.true_and, List.all_eq_true]
    intro q hq
    obtain ⟨r, Wr, hd, hWr, hqr⟩ := exists_of_mem_frontCands prog input hq
    obtain ⟨Wr', hWr', -, hf⟩ := doom_of_doomedReading prog input hform hsome hd
    rw [hWr] at hWr'
    cases hWr'
    exact hf q hqr
  -- No bad challenge leaves it in doom.
  have hbad : ∀ g, (programOf prog input).Reachable (h ++ g) → SamplesQueries g →
      (frontSpec prog input (frontCands prog input h W)
        (frontCands_ncard prog input h W)).D [] (h ++ g) →
      ¬ BadChallenges (seededLeanVm prog input) h (h ++ g) := by
    rintro g hrg hg hD ⟨-, hno, r, hrf, hrr, hDr, hnD⟩
    simp only [OpensColumns, List.drop_left] at hnD hno
    have hgs : ∀ e ∈ g, ∃ c, e = Ev.sample c := fun e he ↦ (hg e he).resolve_right
      (by rintro ⟨rows, rfl⟩; exact hno ⟨rows, he⟩)
    have hrg' := reachable_append_samples (sameH_of_readsFewer hrf) hrr g hgs hrg
    have hDg := (hdec [] (h ++ g) rfl (VerifierProgram.reach_nil_iff.2 hrg)
      (by simp [hne])).2 hD
    beta_reduce at hDg
    have hnDg : leanVmDoom prog input (r ++ g) = false := by
      rcases hq : leanVmDoom prog input (r ++ g)
      · rfl
      · exact absurd ((leanVmDoomDecides prog input _ hrg').1 hq) hnD
    rcases doom_split prog input (h ++ g) hrg with hF' | hT'
    · rcases hF' with hF' | ⟨s₂, ρ₂, b₂, f₂, -, hadm₂, hform₂⟩
      · rw [hF' _ _ (h ++ g) (sameH_refl _)] at hDg
        cases hDg
      · obtain ⟨Wr, hWr, -⟩ := doom_of_doomedReading prog input hform hsome ⟨hrf, hrr, hDr⟩
        rw [hform₂ _ _ (h ++ g) W (sameH_refl _) (firstWord_append hW g)] at hDg
        rw [leanVmDoom, doomAt, hform₂ _ _ (r ++ g) Wr
          ((sameH_of_readsFewer hrf).append (sameH_refl g))
          (firstWord_append hWr g)] at hnDg
        simp only [Bool.and_eq_true, List.all_eq_true] at hDg
        rw [hDg.1, Bool.true_and, List.all_eq_false] at hnDg
        obtain ⟨q, hq, hfq⟩ := hnDg
        exact hfq (hDg.2 q (mem_frontCands prog input ⟨hrf, hrr, hDr⟩ hW hWr (hadm₂ hrg) hq))
    · exact hT (tailAt_of_append prog input hrg hgs hT')
  have hle := esc_le_esc (P := programOf prog input)
    (D := fun h_e ↦ ¬ BadChallenges (seededLeanVm prog input) h h_e)
    (D' := (frontSpec prog input (frontCands prog input h W)
      (frontCands_ncard prog input h W)).D []) (h := h) hbad p []
    (by rwa [List.append_nil]) (by rwa [List.append_nil]) (by simp [SamplesQueries])
  rw [List.append_nil] at hle
  rw [min_eq_left (grindBits_le_of_reachable _ _ hr)]
  calc (2 : ℝ≥0∞)⁻¹ ^ grindBits h * badShare (seededLeanVm prog input) h p
      ≤ (2 : ℝ≥0∞)⁻¹ ^ grindBits h * (frontSpec prog input (frontCands prog input h W)
          (frontCands_ncard prog input h W)).V [] h :=
        by gcongr; exact hle.trans (Spec.esc_le_V _ p hr hp)
    _ ≤ εLean := Spec.bound _ (VerifierProgram.reach_nil_iff.2 hr) hne
        ((endsMove_iff_boundary hne).2 hb) hDh

end
end Recursion.Density
