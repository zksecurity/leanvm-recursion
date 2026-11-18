/-
  Recursion.Density.Rules

  The bad group ends of a specification, read with fewer columns, and the rules that bound their
  probability through the specification calculus: sequencing, consequence, case splits, and the
  leaves.
-/

module

public import Recursion.Density.Lesc
public import Recursion.BadChallenges
public import LeanVM.Protocol.Compile.SpecRules.Leaves

/-!
# Bad group ends through the specification calculus

For a specification `S : Spec p Pre Post εmax L T`, a group of challenges of `p` is *bad* when it
opens no column and some reading of the run with fewer listed columns (`ReadsFewer`) is doomed
before the group and not after it:

* `LocalBad S h₀ l h'`: the group from the local boundary `l` after `h₀` ends at `h'` with bad
  challenges;
* `StartBad S h₀ h'`: the group at the start of `p` after `h₀` ends at `h'` with bad challenges,
  for readings of `h₀` satisfying `Pre`.

`LocalOK S ε` and `StartOK S ε` say that the probability of a bad end (`lesc`) is at most `ε` at
every local boundary of `S` and at its start. The rules:

* `localOK_bind`, `startOK_bind`: for `S.bind F`, inside `p` the group is `p`'s (a return of `p`
  in doom gives the follower's precondition by `S.post`), at the junction it is the start group
  of `f a` (from `Post a`), after it `f a`'s; under `Join p f`: where `p` returns right after a
  challenge, `f` does not start with one.
* `localOK_mono`, `startOK_mono`, `localOK_congr`, `startOK_congr`, `localOK_ite`, `startOK_ite`.
* The leaves: a program without challenges (`localOK_of_noChal`), a move-free program has no local
  boundary (`localOK_of_noMoves`), a challenge with the union count over readings
  (`startOK_sampleE`), and a move-free sub-program with the union expectation over readings
  (`startOK_ofNoMove`), zero for one that opens a column on every run (`MustOpen`).
-/

namespace Recursion.Density

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram

@[expose] public section

variable {α β : Type} {p : VerifierProgram α} {Pre : List Ev → Prop} {Post : α → List Ev → Prop}
  {εmax L T : ENNReal}

/-! ## Bad group ends -/

/-- The group from the local run `l` after `h₀` ends at `h'` with bad challenges: no opening, and a
run read with fewer columns is doomed at `l` and not after the group. -/
def LocalBad (S : Spec p Pre Post εmax L T) (h₀ l h' : List Ev) : Prop :=
  ∃ g, h' = h₀ ++ l ++ g ∧ (∀ rows, Ev.query rows ∉ g) ∧ ∃ h₀' l', ReadsFewer h₀' h₀ ∧
    ReadsFewer l' l ∧ p.Reach h₀' l' ∧ S.D h₀' l' ∧ ¬ S.D h₀' (l' ++ g)

/-- The group at the start ends at `h'` with bad challenges, from a reading of `h₀` with fewer
columns that satisfies the precondition. -/
def StartBad (S : Spec p Pre Post εmax L T) (h₀ h' : List Ev) : Prop :=
  ∃ g, h' = h₀ ++ g ∧ (∀ rows, Ev.query rows ∉ g) ∧ ∃ h₀', ReadsFewer h₀' h₀ ∧ Pre h₀' ∧ ¬ S.D h₀' g

/-- **The bad ends of the groups at the local boundaries are at most `ε`.** -/
def LocalOK (S : Spec p Pre Post εmax L T) (ε : ENNReal) : Prop :=
  ∀ h₀ l, p.Reach h₀ l → l ≠ [] → EndsMove l → ∀ n, p.after l = some n → IsChal n →
    lesc (fun h' ↦ ¬ LocalBad S h₀ l h') (h₀ ++ l) n ≤ ε

/-- **The bad ends of the group at the start are at most `ε`.** -/
def StartOK (S : Spec p Pre Post εmax L T) (ε : ENNReal) : Prop :=
  ∀ h₀, IsChal p → lesc (fun h' ↦ ¬ StartBad S h₀ h') h₀ p ≤ ε

/-! ## Readings -/

theorem take_length_append (l₁ l₂ : List Ev) : (l₁ ++ l₂).take l₁.length = l₁ := by simp

theorem drop_length_append (l₁ l₂ : List Ev) : (l₁ ++ l₂).drop l₁.length = l₂ := by simp

/-- A reading of a history along which `p` has not returned: `p` has not returned along it. -/
theorem retSplit_eq_none_of_readsFewer {l' l : List Ev} (hh : ReadsFewer l' l)
    (hs : p.retSplit l = none) : p.retSplit l' = none := by
  rcases hs' : p.retSplit l' with _ | ⟨a, l₁, l₂⟩
  · rfl
  · obtain ⟨he, ha⟩ := retSplit_eq_some_iff.1 hs'
    have ht : ReadsFewer l₁ (l.take l₁.length) := by
      have := hh.take l₁.length
      rwa [he, take_length_append] at this
    have ha' : p.after (l.take l₁.length) = some (.ret a) :=
      (after_eq_of_readsFewer ht p).symm.trans ha
    have := retSplit_of_after p (l.take l₁.length) (l.drop l₁.length) ha'
    rw [List.take_append_drop, hs] at this
    exact absurd this (by simp)

/-- A reading of a history along which `p` returns: `p` returns at the reading's prefix. -/
theorem retSplit_of_readsFewer {l' l : List Ev} (hh : ReadsFewer l' l) {a : α} {l₁ l₂ : List Ev}
    (hs : p.retSplit l = some (a, l₁, l₂)) :
    p.retSplit l' = some (a, l'.take l₁.length, l'.drop l₁.length) ∧
      ReadsFewer (l'.take l₁.length) l₁ ∧ ReadsFewer (l'.drop l₁.length) l₂ := by
  obtain ⟨he, ha⟩ := retSplit_eq_some_iff.1 hs
  have ht : ReadsFewer (l'.take l₁.length) l₁ := by
    have := hh.take l₁.length
    rwa [he, take_length_append] at this
  have hd : ReadsFewer (l'.drop l₁.length) l₂ := by
    have := hh.drop l₁.length
    rwa [he, drop_length_append] at this
  refine ⟨?_, ht, hd⟩
  have ha' : p.after (l'.take l₁.length) = some (.ret a) := (after_eq_of_readsFewer ht p).trans ha
  have := retSplit_of_after p _ (l'.drop l₁.length) ha'
  rwa [List.take_append_drop] at this

/-- A local run extended by the challenges the program draws is a local run. -/
theorem reach_append_samples {h₀ g : List Ev} (hg : ∀ e ∈ g, ∃ c, e = Ev.sample c) :
    ∀ {l : List Ev} {r : VerifierProgram α}, p.Reach h₀ l → p.after (l ++ g) = some r →
      p.Reach h₀ (l ++ g) := by
  induction g with
  | nil => intro l r hl _; simpa using hl
  | cons e g ih =>
    intro l r hl ha
    obtain ⟨c, rfl⟩ := hg _ List.mem_cons_self
    obtain ⟨q, hq⟩ := hl.after_isSome
    rw [VerifierProgram.after_append, hq, Option.bind_some] at ha
    cases q with
    | sample k =>
      have h2 : p.after (l ++ [Ev.sample c]) = some (k c) := by
        rw [VerifierProgram.after_append_single _ hq]; simp [VerifierProgram.after]
      have h3 : p.after ((l ++ [Ev.sample c]) ++ g) = some r := by
        rw [VerifierProgram.after_append, h2, Option.bind_some]
        simpa only [VerifierProgram.after] using ha
      have := ih (fun e he ↦ hg e (List.mem_cons_of_mem _ he)) (.sample c hl hq) h3
      simpa using this
    | _ => simp [VerifierProgram.after] at ha

/-! ## Sequencing -/

/-- **No group across the junction**: where `p` returns right after a challenge, the follower does
not start with a challenge. -/
def Join (p : VerifierProgram α) (f : α → VerifierProgram β) : Prop :=
  ∀ l a, p.after l = some (.ret a) → l ≠ [] → ¬ EndsMove l → ¬ IsChal (f a)

/-- A program without challenges returns only at its start or after a prover move. -/
theorem join_of_noChal (hp : NoChal p) (f : α → VerifierProgram β) : Join p f := by
  intro l a ha hne hnm
  exfalso
  obtain ⟨l₀, e, rfl⟩ := (List.eq_nil_or_concat l).resolve_left hne
  rw [List.concat_eq_append] at ha hnm
  rw [VerifierProgram.after_append] at ha
  rcases hq : p.after l₀ with _ | q
  · simp [hq] at ha
  · rw [hq, Option.bind_some] at ha
    have hqc := hp.after hq
    cases e with
    | read x => exact hnm (by simp [EndsMove])
    | grind b => exact hnm (by simp [EndsMove])
    | commit ht w W => exact hnm (by simp [EndsMove])
    | sample c => cases hqc <;> simp [VerifierProgram.after] at ha
    | query rows => cases hqc <;> simp [VerifierProgram.after] at ha

/-- A follower that never starts with a challenge. -/
theorem join_of_stops {f : α → VerifierProgram β} (hf : ∀ a, ¬ IsChal (f a)) : Join p f :=
  fun _ a _ _ _ ↦ hf a

section Bind

variable {f : α → VerifierProgram β} {Q : β → List Ev → Prop} {Lp Lf : ENNReal}
  {S : Spec p Pre Post εmax Lp Lf} {F : ∀ a, Spec (f a) (Post a) Q εmax Lf T} {ε : ENNReal}

/-- Outside the composite's doom after challenges from a run of `p`, outside `p`'s doom: a return
of `p` in doom would give the follower's start doom. -/
theorem not_D_of_not_bindD {h₀' l g : List Ev} {r : VerifierProgram α} (hr : p.Reach h₀' l)
    (hg : ∀ e ∈ g, ∃ c, e = Ev.sample c) (ha : p.after (l ++ g) = some r)
    (hD : ¬ Spec.bindD S F h₀' (l ++ g)) : ¬ S.D h₀' (l ++ g) := by
  intro hS
  apply hD
  rcases hs : p.retSplit (l ++ g) with _ | ⟨a, l₁, l₂⟩
  · exact (Spec.bindD_none hs).2 hS
  · obtain ⟨he, h1⟩ := retSplit_eq_some_iff.1 hs
    have h₂ : l₂ = [] := by
      rw [he, VerifierProgram.after_append, h1, Option.bind_some] at ha
      cases l₂ with
      | nil => rfl
      | cons e es => cases e <;> simp [VerifierProgram.after] at ha
    subst h₂
    rw [List.append_nil] at he
    rw [← he] at h1
    have hR := reach_append_samples hg hr h1
    refine (Spec.bindD_some hs).2 ⟨fun _ ↦ he ▸ hS, (F a).start_D _ ?_⟩
    rw [← he]
    exact S.post hR h1 hS

/-- A composite in a challenge inside `p` is `p`'s node, which draws it. -/
theorem isChal_of_bind {q : VerifierProgram α} (hq : ∀ a, q ≠ .ret a) (hc : IsChal (q.bind f)) :
    IsChal q := by
  cases q with
  | ret a => exact absurd rfl (hq a)
  | _ => exact hc

/-- **Sequencing, local boundaries.** -/
theorem localOK_bind (hS : LocalOK S ε) (hFs : ∀ a, StartOK (F a) ε) (hFl : ∀ a, LocalOK (F a) ε)
    (hj : Join p f) : LocalOK (S.bind F) ε := by
  intro h₀ l hl hne hm n hn hc
  rcases reach_bind_pos hl with ⟨hs, hr, q, hq, hnr, hb⟩ | ⟨a, l₁, l₂, hs, he, h1, ha1, h2, hb⟩
  · rw [hb, Option.some.injEq] at hn
    subst hn
    refine le_trans (lesc_bind_le f q (h₀ ++ l) ?_ ?_)
      (hS h₀ l hr hne hm q hq (isChal_of_bind hnr hc))
    · intro g a hg ha
      have hg0 : g ≠ [] := by
        rintro rfl
        simp only [VerifierProgram.after, Option.some.injEq] at ha
        exact hnr a ha
      refine hj (l ++ g) a ?_ (by simp [hne]) (not_endsMove_append hg hg0)
      rw [VerifierProgram.after_append, hq, Option.bind_some]
      exact ha
    · intro g r hg ha _ hD
      obtain ⟨g', he', hno, h₀', l', hh₀, hhl, hr', hD₁, hD₂⟩ := not_not.mp hD
      obtain rfl : g' = g := (List.append_cancel_left he'.symm)
      refine not_not.mpr ⟨g', rfl, hno, h₀', l', hh₀, hhl, ?_⟩
      have hs' := retSplit_eq_none_of_readsFewer hhl hs
      have hr'' : p.Reach h₀' l' := reach_of_reach_bind hr' hs'
      refine ⟨hr'', (Spec.bindD_none (S := S) (F := F) hs').1 hD₁, ?_⟩
      have hafter : p.after (l' ++ g') = some r := by
        rw [after_eq_of_readsFewer (hhl.append (readsFewer_refl g')) p,
          VerifierProgram.after_append, hq, Option.bind_some]
        exact ha
      exact not_D_of_not_bindD hr'' (samples_of_chalOnly hg hno) hafter hD₂
  · by_cases h₂ : l₂ = []
    · subst h₂
      rw [List.append_nil] at he
      subst he
      have hn' : f a = n := by
        rw [hb] at hn
        simpa only [VerifierProgram.after, Option.some.injEq] using hn
      subst hn'
      refine le_trans (lesc_anti ?_ _ _) (hFs a (h₀ ++ l) hc)
      intro h' hns hbad
      apply hns
      obtain ⟨g, rfl, hno, h₀', l', hh₀, hhl, hr', hD₁, hD₂⟩ := hbad
      have ha' : p.after l' = some (.ret a) := (after_eq_of_readsFewer hhl p).trans ha1
      have hs' := retSplit_self ha'
      have hD₁' := (Spec.bindD_some (S := S) (F := F) hs').1 hD₁
      obtain ⟨hp', -⟩ := reach_of_reach_bind_of_retSplit hr' hs'
      have hpost := S.post hp' ha' (hD₁'.1 rfl)
      have hg : g ≠ [] := by
        rintro rfl
        exact hD₂ (by simpa using hD₁)
      refine ⟨g, by simp, hno, h₀' ++ l', hh₀.append hhl, hpost, fun hF ↦ hD₂ ?_⟩
      exact (Spec.bindD_after (S := S) (F := F) (retSplit_append g hs') hg).2 hF
    · subst he
      have hn' : (f a).after l₂ = some n := hb.symm.trans hn
      rw [← List.append_assoc]
      refine le_trans (lesc_anti ?_ _ _)
        (hFl a (h₀ ++ l₁) l₂ h2 h₂ ((endsMove_append h₂).1 hm) n hn' hc)
      intro h' hns hbad
      apply hns
      obtain ⟨g, rfl, hno, h₀', l', hh₀, hhl, hr', hD₁, hD₂⟩ := hbad
      obtain ⟨hs', ht, hd⟩ := retSplit_of_readsFewer hhl hs
      have h₂' : l'.drop l₁.length ≠ [] := by
        intro h0
        rw [h0] at hd
        exact h₂ (List.forall₂_nil_left_iff.mp hd)
      have hs'' := retSplit_append g hs'
      replace hD₁ := (Spec.bindD_after (S := S) (F := F) hs' h₂').1 hD₁
      replace hD₂ : ¬ (F a).D (h₀' ++ l'.take l₁.length) (l'.drop l₁.length ++ g) :=
        fun h ↦ hD₂ ((Spec.bindD_after (S := S) (F := F) hs'' (by simp [h₂'])).2 h)
      obtain ⟨-, hfr⟩ := reach_of_reach_bind_of_retSplit hr' hs'
      exact ⟨g, by simp, hno, h₀' ++ l'.take l₁.length, l'.drop l₁.length, hh₀.append ht, hd,
        hfr, hD₁, hD₂⟩

/-- **Sequencing, the start.** -/
theorem startOK_bind (hS : StartOK S ε) (hF : ∀ a, StartOK (F a) ε) (hj : Join p f) :
    StartOK (S.bind F) ε := by
  intro h₀ hc
  by_cases hret : ∃ a, p = .ret a
  · obtain ⟨a, rfl⟩ := hret
    refine le_trans (lesc_anti ?_ _ _) (hF a h₀ hc)
    intro h' hns hbad
    apply hns
    obtain ⟨g, rfl, hno, h₀', hh, hpre, hD⟩ := hbad
    have hpost : Post a h₀' := by
      simpa using S.post .nil (by simp [VerifierProgram.after]) (S.start_D h₀' hpre)
    have hs : (VerifierProgram.ret a).retSplit g = some (a, [], g) :=
      retSplit_eq_some_iff.2 ⟨by simp, by simp [VerifierProgram.after]⟩
    have hg : g ≠ [] := by
      rintro rfl
      exact hD ((S.bind F).start_D h₀' hpre)
    refine ⟨g, rfl, hno, h₀', hh, hpost, fun hF ↦ hD ?_⟩
    exact (Spec.bindD_after (S := S) (F := F) hs hg).2 (by simpa using hF)
  · have hnr : ∀ a, p ≠ .ret a := fun a h ↦ hret ⟨a, h⟩
    refine le_trans (lesc_bind_le f p h₀ ?_ ?_) (hS h₀ (isChal_of_bind hnr hc))
    · intro g a hg ha
      have hg0 : g ≠ [] := by
        rintro rfl
        simp only [VerifierProgram.after, Option.some.injEq] at ha
        exact hnr a ha
      refine hj g a ha hg0 ?_
      simpa using not_endsMove_append (l := []) hg hg0
    · intro g r hg ha _ hD
      obtain ⟨g', he', hno, h₀', hh, hpre, hD'⟩ := not_not.mp hD
      obtain rfl : g' = g := (List.append_cancel_left he'.symm)
      refine not_not.mpr ⟨g', rfl, hno, h₀', hh, hpre, ?_⟩
      simpa using not_D_of_not_bindD (S := S) (F := F) (l := []) .nil
        (samples_of_chalOnly hg hno) (by simpa using ha)
        (by rw [List.nil_append]; exact hD')

end Bind

/-! ## Consequence and case splits -/

section Structural

variable {Pre' : List Ev → Prop} {Post' : α → List Ev → Prop} {εmax' L' T' ε : ENNReal}

theorem localOK_mono {S : Spec p Pre Post εmax L T} {hPre : ∀ h, Pre' h → Pre h}
    {hPost : ∀ a h, Post a h → Post' a h} {hε : εmax ≤ εmax'} {hL : L ≤ L'} {hT : T' ≤ T}
    (hS : LocalOK S ε) : LocalOK (S.mono hPre hPost hε hL hT) ε := hS

theorem startOK_mono {S : Spec p Pre Post εmax L T} {hPre : ∀ h, Pre' h → Pre h}
    {hPost : ∀ a h, Post a h → Post' a h} {hε : εmax ≤ εmax'} {hL : L ≤ L'} {hT : T' ≤ T}
    (hS : StartOK S ε) : StartOK (S.mono hPre hPost hε hL hT) ε := by
  intro h₀ hc
  refine le_trans (lesc_anti ?_ _ _) (hS h₀ hc)
  rintro h' hn ⟨g, rfl, hno, h₀', hh, hpre, hD⟩
  exact hn ⟨g, rfl, hno, h₀', hh, hPre _ hpre, hD⟩

theorem localOK_congr {p' : VerifierProgram α} (h : p = p') {S : Spec p Pre Post εmax L T}
    (hS : LocalOK S ε) : LocalOK (S.congr h) ε := by
  subst h
  exact hS

theorem startOK_congr {p' : VerifierProgram α} (h : p = p') {S : Spec p Pre Post εmax L T}
    (hS : StartOK S ε) : StartOK (S.congr h) ε := by
  subst h
  exact hS

theorem localOK_ite {c : Prop} [Decidable c] {p₁ p₂ : VerifierProgram α}
    {S₁ : c → Spec p₁ Pre Post εmax L T} {S₂ : ¬ c → Spec p₂ Pre Post εmax L T}
    (h₁ : ∀ hc, LocalOK (S₁ hc) ε) (h₂ : ∀ hc, LocalOK (S₂ hc) ε) :
    LocalOK (Spec.ite S₁ S₂) ε := by
  by_cases hc : c
  · rw [Spec.ite, dite_eq_left hc]
    exact localOK_congr _ (h₁ hc)
  · rw [Spec.ite, dite_eq_right hc]
    exact localOK_congr _ (h₂ hc)

theorem startOK_ite {c : Prop} [Decidable c] {p₁ p₂ : VerifierProgram α}
    {S₁ : c → Spec p₁ Pre Post εmax L T} {S₂ : ¬ c → Spec p₂ Pre Post εmax L T}
    (h₁ : ∀ hc, StartOK (S₁ hc) ε) (h₂ : ∀ hc, StartOK (S₂ hc) ε) :
    StartOK (Spec.ite S₁ S₂) ε := by
  by_cases hc : c
  · rw [Spec.ite, dite_eq_left hc]
    exact startOK_congr _ (h₁ hc)
  · rw [Spec.ite, dite_eq_right hc]
    exact startOK_congr _ (h₂ hc)

end Structural

/-! ## Leaves -/

/-- A program without challenges has no group. -/
theorem localOK_of_noChal (hp : NoChal p) (S : Spec p Pre Post εmax L T) (ε : ENNReal) :
    LocalOK S ε :=
  fun _ _ _ _ _ _ hn hc ↦ absurd hc (hp.after hn).not_isChal

/-- A program without challenges has no group at its start. -/
theorem startOK_of_noChal (hp : NoChal p) (S : Spec p Pre Post εmax L T) (ε : ENNReal) :
    StartOK S ε :=
  fun _ hc ↦ absurd hc hp.not_isChal

/-- A move-free program has no local boundary. -/
theorem localOK_of_noMoves (hp : LeanVM.Protocol.Whir.Sound.NoMoves p)
    (S : Spec p Pre Post εmax L T) (ε : ENNReal) : LocalOK S ε := by
  intro h₀ l hl hne hm
  exfalso
  cases hl with
  | nil => exact hne rfl
  | read x _ ha => exact (hp.after ha).not_isMove trivial
  | grind _ ha => exact (hp.after ha).not_isMove trivial
  | commit w _ ha _ => exact (hp.after ha).not_isMove trivial
  | sample c _ _ => simp [EndsMove] at hm
  | query _ _ _ => simp [EndsMove] at hm

open Classical in
/-- **A challenge**: the bad ends are the challenges at which some reading in the precondition
breaks the postcondition. -/
theorem startOK_sampleE {Post : E → List Ev → Prop} {e ε : ENNReal}
    {hb : ∀ h₀, Pre h₀ → (Fintype.card E : ENNReal)⁻¹ *
      ((Finset.univ.filter fun c ↦ ¬ Post c (h₀ ++ [Ev.sample c])).card : ENNReal) ≤ e}
    (hc : ∀ h₀, (Fintype.card E : ENNReal)⁻¹ * ((Finset.univ.filter fun c ↦
      ∃ h₀', ReadsFewer h₀' h₀ ∧ Pre h₀' ∧ ¬ Post c (h₀' ++ [Ev.sample c])).card : ENNReal) ≤ ε) :
    StartOK (Spec.sampleE (Pre := Pre) (Post := Post) (εmax := εmax) (T := T) e hb) ε := by
  intro h₀ _
  refine le_trans (le_of_eq ?_) (hc h₀)
  show lesc _ h₀ (VerifierProgram.sample fun c ↦ .ret c) = _
  rw [lesc_sample]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [lesc_ret]
  have hiff : StartBad (Spec.sampleE (Pre := Pre) (Post := Post) (εmax := εmax) (T := T) e hb) h₀
      (h₀ ++ [Ev.sample c]) ↔ ∃ h₀', ReadsFewer h₀' h₀ ∧ Pre h₀' ∧
        ¬ Post c (h₀' ++ [Ev.sample c]) := by
    constructor
    · rintro ⟨g, he, -, h₀', hh, hpre, hD⟩
      obtain rfl : g = [Ev.sample c] := (List.append_cancel_left he.symm)
      exact ⟨h₀', hh, hpre, hD⟩
    · rintro ⟨h₀', hh, hpre, hD⟩
      exact ⟨[Ev.sample c], rfl, by simp, h₀', hh, hpre, hD⟩
  by_cases hbad : ∃ h₀', ReadsFewer h₀' h₀ ∧ Pre h₀' ∧ ¬ Post c (h₀' ++ [Ev.sample c])
  · simp [hiff, hbad]
  · simp [hiff, hbad]

open Classical in
/-- The indicator of a bad return of a move-free group from `h₀`: no opening, and a reading of `h₀`
in the precondition breaks the postcondition. -/
noncomputable def badRet (Pre : List Ev → Prop) (Post : α → List Ev → Prop) (h₀ : List Ev) (a : α)
    (h : List Ev) : ENNReal :=
  if NoOpen (h.drop h₀.length) ∧
      ∃ h₀', ReadsFewer h₀' h₀ ∧ Pre h₀' ∧ ¬ Post a (h₀' ++ h.drop h₀.length) then 1 else 0

open Classical in
/-- **A move-free sub-program**: the bad ends are the returns at which some reading in the
precondition breaks the postcondition. -/
theorem startOK_ofNoMove {e ε : ENNReal} (hp : LeanVM.Protocol.Whir.Sound.NoMoves p)
    {hnm : ∀ {h₀ l q}, p.Reach h₀ l → p.after l = some q → ¬ q.IsMove} {he : e < 1}
    {hb : ∀ h₀, Pre h₀ → escRet Post h₀ [] p ≤ e}
    (hU : ∀ h₀, retExp (badRet Pre Post h₀) h₀ [] p ≤ ε) :
    StartOK (Spec.ofNoMove (Pre := Pre) (Post := Post) (εmax := εmax) (T := T) hnm he hb) ε := by
  intro h₀ _
  set S := Spec.ofNoMove (Pre := Pre) (Post := Post) (εmax := εmax) (T := T) hnm he hb
  have key : ∀ (q : VerifierProgram α), LeanVM.Protocol.Whir.Sound.NoMoves q → ∀ l,
      p.after l = some q →
      lesc (fun h' ↦ ¬ StartBad S h₀ h') (h₀ ++ l) q ≤ retExp (badRet Pre Post h₀) h₀ l q := by
    intro q hq
    induction hq with
    | ret a =>
      intro l ha
      rw [lesc_ret]
      simp only [retExp]
      by_cases hbad : StartBad S h₀ (h₀ ++ l)
      · have hbad' := hbad
        obtain ⟨g, hg, hno, h₀', hh, hpre, hD⟩ := hbad'
        obtain rfl : g = l := (List.append_cancel_left hg.symm)
        have hD' : ¬ Post a (h₀' ++ g) := by
          simpa [S, Spec.ofNoMove, Spec.noMoveD, ha] using hD
        have hcond : NoOpen ((h₀ ++ g).drop h₀.length) ∧ ∃ h₀', ReadsFewer h₀' h₀ ∧ Pre h₀' ∧
            ¬ Post a (h₀' ++ (h₀ ++ g).drop h₀.length) := by
          simp only [List.drop_left]
          exact ⟨hno, h₀', hh, hpre, hD'⟩
        simp only [badRet, hcond, and_self, ↓reduceIte, hbad, not_true_eq_false, le_refl]
      · simp only [hbad, not_false_eq_true, ↓reduceIte]
        exact zero_le
    | fail => intro l _; exact zero_le
    | sample hk ih =>
      intro l ha
      rw [lesc_sample]
      simp only [retExp]
      gcongr with c
      have := ih c (l ++ [Ev.sample c])
        (by rw [VerifierProgram.after_append_single _ ha]; simp [VerifierProgram.after])
      simpa [List.append_assoc] using this
    | @query i ps k hk ih =>
      intro l ha
      simp only [retExp]
      rcases hA : answer (h₀ ++ l) i ps with _ | rows
      · simp only [lesc_query_none k hA, zero_le]
      · rw [lesc_query k hA]
        have := ih rows (l ++ [Ev.query rows])
          (by rw [VerifierProgram.after_append_single _ ha]; simp [VerifierProgram.after])
        simpa [List.append_assoc] using this
  simpa using (key p hp [] (by simp [VerifierProgram.after])).trans (hU h₀)

/-- Every return of the program comes after an opening. -/
def MustOpen (p : VerifierProgram α) : Prop :=
  ∀ l a, p.after l = some (.ret a) → ∃ rows, Ev.query rows ∈ l

/-- A return of `p.bind f` is a return of `p` followed by a return of `f a`. -/
theorem ret_of_bind {f : α → VerifierProgram β} {l : List Ev} {b : β}
    (h : (p.bind f).after l = some (.ret b)) :
    ∃ a l₁ l₂, l = l₁ ++ l₂ ∧ p.after l₁ = some (.ret a) ∧ (f a).after l₂ = some (.ret b) := by
  rcases after_bind_cases f h with ⟨q, hq, hb⟩ | ⟨a, l₁, l₂, rfl, h1, -, h2⟩
  · cases q with
    | ret a => exact ⟨a, l, [], by simp, hq, by simpa [VerifierProgram.after] using hb.symm⟩
    | _ => simp [VerifierProgram.bind] at hb
  · exact ⟨a, l₁, l₂, rfl, h1, h2⟩

theorem MustOpen.bind_left (hp : MustOpen p) (f : α → VerifierProgram β) : MustOpen (p.bind f) := by
  intro l b h
  obtain ⟨a, l₁, l₂, rfl, h1, -⟩ := ret_of_bind h
  obtain ⟨rows, hr⟩ := hp l₁ a h1
  exact ⟨rows, List.mem_append_left _ hr⟩

theorem MustOpen.bind_right {f : α → VerifierProgram β} (hf : ∀ a, MustOpen (f a)) :
    MustOpen (p.bind f) := by
  intro l b h
  obtain ⟨a, l₁, l₂, rfl, -, h2⟩ := ret_of_bind h
  obtain ⟨rows, hr⟩ := hf a l₂ b h2
  exact ⟨rows, List.mem_append_right _ hr⟩

theorem mustOpen_queryOpenings (i : ℕ) (ps : List ℕ) : MustOpen (queryOpenings i ps) := by
  intro l a h
  cases l with
  | nil => simp [queryOpenings, VerifierProgram.after] at h
  | cons e es =>
    cases e with
    | query rows => exact ⟨rows, List.mem_cons_self⟩
    | _ => simp [queryOpenings, VerifierProgram.after] at h

/-- An expectation compared at the returns the program reaches. -/
theorem retExp_le_of_rets {g g' : α → List Ev → ENNReal} {h₀ : List Ev}
    (hg : ∀ a l, p.after l = some (.ret a) → g a (h₀ ++ l) ≤ g' a (h₀ ++ l)) :
    ∀ (q : VerifierProgram α) (l : List Ev), p.after l = some q →
      retExp g h₀ l q ≤ retExp g' h₀ l q
  | .ret a, l, ha => by simpa [retExp] using hg a l ha
  | .fail, _, _ => by simp [retExp]
  | .read k, _, _ => by simp [retExp]
  | .grind b k, _, _ => by simp [retExp]
  | .commit ht w k, _, _ => by simp [retExp]
  | .sample k, l, ha => by
    simp only [retExp]
    gcongr with c
    exact retExp_le_of_rets hg (k c) _
      (by rw [VerifierProgram.after_append_single _ ha]; simp [VerifierProgram.after])
  | .query i ps k, l, ha => by
    simp only [retExp]
    split
    · exact retExp_le_of_rets hg _ _
        (by rw [VerifierProgram.after_append_single _ ha]; simp [VerifierProgram.after])
    · exact le_rfl

theorem retExp_zero {h₀ : List Ev} :
    ∀ (q : VerifierProgram α) (l : List Ev), retExp (fun _ _ ↦ 0) h₀ l q = 0
  | .ret a, l => by simp [retExp]
  | .fail, _ => by simp [retExp]
  | .read k, _ => by simp [retExp]
  | .grind b k, _ => by simp [retExp]
  | .commit ht w k, _ => by simp [retExp]
  | .sample k, l => by simp only [retExp, retExp_zero, Finset.sum_const_zero, mul_zero]
  | .query i ps k, l => by
    simp only [retExp]
    split
    · exact retExp_zero _ _
    · rfl

/-- A move-free group that opens a column on every run has no bad end. -/
theorem retExp_badRet_eq_zero (hp : MustOpen p) (h₀ : List Ev) :
    retExp (badRet Pre Post h₀) h₀ [] p = 0 := by
  refine le_antisymm ?_ zero_le
  refine ((retExp_le_of_rets (p := p) (g' := fun _ _ ↦ 0) ?_) p []
    (by simp [VerifierProgram.after])).trans (retExp_zero p []).le
  intro a l ha
  obtain ⟨rows, hr⟩ := hp l a ha
  unfold badRet
  split_ifs with h
  · exact absurd (by rw [List.drop_left]; exact hr) (h.1 rows)
  · exact le_rfl

/-! ## Local boundaries and start together -/

/-- **The bad ends of every group of the specification are at most `ε`**: at the local boundaries
and at the start. -/
def OK (S : Spec p Pre Post εmax L T) (ε : ENNReal) : Prop := LocalOK S ε ∧ StartOK S ε

section OK

variable {Pre' : List Ev → Prop} {Post' : α → List Ev → Prop} {εmax' L' T' ε : ENNReal}

theorem ok_bind' {f : α → VerifierProgram β} {Q : β → List Ev → Prop} {Lp Lf : ENNReal}
    {S : Spec p Pre Post εmax Lp Lf} {F : ∀ a, Spec (f a) (Post a) Q εmax Lf T} (hS : OK S ε)
    (hF : ∀ a, OK (F a) ε) (hj : Join p f) : OK (S.bind' F) ε :=
  ⟨localOK_bind hS.1 (fun a ↦ (hF a).2) (fun a ↦ (hF a).1) hj,
    startOK_bind hS.2 (fun a ↦ (hF a).2) hj⟩

theorem ok_mono {S : Spec p Pre Post εmax L T} {hPre : ∀ h, Pre' h → Pre h}
    {hPost : ∀ a h, Post a h → Post' a h} {hε : εmax ≤ εmax'} {hL : L ≤ L'} {hT : T' ≤ T}
    (hS : OK S ε) : OK (S.mono hPre hPost hε hL hT) ε :=
  ⟨localOK_mono hS.1, startOK_mono hS.2⟩

theorem ok_congr {p' : VerifierProgram α} (h : p = p') {S : Spec p Pre Post εmax L T}
    (hS : OK S ε) : OK (S.congr h) ε :=
  ⟨localOK_congr h hS.1, startOK_congr h hS.2⟩

theorem ok_ite {c : Prop} [Decidable c] {p₁ p₂ : VerifierProgram α}
    {S₁ : c → Spec p₁ Pre Post εmax L T} {S₂ : ¬ c → Spec p₂ Pre Post εmax L T}
    (h₁ : ∀ hc, OK (S₁ hc) ε) (h₂ : ∀ hc, OK (S₂ hc) ε) : OK (Spec.ite S₁ S₂) ε :=
  ⟨localOK_ite (fun hc ↦ (h₁ hc).1) (fun hc ↦ (h₂ hc).1),
    startOK_ite (fun hc ↦ (h₁ hc).2) (fun hc ↦ (h₂ hc).2)⟩

theorem ok_of_noChal (hp : NoChal p) (S : Spec p Pre Post εmax L T) (ε : ENNReal) : OK S ε :=
  ⟨localOK_of_noChal hp S ε, startOK_of_noChal hp S ε⟩

open Classical in
theorem ok_sampleE {Post : E → List Ev → Prop} {e : ENNReal}
    {hb : ∀ h₀, Pre h₀ → (Fintype.card E : ENNReal)⁻¹ *
      ((Finset.univ.filter fun c ↦ ¬ Post c (h₀ ++ [Ev.sample c])).card : ENNReal) ≤ e}
    (hc : ∀ h₀, (Fintype.card E : ENNReal)⁻¹ * ((Finset.univ.filter fun c ↦
      ∃ h₀', ReadsFewer h₀' h₀ ∧ Pre h₀' ∧ ¬ Post c (h₀' ++ [Ev.sample c])).card : ENNReal) ≤ ε) :
    OK (Spec.sampleE (Pre := Pre) (Post := Post) (εmax := εmax) (T := T) e hb) ε :=
  ⟨localOK_of_noMoves LeanVM.Protocol.Whir.Sound.noMoves_sampleE _ _, startOK_sampleE hc⟩

theorem ok_ofNoMove {e : ENNReal} (hp : LeanVM.Protocol.Whir.Sound.NoMoves p)
    {hnm : ∀ {h₀ l q}, p.Reach h₀ l → p.after l = some q → ¬ q.IsMove} {he : e < 1}
    {hb : ∀ h₀, Pre h₀ → escRet Post h₀ [] p ≤ e}
    (hU : ∀ h₀, retExp (badRet Pre Post h₀) h₀ [] p ≤ ε) :
    OK (Spec.ofNoMove (Pre := Pre) (Post := Post) (εmax := εmax) (T := T) hnm he hb) ε :=
  ⟨localOK_of_noMoves hp _ _, startOK_ofNoMove hp hU⟩

end OK

/-! ## Heads of programs -/

theorem not_isChal_of_isMove {q : VerifierProgram α} (h : q.IsMove) : ¬ IsChal q := by
  cases q <;> simp_all [IsMove, IsChal]

theorem isMove_bind {q : VerifierProgram α} {f : α → VerifierProgram β} (h : q.IsMove) :
    (q.bind f).IsMove := by
  cases q <;> first | exact h | exact absurd h id

theorem isMove_sumcheckRoundPoly (count : ℕ) (σ : E) : (sumcheckRoundPoly count σ none).IsMove :=
  isMove_bind (q := readScalar) trivial

theorem isMove_readScalars {n : ℕ} (hn : n ≠ 0) : (readScalars n).IsMove := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact isMove_bind (q := readScalar) trivial

theorem mustOpen_queryFrag (depth t i : ℕ) :
    MustOpen (LeanVM.Protocol.Whir.Sound.queryFrag depth t i) :=
  MustOpen.bind_right fun _ ↦ MustOpen.bind_right fun _ ↦
    MustOpen.bind_left (mustOpen_queryOpenings _ _) _

end
end Recursion.Density
