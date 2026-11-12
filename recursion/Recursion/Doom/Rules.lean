/-
  Recursion.Doom.Rules

  The executable dooms of leanVM's specification rules decide theirs.
-/

module

public import RecursionStatement.Doom.Rules
public import LeanVM.Protocol.EndToEnd.Sound.Frame
public import LeanVM.Protocol.EndToEnd.Front.CommitDoom

/-!
# The rules' executable dooms

Each rule's executable doom decides the rule's doom on runs, given deciders of the parts': the
parts of a sequence on the runs of the first part and from its returns (`decides_bind`), a framed
specification with a decided invariant (`decides_frame`), the leaves from decided pre- and
postconditions.
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Sound

@[expose] public section

variable {α β : Type} {p : VerifierProgram α} {Pre : List Ev → Prop} {Post : α → List Ev → Prop}
  {εmax L T : ENNReal} {Dom : List Ev → Prop}

/-- Every commitment of the history holds a well-shaped word. -/
def ShapedHist (h : List Ev) : Prop := ∀ c ∈ commits h, WellShaped c.2.1 c.2.2

theorem shapedHist_append {h l : List Ev} : ShapedHist (h ++ l) ↔ ShapedHist h ∧ ShapedHist l := by
  simp only [ShapedHist, EndToEnd.Front.commits_append_hist, List.mem_append]
  exact ⟨fun H ↦ ⟨fun c hc ↦ H c (.inl hc), fun c hc ↦ H c (.inr hc)⟩,
    fun H c hc ↦ hc.elim (H.1 c) (H.2 c)⟩

/-- **Runs commit well-shaped words.** -/
theorem shapedHist_of_reach {h₀ l : List Ev} (hl : p.Reach h₀ l) (h : ShapedHist h₀) :
    ShapedHist (h₀ ++ l) := by
  induction hl with
  | nil => simpa using h
  | commit word _ _ hw ih =>
    rw [← List.append_assoc, shapedHist_append]
    refine ⟨ih, fun c hc ↦ ?_⟩
    simp only [commits, List.mem_singleton] at hc
    subst hc
    exact hw
  | read _ _ _ ih | sample _ _ _ ih | grind _ _ ih | query _ _ _ ih =>
    rw [← List.append_assoc, shapedHist_append]
    exact ⟨ih, fun c hc ↦ by simp [commits] at hc⟩

theorem RetDom.shapedHist {a : α} {h : List Ev} (hD : ∀ h₀, Dom h₀ → ShapedHist h₀)
    (hr : RetDom Dom p a h) : ShapedHist h := by
  obtain ⟨h₀, l, h0, hl, -, rfl⟩ := hr
  exact shapedHist_of_reach hl (hD h₀ h0)

theorem Decides.mono_dom {Dom' : List Ev → Prop} {d : List Ev → List Ev → Bool}
    {D : List Ev → List Ev → Prop} (hd : Decides Dom d p D) (h : ∀ h₀, Dom' h₀ → Dom h₀) :
    Decides Dom' d p D :=
  fun h₀ l hD hl ↦ hd h₀ l (h h₀ hD) hl

/-- **A sequence.** -/
theorem decides_bind {f : α → VerifierProgram β} {Q : β → List Ev → Prop} {Lp Lf : ENNReal}
    {S : Spec p Pre Post εmax Lp Lf} {F : ∀ a, Spec (f a) (Post a) Q εmax Lf T}
    {dS : List Ev → List Ev → Bool} {dF : α → List Ev → List Ev → Bool}
    (hS : Decides Dom dS p S.D) (hF : ∀ a, Decides (RetDom Dom p a) (dF a) (f a) (F a).D) :
    Decides Dom (bindB p dS dF) (p.bind f) (S.bind F).D := by
  intro h₀ l hD hl
  rw [Spec.bind_D]
  unfold bindB
  rcases hs : p.retSplit l with _ | ⟨a, l₁, l₂⟩
  · rw [Spec.bindD_none hs]
    exact hS h₀ l hD (VerifierProgram.reach_of_reach_bind hl hs)
  · rw [Spec.bindD_some hs]
    obtain ⟨h1, h2⟩ := VerifierProgram.reach_of_reach_bind_of_retSplit hl hs
    obtain ⟨-, ha⟩ := VerifierProgram.retSplit_eq_some_iff.1 hs
    have hf := hF a (h₀ ++ l₁) l₂ ⟨h₀, l₁, hD, h1, ha, rfl⟩ h2
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      ne_eq, hf, hS h₀ l₁ hD h1]
    constructor
    · rintro ⟨h3, h4⟩
      exact ⟨fun he ↦ h3.resolve_left (not_not.mpr he), h4⟩
    · rintro ⟨h3, h4⟩
      exact ⟨(em (l₂ = [])).elim (fun he ↦ .inr (h3 he)) .inl, h4⟩

/-- **A sequence in `do`-notation.** -/
theorem decides_bind' {f : α → VerifierProgram β} {Q : β → List Ev → Prop} {Lp Lf : ENNReal}
    {S : Spec p Pre Post εmax Lp Lf} {F : ∀ a, Spec (f a) (Post a) Q εmax Lf T}
    {dS : List Ev → List Ev → Bool} {dF : α → List Ev → List Ev → Bool}
    (hS : Decides Dom dS p S.D) (hF : ∀ a, Decides (RetDom Dom p a) (dF a) (f a) (F a).D) :
    Decides Dom (bindB p dS dF) (p >>= f) (S.bind' F).D :=
  decides_bind hS hF

/-- **A framed specification.** -/
theorem decides_frame {S : Spec p Pre Post εmax L T} {J : List Ev → Prop}
    {hJ : ∀ h₀ l, p.Reach h₀ l → J h₀ → J (h₀ ++ l)} {j : List Ev → Bool}
    {dS : List Ev → List Ev → Bool} (hj : ∀ h₀, Dom h₀ → (j h₀ = true ↔ J h₀))
    (hS : Decides Dom dS p S.D) :
    Decides Dom (frameB j dS) p (Spec.frame S J hJ).D := by
  intro h₀ l hD hl
  rw [Spec.frame_D]
  simp only [frameB, Bool.and_eq_true, hj h₀ hD, hS h₀ l hD hl]

/-- **A transported specification.** -/
theorem decides_congr {p' : VerifierProgram α} {h : p = p'} {S : Spec p Pre Post εmax L T}
    {d : List Ev → List Ev → Bool} (hS : Decides Dom d p S.D) :
    Decides Dom d p' (S.congr h).D := by
  subst h
  rw [Spec.congr_D]
  exact hS

/-- **A dead branch.** -/
theorem decides_dead : Decides Dom (fun _ _ ↦ false) p (Spec.dead (p := p) (Post := Post)
    (εmax := εmax) (L := L) (T := T)).D := by
  intro h₀ l _ _
  simp only [Bool.false_eq_true, false_iff]
  exact id

/-- **A rejection.** -/
theorem decides_fail : Decides Dom (fun _ _ ↦ true) (VerifierProgram.fail : VerifierProgram α)
    (Spec.fail (Pre := Pre) (Post := Post) (εmax := εmax) (T := T)).D := by
  intro h₀ l _ _
  simp only [true_iff]
  trivial

/-- **A return.** -/
theorem decides_ret {a : α} {d : List Ev → List Ev → Bool}
    (hp : ∀ h₀ l, Dom h₀ → (d h₀ l = true ↔ Post a h₀)) :
    Decides Dom d (VerifierProgram.ret a) (Spec.ret (Post := Post) (εmax := εmax) (T := T) a).D :=
  fun h₀ l hD _ ↦ hp h₀ l hD

/-- **A consequence.** -/
theorem decides_mono {Pre' : List Ev → Prop} {Post' : α → List Ev → Prop} {εmax' L' T' : ENNReal}
    {S : Spec p Pre Post εmax L T} {hPre : ∀ h, Pre' h → Pre h} {hPost : ∀ a h, Post a h → Post' a h}
    {hε : εmax ≤ εmax'} {hL : L ≤ L'} {hT : T' ≤ T} {d : List Ev → List Ev → Bool}
    (hS : Decides Dom d p S.D) : Decides Dom d p (S.mono hPre hPost hε hL hT).D :=
  hS

/-- **A return invariant.** -/
theorem decides_retInv {S : Spec p Pre Post εmax L T} {Q : α → Prop}
    {hQ : ∀ l a, p.after l = some (.ret a) → Q a} {d : List Ev → List Ev → Bool}
    (hS : Decides Dom d p S.D) : Decides Dom d p (Spec.retInv S Q hQ).D :=
  hS

/-- **A read.** -/
theorem decides_readE {Post : E → List Ev → Prop}
    {h : ∀ h₀ x, Pre h₀ → Post x (h₀ ++ [Ev.read x])} {hT : T ≤ εmax}
    {pre : List Ev → Bool} {post : E → List Ev → Bool}
    (hpre : ∀ h₀, Dom h₀ → (pre h₀ = true ↔ Pre h₀))
    (hpost : ∀ h₀ x, Dom h₀ → (post x (h₀ ++ [Ev.read x]) = true ↔ Post x (h₀ ++ [Ev.read x]))) :
    Decides Dom (readB pre post) VerifierProgram.readScalar (Spec.readE h hT).D := by
  intro h₀ l hD _
  unfold readB
  split <;> simp only [Spec.readE, hpre h₀ hD, hpost h₀ _ hD]

theorem reach_readCommitment {ht w : ℕ} {h₀ l : List Ev} (hl : (VerifierProgram.readCommitment ht w).Reach h₀ l) :
    l = [] ∨ ∃ word, WellShaped w word ∧ l = [Ev.commit ht w word] := by
  induction hl with
  | nil => exact .inl rfl
  | commit word _ ha hw ih =>
    rcases ih with rfl | ⟨y, -, rfl⟩
    · simp only [VerifierProgram.readCommitment, VerifierProgram.after, Option.some.injEq,
        VerifierProgram.commit.injEq] at ha
      obtain ⟨rfl, rfl, -⟩ := ha
      exact .inr ⟨word, hw, rfl⟩
    · simp [VerifierProgram.readCommitment, VerifierProgram.after] at ha
  | read _ _ ha ih | sample _ _ ha ih | grind _ ha ih | query _ ha _ ih =>
    rcases ih with rfl | ⟨y, -, rfl⟩ <;> simp [VerifierProgram.readCommitment, VerifierProgram.after] at ha

/-- **A commitment**, from a decider of the postcondition after well-shaped words. -/
theorem decides_commitP {Post : Unit → List Ev → Prop} {ht w : ℕ}
    {h : ∀ h₀ word, Pre h₀ → WellShaped w word → Post () (h₀ ++ [Ev.commit ht w word])}
    {hT : T ≤ εmax} {pre : List Ev → Bool} {post : List Ev → Bool}
    (hpre : ∀ h₀, Dom h₀ → (pre h₀ = true ↔ Pre h₀))
    (hpost : ∀ h₀ word, Dom h₀ → WellShaped w word →
      (post (h₀ ++ [Ev.commit ht w word]) = true ↔ Post () (h₀ ++ [Ev.commit ht w word]))) :
    Decides Dom (oneB pre post) (VerifierProgram.readCommitment ht w) (Spec.commitP ht w h hT).D := by
  intro h₀ l hD hl
  rcases reach_readCommitment hl with rfl | ⟨word, hw, rfl⟩
  · exact hpre h₀ hD
  · exact hpost h₀ word hD hw

/-- **A proof of work.** -/
theorem decides_grindP {Post : Unit → List Ev → Prop} {b : ℕ} {hb : b ≠ 0}
    {h : ∀ h₀, Pre h₀ → Post () (h₀ ++ [Ev.grind b])} {hT : (2 : ENNReal)⁻¹ ^ b * T ≤ εmax}
    {pre : List Ev → Bool} {post : List Ev → Bool}
    (hpre : ∀ h₀, Dom h₀ → (pre h₀ = true ↔ Pre h₀))
    (hpost : ∀ h₀ e, Dom h₀ → (post (h₀ ++ [e]) = true ↔ Post () (h₀ ++ [e]))) :
    Decides Dom (oneB pre post) (VerifierProgram.grindProofOfWork b) (Spec.grindP hb h hT).D := by
  intro h₀ l hD _
  unfold oneB
  split <;> simp only [Spec.grindP, hpre h₀ hD, hpost h₀ _ hD]

/-- **A challenge.** -/
theorem decides_sampleD {Post : E → List Ev → Prop} {q : VerifierProgram E}
    {pre : List Ev → Bool} {post : E → List Ev → Bool}
    (hpre : ∀ h₀, Dom h₀ → (pre h₀ = true ↔ Pre h₀))
    (hpost : ∀ h₀ c, Dom h₀ → (post c (h₀ ++ [Ev.sample c]) = true ↔ Post c (h₀ ++ [Ev.sample c]))) :
    Decides Dom (sampleB pre post) q (Spec.sampleD Pre Post) := by
  intro h₀ l hD _
  unfold sampleB
  split <;> simp only [Spec.sampleD, hpre h₀ hD, hpost h₀ _ hD]

/-- **An opening.** -/
theorem decides_queryD {Post : List (List K) → List Ev → Prop} {q : VerifierProgram (List (List K))}
    {pre : List Ev → Bool} {post : List (List K) → List Ev → Bool}
    (hpre : ∀ h₀, Dom h₀ → (pre h₀ = true ↔ Pre h₀))
    (hpost : ∀ h₀ rows, Dom h₀ →
      (post rows (h₀ ++ [Ev.query rows]) = true ↔ Post rows (h₀ ++ [Ev.query rows]))) :
    Decides Dom (queryB pre post) q (Spec.queryD Pre Post) := by
  intro h₀ l hD _
  unfold queryB
  split <;> simp only [Spec.queryD, hpre h₀ hD, hpost h₀ _ hD]

/-- **A sub-program with no prover move**, from a decider of the postcondition at its returns. -/
theorem decides_noMoveD {post : α → List Ev → Bool}
    (hpost : ∀ h₀ l a, Dom h₀ → p.Reach h₀ l → p.after l = some (.ret a) →
      (post a (h₀ ++ l) = true ↔ Post a (h₀ ++ l))) :
    Decides Dom (noMoveB p post) p (Spec.noMoveD p Post) := by
  intro h₀ l hD hl
  unfold noMoveB Spec.noMoveD
  cases hq : p.after l with
  | none => simp
  | some q =>
    cases q with
    | ret a => exact hpost h₀ l a hD hl hq
    | _ => simp

/-- **A case split on a specification.** -/
theorem decides_dite {c : Prop} [Decidable c] {S₁ : c → Spec p Pre Post εmax L T}
    {S₂ : ¬ c → Spec p Pre Post εmax L T} {d₁ d₂ : List Ev → List Ev → Bool}
    (h₁ : ∀ hc, Decides Dom d₁ p (S₁ hc).D) (h₂ : ∀ hc, Decides Dom d₂ p (S₂ hc).D) :
    Decides Dom (if c then d₁ else d₂) p (if hc : c then S₁ hc else S₂ hc).D := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, ↓reduceDIte]
    exact h₁ hc
  · simp only [hc, ↓reduceIte, ↓reduceDIte]
    exact h₂ hc

/-- **A case split on the program** (`Spec.ite`). -/
theorem decides_ite {c : Prop} [Decidable c] {p₁ p₂ : VerifierProgram α}
    {S₁ : c → Spec p₁ Pre Post εmax L T} {S₂ : ¬ c → Spec p₂ Pre Post εmax L T}
    {d₁ d₂ : List Ev → List Ev → Bool}
    (h₁ : ∀ hc, Decides Dom d₁ p₁ (S₁ hc).D) (h₂ : ∀ hc, Decides Dom d₂ p₂ (S₂ hc).D) :
    Decides Dom (if c then d₁ else d₂) (if c then p₁ else p₂) (Spec.ite S₁ S₂).D := by
  intro h₀ l hD hl
  unfold Spec.ite
  by_cases hc : c
  · have hl' : p₁.Reach h₀ l := by simpa only [hc, ↓reduceIte] using hl
    simp only [hc, ↓reduceIte, ↓reduceDIte, Spec.congr_D]
    exact h₁ hc h₀ l hD hl'
  · have hl' : p₂.Reach h₀ l := by simpa only [hc, ↓reduceIte] using hl
    simp only [hc, ↓reduceIte, ↓reduceDIte, Spec.congr_D]
    exact h₂ hc h₀ l hD hl'

open Classical in
/-- **A challenge** (`Spec.sampleE`). -/
theorem decides_sampleE {Post : E → List Ev → Prop} {e : ENNReal}
    {h : ∀ h₀, Pre h₀ → (Fintype.card E : ENNReal)⁻¹ *
      ((Finset.univ.filter fun c ↦ ¬ Post c (h₀ ++ [Ev.sample c])).card : ENNReal) ≤ e}
    {pre : List Ev → Bool} {post : E → List Ev → Bool}
    (hpre : ∀ h₀, Dom h₀ → (pre h₀ = true ↔ Pre h₀))
    (hpost : ∀ h₀ c, Dom h₀ → (post c (h₀ ++ [Ev.sample c]) = true ↔ Post c (h₀ ++ [Ev.sample c]))) :
    Decides Dom (sampleB pre post) VerifierProgram.sampleChallenge
      (Spec.sampleE (εmax := εmax) (T := T) e h).D :=
  decides_sampleD hpre hpost

end
end Recursion.Doom
