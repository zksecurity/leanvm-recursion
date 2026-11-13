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

Each rule's executable doom decides the rule's doom on non-empty runs, given deciders of the
parts': a sequence from deciders of its first part and of its continuations after their start
(`decides_bind`: at the first part's return, the continuation's start doom is implied by the first
part's doom), a framed specification with a decided invariant (`decides_frame`), the leaves from
decided postconditions; a program without events needs no decider (`decides_ret`, `decides_fail`,
`decides_require`).
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Sound

@[expose] public section

variable {α β : Type} {p : VerifierProgram α} {Pre : List Ev → Prop} {Post : α → List Ev → Prop}
  {εmax L T : ENNReal} {Dom : List Ev → Prop}

/-- Every commitment of the history holds a partly shaped word. -/
def ShapedHist (h : List Ev) : Prop := ∀ c ∈ commits h, PartShaped c.2.1 c.2.2

theorem shapedHist_append {h l : List Ev} : ShapedHist (h ++ l) ↔ ShapedHist h ∧ ShapedHist l := by
  simp only [ShapedHist, EndToEnd.Front.commits_append_hist, List.mem_append]
  exact ⟨fun H ↦ ⟨fun c hc ↦ H c (.inl hc), fun c hc ↦ H c (.inr hc)⟩,
    fun H c hc ↦ hc.elim (H.1 c) (H.2 c)⟩

/-- **Runs commit partly shaped words.** -/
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
  intro h₀ l hD hl hne
  rw [Spec.bind_D]
  unfold bindB
  rcases hs : p.retSplit l with _ | ⟨a, l₁, l₂⟩
  · rw [Spec.bindD_none hs]
    exact hS h₀ l hD (VerifierProgram.reach_of_reach_bind hl hs) hne
  · rw [Spec.bindD_some hs]
    obtain ⟨h1, h2⟩ := VerifierProgram.reach_of_reach_bind_of_retSplit hl hs
    obtain ⟨he, ha⟩ := VerifierProgram.retSplit_eq_some_iff.1 hs
    by_cases h₂ : l₂ = []
    · subst h₂
      have hne1 : l₁ ≠ [] := by simpa [he] using hne
      simp only [List.isEmpty_nil, ↓reduceIte]
      rw [hS h₀ l₁ hD h1 hne1]
      exact ⟨fun hd ↦ ⟨fun _ ↦ hd, (F a).start_D _ (S.post h1 ha hd)⟩, fun hd ↦ hd.1 (by trivial)⟩
    · have he2 : l₂.isEmpty = false := List.isEmpty_eq_false_iff.2 h₂
      simp only [he2, Bool.false_eq_true, ↓reduceIte]
      rw [hF a (h₀ ++ l₁) l₂ ⟨h₀, l₁, hD, h1, ha, rfl⟩ h2 h₂]
      exact ⟨fun hd ↦ ⟨fun h ↦ absurd h h₂, hd⟩, fun hd ↦ hd.2⟩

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
  intro h₀ l hD hl hne
  rw [Spec.frame_D]
  simp only [frameB, Bool.and_eq_true, hj h₀ hD, hS h₀ l hD hl hne]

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
  intro h₀ l _ _ _
  simp only [Bool.false_eq_true, false_iff]
  exact id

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

/-! ## Programs without events -/

theorem reach_ret {a : α} {h₀ l : List Ev} (hl : (VerifierProgram.ret a).Reach h₀ l) : l = [] := by
  induction hl with
  | nil => rfl
  | read _ _ ha ih | sample _ _ ha ih | grind _ ha ih | commit _ _ ha _ ih | query _ ha _ ih =>
    subst ih; simp [VerifierProgram.after] at ha

theorem reach_fail {h₀ l : List Ev} (hl : (VerifierProgram.fail : VerifierProgram α).Reach h₀ l) :
    l = [] := by
  induction hl with
  | nil => rfl
  | read _ _ ha ih | sample _ _ ha ih | grind _ ha ih | commit _ _ ha _ ih | query _ ha _ ih =>
    subst ih; simp [VerifierProgram.after] at ha

/-- **A return**: no decider needed. -/
theorem decides_ret {a : α} {d : List Ev → List Ev → Bool} {D : List Ev → List Ev → Prop} :
    Decides Dom d (VerifierProgram.ret a) D :=
  fun _ _ _ hl hne ↦ absurd (reach_ret hl) hne

/-- **A rejection**: no decider needed. -/
theorem decides_fail {d : List Ev → List Ev → Bool} {D : List Ev → List Ev → Prop} :
    Decides Dom d (VerifierProgram.fail : VerifierProgram α) D :=
  fun _ _ _ hl hne ↦ absurd (reach_fail hl) hne

/-- **A requirement**: no decider needed. -/
theorem decides_require {c : Prop} [Decidable c] {d : List Ev → List Ev → Bool}
    {D : List Ev → List Ev → Prop} : Decides Dom d (VerifierProgram.require c) D := by
  unfold VerifierProgram.require
  split
  · exact decides_ret
  · exact decides_fail

/-- The program has no events: its runs are empty. -/
def NoEvents (p : VerifierProgram α) : Prop := ∀ h₀ l, p.Reach h₀ l → l = []

theorem noEvents_ret (a : α) : NoEvents (VerifierProgram.ret a) := fun _ _ ↦ reach_ret

theorem noEvents_fail : NoEvents (VerifierProgram.fail : VerifierProgram α) := fun _ _ ↦ reach_fail

theorem noEvents_require (c : Prop) [Decidable c] : NoEvents (VerifierProgram.require c) := by
  unfold VerifierProgram.require
  split
  · exact noEvents_ret ()
  · exact noEvents_fail

theorem noEvents_bind {f : α → VerifierProgram β} (hp : NoEvents p) (hf : ∀ a, NoEvents (f a)) :
    NoEvents (p.bind f) := by
  intro h₀ l hl
  rcases VerifierProgram.reach_bind_pos hl with ⟨-, hr, -⟩ | ⟨a, l₁, l₂, -, rfl, h1, -, h2, -⟩
  · exact hp _ _ hr
  · rw [hp _ _ h1, hf a _ _ h2, List.append_nil]

/-- **A program without events**: no decider needed. -/
theorem decides_noEvents (hp : NoEvents p) {d : List Ev → List Ev → Bool}
    {D : List Ev → List Ev → Prop} : Decides Dom d p D :=
  fun _ _ _ hl hne ↦ absurd (hp _ _ hl) hne

/-! ## Leaves -/

/-- **A read.** -/
theorem decides_readE {Post : E → List Ev → Prop}
    {h : ∀ h₀ x, Pre h₀ → Post x (h₀ ++ [Ev.read x])} {hT : T ≤ εmax} {post : E → List Ev → Bool}
    (hpost : ∀ h₀ x, Dom h₀ → (post x (h₀ ++ [Ev.read x]) = true ↔ Post x (h₀ ++ [Ev.read x]))) :
    Decides Dom (readB post) VerifierProgram.readScalar (Spec.readE h hT).D := by
  intro h₀ l hD _ hne
  match l, hne with
  | [Ev.read x], _ => exact hpost h₀ x hD
  | [Ev.sample _], _ | [Ev.grind _], _ | [Ev.commit _ _ _], _ | [Ev.query _], _ =>
    simp only [readB, Spec.readE]
  | _ :: _ :: _, _ => simp only [readB, Spec.readE]

theorem reach_readCommitment {ht w : ℕ} {h₀ l : List Ev}
    (hl : (VerifierProgram.readCommitment ht w).Reach h₀ l) :
    l = [] ∨ ∃ word, PartShaped w word ∧ l = [Ev.commit ht w word] := by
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
    rcases ih with rfl | ⟨y, -, rfl⟩ <;>
      simp [VerifierProgram.readCommitment, VerifierProgram.after] at ha

/-- **A commitment**, from a decider of the postcondition after partly shaped words. -/
theorem decides_commitP {Post : Unit → List Ev → Prop} {ht w : ℕ}
    {h : ∀ h₀ word, Pre h₀ → PartShaped w word → Post () (h₀ ++ [Ev.commit ht w word])}
    {hT : T ≤ εmax} {post : List Ev → Bool}
    (hpost : ∀ h₀ word, Dom h₀ → PartShaped w word →
      (post (h₀ ++ [Ev.commit ht w word]) = true ↔ Post () (h₀ ++ [Ev.commit ht w word]))) :
    Decides Dom (oneB post) (VerifierProgram.readCommitment ht w) (Spec.commitP ht w h hT).D := by
  intro h₀ l hD hl hne
  rcases reach_readCommitment hl with rfl | ⟨word, hw, rfl⟩
  · exact absurd rfl hne
  · exact hpost h₀ word hD hw

/-- **A proof of work.** -/
theorem decides_grindP {Post : Unit → List Ev → Prop} {b : ℕ} {hb : b ≠ 0}
    {h : ∀ h₀, Pre h₀ → Post () (h₀ ++ [Ev.grind b])} {hT : (2 : ENNReal)⁻¹ ^ b * T ≤ εmax}
    {post : List Ev → Bool}
    (hpost : ∀ h₀ e, Dom h₀ → (post (h₀ ++ [e]) = true ↔ Post () (h₀ ++ [e]))) :
    Decides Dom (oneB post) (VerifierProgram.grindProofOfWork b) (Spec.grindP hb h hT).D := by
  intro h₀ l hD _ hne
  match l, hne with
  | [e], _ => exact hpost h₀ e hD
  | _ :: _ :: _, _ => simp only [oneB, Spec.grindP]

/-- **A challenge.** -/
theorem decides_sampleD {Post : E → List Ev → Prop} {q : VerifierProgram E}
    {post : E → List Ev → Bool}
    (hpost : ∀ h₀ c, Dom h₀ → (post c (h₀ ++ [Ev.sample c]) = true ↔ Post c (h₀ ++ [Ev.sample c]))) :
    Decides Dom (sampleB post) q (Spec.sampleD Pre Post) := by
  intro h₀ l hD _ hne
  match l, hne with
  | [Ev.sample c], _ => exact hpost h₀ c hD
  | [Ev.read _], _ | [Ev.grind _], _ | [Ev.commit _ _ _], _ | [Ev.query _], _ =>
    simp only [sampleB, Spec.sampleD]
  | _ :: _ :: _, _ => simp only [sampleB, Spec.sampleD]

open Classical in
/-- **A challenge** (`Spec.sampleE`). -/
theorem decides_sampleE {Post : E → List Ev → Prop} {e : ENNReal}
    {h : ∀ h₀, Pre h₀ → (Fintype.card E : ENNReal)⁻¹ *
      ((Finset.univ.filter fun c ↦ ¬ Post c (h₀ ++ [Ev.sample c])).card : ENNReal) ≤ e}
    {post : E → List Ev → Bool}
    (hpost : ∀ h₀ c, Dom h₀ → (post c (h₀ ++ [Ev.sample c]) = true ↔ Post c (h₀ ++ [Ev.sample c]))) :
    Decides Dom (sampleB post) VerifierProgram.sampleChallenge
      (Spec.sampleE (εmax := εmax) (T := T) e h).D :=
  decides_sampleD hpost

/-- **An opening.** -/
theorem decides_queryD {Post : List (List K) → List Ev → Prop} {q : VerifierProgram (List (List K))}
    {post : List (List K) → List Ev → Bool}
    (hpost : ∀ h₀ rows, Dom h₀ →
      (post rows (h₀ ++ [Ev.query rows]) = true ↔ Post rows (h₀ ++ [Ev.query rows]))) :
    Decides Dom (queryB post) q (Spec.queryD Pre Post) := by
  intro h₀ l hD _ hne
  match l, hne with
  | [Ev.query rows], _ => exact hpost h₀ rows hD
  | [Ev.read _], _ | [Ev.grind _], _ | [Ev.commit _ _ _], _ | [Ev.sample _], _ =>
    simp only [queryB, Spec.queryD]
  | _ :: _ :: _, _ => simp only [queryB, Spec.queryD]

/-- **A sub-program with no prover move**, from a decider of the postcondition at its returns. -/
theorem decides_noMoveD {post : α → List Ev → Bool}
    (hpost : ∀ h₀ l a, Dom h₀ → p.Reach h₀ l → p.after l = some (.ret a) →
      (post a (h₀ ++ l) = true ↔ Post a (h₀ ++ l))) :
    Decides Dom (noMoveB p post) p (Spec.noMoveD p Post) := by
  intro h₀ l hD hl _
  unfold noMoveB Spec.noMoveD
  cases hq : p.after l with
  | none => simp
  | some q =>
    cases q with
    | ret a => exact hpost h₀ l a hD hl hq
    | _ => simp

/-! ## Case splits -/

/-- **A case split on a specification**, by any decision of its condition on either side. -/
theorem decides_dite {c : Prop} {i₁ i₂ : Decidable c} {S₁ : c → Spec p Pre Post εmax L T}
    {S₂ : ¬ c → Spec p Pre Post εmax L T} {d₁ d₂ : List Ev → List Ev → Bool}
    (h₁ : ∀ hc, Decides Dom d₁ p (S₁ hc).D) (h₂ : ∀ hc, Decides Dom d₂ p (S₂ hc).D) :
    Decides Dom (@ite _ c i₁ d₁ d₂) p (@dite _ c i₂ S₁ S₂).D := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, ↓reduceDIte]
    exact h₁ hc
  · simp only [hc, ↓reduceIte, ↓reduceDIte]
    exact h₂ hc

/-- **A case split on a specification**, its condition decided by a Bool. -/
theorem decides_dite_of {c : Prop} [Decidable c] {b : Bool} (hb : b = true ↔ c)
    {S₁ : c → Spec p Pre Post εmax L T} {S₂ : ¬ c → Spec p Pre Post εmax L T}
    {d₁ d₂ : List Ev → List Ev → Bool}
    (h₁ : ∀ hc, Decides Dom d₁ p (S₁ hc).D) (h₂ : ∀ hc, Decides Dom d₂ p (S₂ hc).D) :
    Decides Dom (if b then d₁ else d₂) p (if hc : c then S₁ hc else S₂ hc).D := by
  by_cases hc : c
  · have : b = true := hb.2 hc
    simp only [this, hc, ↓reduceIte, ↓reduceDIte]
    exact h₁ hc
  · have : b = false := Bool.eq_false_iff.2 fun h ↦ hc (hb.1 h)
    simp only [this, hc, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
    exact h₂ hc

/-- **A case split on the program** (`Spec.ite`). -/
theorem decides_ite {c : Prop} [Decidable c] {p₁ p₂ : VerifierProgram α}
    {S₁ : c → Spec p₁ Pre Post εmax L T} {S₂ : ¬ c → Spec p₂ Pre Post εmax L T}
    {d₁ d₂ : List Ev → List Ev → Bool}
    (h₁ : ∀ hc, Decides Dom d₁ p₁ (S₁ hc).D) (h₂ : ∀ hc, Decides Dom d₂ p₂ (S₂ hc).D) :
    Decides Dom (if c then d₁ else d₂) (if c then p₁ else p₂) (Spec.ite S₁ S₂).D := by
  intro h₀ l hD hl hne
  unfold Spec.ite
  by_cases hc : c
  · have hl' : p₁.Reach h₀ l := by simpa only [hc, ↓reduceIte] using hl
    simp only [hc, ↓reduceIte, ↓reduceDIte, Spec.congr_D]
    exact h₁ hc h₀ l hD hl' hne
  · have hl' : p₂.Reach h₀ l := by simpa only [hc, ↓reduceIte] using hl
    simp only [hc, ↓reduceIte, ↓reduceDIte, Spec.congr_D]
    exact h₂ hc h₀ l hD hl' hne

end
end Recursion.Doom
