/-
  Recursion.Density.Form

  Executable dooms that read the candidates only as a conjunction over those of the first word.
-/

module

public import Recursion.Density.Alike

/-!
# Conjunctions over the first word's candidates

A family of executable dooms `d i`, indexed by `i : ι`, reads a list `rd i W` of candidates of the
first word `W`. **`FormAt rd d h₀ l`**: there are `b f` such that at every point `(h₀', l')` alike
to `(h₀, l)` up to the words, extended by any `r` and with first word `W`, every `d i` is
`b && (rd i W).all f`; `FormD rd d`: at every point. `FormH rd g` is the same for history
predicates.

The atoms reading candidates have this form (`formH_firstCandsWith`, `formH_hdoomB`,
`formH_whirPreWithB`), so do the predicates that do not see the words (`formH_const`), and it is
kept by `&&`, by `||` with a constant, by conditions on data, by the rules `bindB`, `frameB`,
`readB`, `sampleB`, `oneB`, `queryB`, `noMoveB`, and by reading the candidates through a map
(`formD_map`).
-/

namespace Recursion.Density

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Front Recursion.Doom

@[expose] public section

variable {ι γ : Type} (rd : ι → Word → List γ)

/-- **A history predicate is a conjunction over the first word's candidates**, alike up to the
words. -/
def FormH (g : ι → List Ev → Bool) : Prop :=
  ∀ h, ∃ (b : Bool) (f : γ → Bool), ∀ i h' r W, SameH h h' → firstWord (h' ++ r) = some W →
    g i h' = (b && (rd i W).all f)

/-- **An executable doom is a conjunction over the first word's candidates at `(h₀, l)`**, alike
up to the words. -/
def FormAt (d : ι → List Ev → List Ev → Bool) (h₀ l : List Ev) : Prop :=
  ∃ (b : Bool) (f : γ → Bool), ∀ i h₀' l' r W, SameH h₀ h₀' → SameH l l' →
    firstWord (h₀' ++ l' ++ r) = some W → d i h₀' l' = (b && (rd i W).all f)

/-- **An executable doom is a conjunction over the first word's candidates everywhere.** -/
def FormD (d : ι → List Ev → List Ev → Bool) : Prop := ∀ h₀ l, FormAt rd d h₀ l

variable {rd}

/-! ## Conjunctions -/

theorem all_true' (L : List γ) : (L.all fun _ ↦ true) = true := by simp

theorem all_and_all (f₁ f₂ : γ → Bool) (L : List γ) :
    (L.all f₁ && L.all f₂) = L.all fun q ↦ f₁ q && f₂ q := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    simp only [List.all_cons]
    rw [← ih]
    cases f₁ q <;> cases f₂ q <;> cases L.all f₁ <;> cases L.all f₂ <;> rfl

theorem and_all_and (b₁ b₂ : Bool) (f₁ f₂ : γ → Bool) (L : List γ) :
    ((b₁ && L.all f₁) && (b₂ && L.all f₂)) = ((b₁ && b₂) && L.all fun q ↦ f₁ q && f₂ q) := by
  rw [← all_and_all]
  cases b₁ <;> cases b₂ <;> cases L.all f₁ <;> cases L.all f₂ <;> rfl

/-! ## History predicates -/

theorem formH_const (c : List Ev → Bool) (hc : ∀ h h', SameH h h' → c h' = c h) :
    FormH rd fun _ ↦ c :=
  fun h ↦ ⟨c h, fun _ ↦ true, fun i h' r W hs _ ↦ by
    dsimp only; rw [hc h h' hs, all_true', Bool.and_true]⟩

theorem formH_and {g₁ g₂ : ι → List Ev → Bool} (h1 : FormH rd g₁) (h2 : FormH rd g₂) :
    FormH rd fun i h ↦ g₁ i h && g₂ i h := by
  intro h
  obtain ⟨b₁, f₁, H₁⟩ := h1 h
  obtain ⟨b₂, f₂, H₂⟩ := h2 h
  exact ⟨b₁ && b₂, fun q ↦ f₁ q && f₂ q, fun i h' r W hs hW ↦ by
    dsimp only; rw [H₁ i h' r W hs hW, H₂ i h' r W hs hW, and_all_and]⟩

theorem formH_or_left (c : Bool) {g : ι → List Ev → Bool} (hg : FormH rd g) :
    FormH rd fun i h ↦ c || g i h := by
  cases c
  · simpa using hg
  · simpa using formH_const (rd := rd) (fun _ ↦ true) fun _ _ _ ↦ rfl

theorem formH_ite {c : Prop} [Decidable c] {g₁ g₂ : ι → List Ev → Bool} (h1 : FormH rd g₁)
    (h2 : FormH rd g₂) : FormH rd fun i ↦ if c then g₁ i else g₂ i := by
  by_cases hc : c
  · simpa only [hc, ↓reduceIte] using h1
  · simpa only [hc, ↓reduceIte] using h2

theorem firstWord_eq_of_sameH {h h' r : List Ev} {W W₀ : Word} (hs : SameH h h')
    (hW₀ : firstWord h = some W₀) (hW : firstWord (h' ++ r) = some W) : firstWord h' = some W := by
  obtain ⟨W', hW'⟩ := Option.isSome_iff_exists.1
    (by rw [← isSome_firstWord_sameH hs, hW₀]; rfl : (firstWord h').isSome)
  rw [firstWord_append hW' r] at hW
  rw [hW', hW]

theorem firstWord_none_of_sameH {h h' : List Ev} (hs : SameH h h') (hW₀ : firstWord h = none) :
    firstWord h' = none := by
  have := isSome_firstWord_sameH hs
  rw [hW₀] at this
  exact Option.not_isSome_iff_eq_none.1 (by simp [← this])

/-- **The candidates of the history's first word**, read through any predicate. -/
theorem formH_firstCandsWith (g : γ → Bool) :
    FormH rd fun i h ↦ (firstCandsWith (rd i) h).all g := by
  intro h
  rcases hW₀ : firstWord h with _ | W₀
  · refine ⟨true, fun _ ↦ true, fun i h' r W hs _ ↦ ?_⟩
    simp [firstCandsWith, firstWord_none_of_sameH hs hW₀]
  · refine ⟨true, g, fun i h' r W hs hW ↦ ?_⟩
    simp [firstCandsWith, firstWord_eq_of_sameH hs hW₀ hW]

/-- **`HDoom`, computed**, at the first word's candidates. -/
theorem formH_hdoomB {κ : Type} {O : κ → Type} {rd' : ι → Word → List (∀ j, O j)} {S : Type}
    (r : S → (∀ j, O j) → Bool) (x : S) : FormH rd' fun i h ↦ hdoomB (rd' i) r x h := by
  intro h
  rcases hW₀ : firstWord h with _ | W₀
  · refine ⟨false, fun _ ↦ true, fun i h' r' W hs _ ↦ ?_⟩
    simp [hdoomB, firstWord_none_of_sameH hs hW₀]
  · refine ⟨true, fun o ↦ !r x o, fun i h' r' W hs hW ↦ ?_⟩
    simp [hdoomB, firstWord_eq_of_sameH hs hW₀ hW]

theorem wordOf_zero_of_firstWord {h : List Ev} {W : Word} (hW : firstWord h = some W) :
    LeanVM.Protocol.Whir.Sound.wordOf (commits h) 0 = W := by
  unfold firstWord at hW
  unfold LeanVM.Protocol.Whir.Sound.wordOf
  rcases hc : commits h with _ | ⟨c, cs⟩
  · simp [hc] at hW
  · simp only [hc, List.head?_cons, Option.map_some, Option.some.injEq] at hW
    simp [hW]

/-- **`WhirPre`, computed**, at the first word's candidates. -/
theorem formH_whirPreWithB {μ : ℕ} {rd' : ι → Word → List (Column μ)} (w : List E → E) (R : ℕ)
    (t : E) : FormH rd' fun i h ↦ whirPreWithB μ w R t (rd' i) (commits h) := by
  intro h
  rcases hW₀ : firstWord h with _ | W₀
  · refine ⟨false, fun _ ↦ true, fun i h' r W hs _ ↦ ?_⟩
    have hn : commits h' = [] := by
      have := firstWord_none_of_sameH hs hW₀
      unfold firstWord at this
      simpa using this
    simp [whirPreWithB, shapeOKB, hn]
  · refine ⟨shapeOKB 0 (μ - EndToEnd.laneBits + R) (2 ^ EndToEnd.laneBits) (commits h),
      fun q ↦ !decide (EndToEnd.StackClaim.Holds μ (w, t) q), fun i h' r W hs hW ↦ ?_⟩
    unfold whirPreWithB
    dsimp only
    rw [wordOf_zero_of_firstWord (firstWord_eq_of_sameH hs hW₀ hW),
      shapeOKB_shapes (shapes_sameH hs)]

/-- **A source read through a map** has the form of the source. -/
theorem formH_map {δ : Type} {φ : γ → δ} {g : ι → List Ev → Bool}
    (hg : FormH (fun i W ↦ (rd i W).map φ) g) : FormH rd g := by
  intro h
  obtain ⟨b, f, H⟩ := hg h
  exact ⟨b, fun q ↦ f (φ q), fun i h' r W hs hW ↦ by rw [H i h' r W hs hW, List.all_map]; rfl⟩

/-! ## Executable dooms -/

theorem formD_const (c : List Ev → List Ev → Bool)
    (hc : ∀ h₀ l h₀' l', SameH h₀ h₀' → SameH l l' → c h₀' l' = c h₀ l) : FormD rd fun _ ↦ c :=
  fun h₀ l ↦ ⟨c h₀ l, fun _ ↦ true, fun i h₀' l' r W h0 hl _ ↦ by
    dsimp only; rw [hc h₀ l h₀' l' h0 hl, all_true', Bool.and_true]⟩

theorem formD_noneB : FormD rd fun _ ↦ noneB :=
  formD_const _ fun _ _ _ _ _ _ ↦ rfl

theorem formD_false : FormD rd fun _ (_ _ : List Ev) ↦ false :=
  formD_const _ fun _ _ _ _ _ _ ↦ rfl

theorem formD_true : FormD rd fun _ (_ _ : List Ev) ↦ true :=
  formD_const _ fun _ _ _ _ _ _ ↦ rfl

theorem formAt_andH {g : ι → List Ev → Bool} {d : ι → List Ev → List Ev → Bool} (hg : FormH rd g)
    {h₀ l : List Ev} (hd : FormAt rd d h₀ l) :
    FormAt rd (fun i h₀ l ↦ g i h₀ && d i h₀ l) h₀ l := by
  obtain ⟨b₁, f₁, H₁⟩ := hg h₀
  obtain ⟨b₂, f₂, H₂⟩ := hd
  refine ⟨b₁ && b₂, fun q ↦ f₁ q && f₂ q, fun i h₀' l' r W h0 hl hW ↦ ?_⟩
  dsimp only
  rw [H₁ i h₀' (l' ++ r) W h0 (by rwa [← List.append_assoc]), H₂ i h₀' l' r W h0 hl hW,
    and_all_and]

/-- **A history predicate at the start, then a doom.** -/
theorem formD_andH {g : ι → List Ev → Bool} {d : ι → List Ev → List Ev → Bool} (hg : FormH rd g)
    (hd : FormD rd d) : FormD rd fun i h₀ l ↦ g i h₀ && d i h₀ l := by
  intro h₀ l
  obtain ⟨b₁, f₁, H₁⟩ := hg h₀
  obtain ⟨b₂, f₂, H₂⟩ := hd h₀ l
  refine ⟨b₁ && b₂, fun q ↦ f₁ q && f₂ q, fun i h₀' l' r W h0 hl hW ↦ ?_⟩
  dsimp only
  rw [H₁ i h₀' (l' ++ r) W h0 (by rwa [← List.append_assoc]), H₂ i h₀' l' r W h0 hl hW,
    and_all_and]

/-- **`frameB`** with a frame that does not see the words. -/
theorem formD_frameB {j : List Ev → Bool} (hj : ∀ h h', SameH h h' → j h' = j h)
    {d : ι → List Ev → List Ev → Bool} (hd : FormD rd d) : FormD rd fun i ↦ frameB j (d i) :=
  formD_andH (g := fun _ ↦ j) (formH_const j hj) hd

theorem formD_stackShape {μ R : ℕ} {d : ι → List Ev → List Ev → Bool} (hd : FormD rd d) :
    FormD rd fun i ↦ frameB (stackShapeB μ R) (d i) :=
  formD_frameB (fun _ _ hs ↦ (stackShapeB_sameH hs μ R).symm) hd

theorem formD_ite {c : Prop} [Decidable c] {d₁ d₂ : ι → List Ev → List Ev → Bool}
    (h1 : FormD rd d₁) (h2 : FormD rd d₂) : FormD rd fun i ↦ if c then d₁ i else d₂ i := by
  by_cases hc : c
  · simpa only [hc, ↓reduceIte] using h1
  · simpa only [hc, ↓reduceIte] using h2

theorem formD_dite {c : Prop} [Decidable c] {d₁ : c → ι → List Ev → List Ev → Bool}
    {d₂ : ¬ c → ι → List Ev → List Ev → Bool} (h1 : ∀ hc, FormD rd (d₁ hc))
    (h2 : ∀ hc, FormD rd (d₂ hc)) :
    FormD rd fun i ↦ if hc : c then d₁ hc i else d₂ hc i := by
  by_cases hc : c
  · simpa only [hc, ↓reduceDIte] using h1 hc
  · simpa only [hc, ↓reduceDIte] using h2 hc

theorem formAt_bindB_none {α : Type} {p : VerifierProgram α} {dS : ι → List Ev → List Ev → Bool}
    {dF : α → ι → List Ev → List Ev → Bool} {h₀ l : List Ev} (hs : p.retSplit l = none)
    (hS : FormAt rd dS h₀ l) : FormAt rd (fun i ↦ bindB p (dS i) fun a ↦ dF a i) h₀ l := by
  obtain ⟨b, f, H⟩ := hS
  refine ⟨b, f, fun i h₀' l' r W h0 hl hW ↦ ?_⟩
  simp only [bindB, retSplit_none_sameH hl p hs]
  exact H i h₀' l' r W h0 hl hW

/-- On a history alike to one at which `p` returns with nothing after, `p` returns at its end. -/
theorem retSplit_nil_sameH {α : Type} {p : VerifierProgram α} {a : α} {l₁ l' : List Ev}
    (hs : p.retSplit l₁ = some (a, l₁, [])) (hl : SameH l₁ l') :
    p.retSplit l' = some (a, l', []) := by
  have hs₀ : p.retSplit (l₁ ++ []) = some (a, l₁, []) := by rwa [List.append_nil]
  obtain ⟨hs', -, h2⟩ := retSplit_sameH (by rwa [List.append_nil]) p hs₀
  have hn : l'.drop l₁.length = [] := sameH_nil_left h2
  have hl' : l'.take l₁.length = l' := by
    rw [← List.take_append_drop l₁.length l', hn, List.append_nil, List.take_take, Nat.min_self]
  rw [hs', hn, hl']

theorem formAt_bindB_nil {α : Type} {p : VerifierProgram α} {dS : ι → List Ev → List Ev → Bool}
    {dF : α → ι → List Ev → List Ev → Bool} {h₀ l : List Ev} {a : α} {l₁ : List Ev}
    (hs : p.retSplit l = some (a, l₁, [])) (hS : FormAt rd dS h₀ l₁) :
    FormAt rd (fun i ↦ bindB p (dS i) fun a ↦ dF a i) h₀ l := by
  obtain ⟨hl₁, -⟩ := VerifierProgram.retSplit_eq_some_iff.1 hs
  rw [List.append_nil] at hl₁
  subst hl₁
  obtain ⟨b, f, H⟩ := hS
  refine ⟨b, f, fun i h₀' l' r W h0 hl hW ↦ ?_⟩
  simp only [bindB, retSplit_nil_sameH hs hl, List.isEmpty_nil, ↓reduceIte]
  exact H i h₀' l' r W h0 hl hW

theorem formAt_bindB_cons {α : Type} {p : VerifierProgram α} {dS : ι → List Ev → List Ev → Bool}
    {dF : α → ι → List Ev → List Ev → Bool} {h₀ l : List Ev} {a : α} {l₁ l₂ : List Ev}
    (hs : p.retSplit l = some (a, l₁, l₂)) (hl₂ : l₂ ≠ []) (hF : FormAt rd (dF a) (h₀ ++ l₁) l₂) :
    FormAt rd (fun i ↦ bindB p (dS i) fun a ↦ dF a i) h₀ l := by
  obtain ⟨b, f, H⟩ := hF
  refine ⟨b, f, fun i h₀' l' r W h0 hl hW ↦ ?_⟩
  obtain ⟨hs', h1, h2⟩ := retSplit_sameH hl p hs
  have hne : (l'.drop l₁.length).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]
    intro he
    rw [he] at h2
    exact hl₂ (List.length_eq_zero_iff.1 (by rw [h2.length_eq]; rfl))
  simp only [bindB, hs', hne, Bool.false_eq_true, ↓reduceIte]
  refine H i _ _ r W (h0.append h1) h2 ?_
  rw [← List.take_append_drop l₁.length l'] at hW
  simpa only [List.append_assoc] using hW

/-- **`bindB`.** -/
theorem formD_bindB {α : Type} (p : VerifierProgram α) {dS : ι → List Ev → List Ev → Bool}
    {dF : α → ι → List Ev → List Ev → Bool} (hS : FormD rd dS) (hF : ∀ a, FormD rd (dF a)) :
    FormD rd fun i ↦ bindB p (dS i) fun a ↦ dF a i := by
  intro h₀ l
  rcases hs : p.retSplit l with _ | ⟨a, l₁, l₂⟩
  · exact formAt_bindB_none hs (hS h₀ l)
  · by_cases hl₂ : l₂ = []
    · subst hl₂
      exact formAt_bindB_nil hs (hS h₀ l₁)
    · exact formAt_bindB_cons hs hl₂ (hF a _ _)

/-! ## The single events -/

theorem sameH_single {e : Ev} {h' : List Ev} (hs : SameH [e] h') :
    ∃ e', h' = [e'] ∧ SameEv e e' := by
  rcases hs with _ | ⟨he, hn⟩
  exact ⟨_, by rw [sameH_nil_left hn], he⟩

theorem sameH_single_iff {e e' : Ev} : SameH [e] [e'] ↔ SameEv e e' :=
  ⟨fun hs ↦ by rcases hs with _ | ⟨he, -⟩; exact he, fun he ↦ .cons he .nil⟩

theorem SameEv.eq_read {x : E} {e' : Ev} (h : SameEv (.read x) e') : e' = .read x := by
  rcases h with rfl | ⟨_, _, _, _, h, _⟩
  · rfl
  · cases h

theorem SameEv.eq_sample {c : E} {e' : Ev} (h : SameEv (.sample c) e') : e' = .sample c := by
  rcases h with rfl | ⟨_, _, _, _, h, _⟩
  · rfl
  · cases h

theorem SameEv.eq_query {rows : List (List K)} {e' : Ev} (h : SameEv (.query rows) e') :
    e' = .query rows := by
  rcases h with rfl | ⟨_, _, _, _, h, _⟩
  · rfl
  · cases h

/-- An alike history of the same single read, sample or query is that event. -/
theorem sameH_eq_of_nonCommit {l l' : List Ev} (hs : SameH l l')
    (hl : ∀ ht w W, Ev.commit ht w W ∉ l) : l' = l := by
  induction hs with
  | nil => rfl
  | @cons e e' es es' he _ ih =>
    rcases he with rfl | ⟨ht, w, W, W', rfl, rfl⟩
    · rw [ih fun ht w W h ↦ hl ht w W (List.mem_cons_of_mem _ h)]
    · exact absurd List.mem_cons_self (hl ht w W)

theorem formD_readB {post : ι → E → List Ev → Bool} (hp : ∀ x, FormH rd fun i ↦ post i x) :
    FormD rd fun i ↦ readB (post i) := by
  intro h₀ l
  by_cases hl : ∃ x, l = [Ev.read x]
  · obtain ⟨x, rfl⟩ := hl
    obtain ⟨b, f, H⟩ := hp x (h₀ ++ [Ev.read x])
    refine ⟨b, f, fun i h₀' l' r W h0 hl hW ↦ ?_⟩
    rw [sameH_singleton_read hl] at hW ⊢
    exact H i _ r W (h0.append (sameH_refl _)) hW
  · refine ⟨true, fun _ ↦ true, fun i h₀' l' r W h0 hl' _ ↦ ?_⟩
    have : ∀ x, l' ≠ [Ev.read x] := by
      rintro x rfl
      exact hl ⟨x, sameH_singleton_read hl'.symm⟩
    simp only [readB, all_true', Bool.and_true]

theorem formD_sampleB {post : ι → E → List Ev → Bool} (hp : ∀ x, FormH rd fun i ↦ post i x) :
    FormD rd fun i ↦ sampleB (post i) := by
  intro h₀ l
  by_cases hl : ∃ c, l = [Ev.sample c]
  · obtain ⟨c, rfl⟩ := hl
    obtain ⟨b, f, H⟩ := hp c (h₀ ++ [Ev.sample c])
    refine ⟨b, f, fun i h₀' l' r W h0 hl hW ↦ ?_⟩
    obtain ⟨e', rfl, he⟩ := sameH_single hl
    rw [he.eq_sample] at hW ⊢
    exact H i _ r W (h0.append (sameH_refl _)) hW
  · refine ⟨true, fun _ ↦ true, fun i h₀' l' r W h0 hl' _ ↦ ?_⟩
    have : ∀ c, l' ≠ [Ev.sample c] := by
      rintro c rfl
      obtain ⟨e', rfl, he⟩ := sameH_single hl'.symm
      exact hl ⟨c, by rw [he.eq_sample]⟩
    simp only [sampleB, all_true', Bool.and_true]

theorem formD_queryB {post : ι → List (List K) → List Ev → Bool}
    (hp : ∀ x, FormH rd fun i ↦ post i x) : FormD rd fun i ↦ queryB (post i) := by
  intro h₀ l
  by_cases hl : ∃ x, l = [Ev.query x]
  · obtain ⟨x, rfl⟩ := hl
    obtain ⟨b, f, H⟩ := hp x (h₀ ++ [Ev.query x])
    refine ⟨b, f, fun i h₀' l' r W h0 hl hW ↦ ?_⟩
    obtain ⟨e', rfl, he⟩ := sameH_single hl
    rw [he.eq_query] at hW ⊢
    exact H i _ r W (h0.append (sameH_refl _)) hW
  · refine ⟨true, fun _ ↦ true, fun i h₀' l' r W h0 hl' _ ↦ ?_⟩
    have : ∀ x, l' ≠ [Ev.query x] := by
      rintro x rfl
      obtain ⟨e', rfl, he⟩ := sameH_single hl'.symm
      exact hl ⟨x, by rw [he.eq_query]⟩
    simp only [queryB, all_true', Bool.and_true]

theorem formD_oneB {post : ι → List Ev → Bool} (hp : FormH rd post) :
    FormD rd fun i ↦ oneB (post i) := by
  intro h₀ l
  by_cases hl : l.length = 1
  · obtain ⟨e, rfl⟩ := List.length_eq_one_iff.1 hl
    obtain ⟨b, f, H⟩ := hp (h₀ ++ [e])
    refine ⟨b, f, fun i h₀' l' r W h0 hl hW ↦ ?_⟩
    obtain ⟨e', rfl, he⟩ := sameH_single hl
    exact H i _ r W (h0.append (sameH_single_iff.2 he)) hW
  · refine ⟨true, fun _ ↦ true, fun i h₀' l' r W h0 hl' _ ↦ ?_⟩
    have : l'.length ≠ 1 := by rwa [← hl'.length_eq]
    simp only [oneB, all_true', Bool.and_true]
    split
    · simp at this
    · rfl

theorem formD_noMoveB {α : Type} (p : VerifierProgram α) {post : ι → α → List Ev → Bool}
    (hp : ∀ a, FormH rd fun i ↦ post i a) : FormD rd fun i ↦ noMoveB p (post i) := by
  intro h₀ l
  rcases ha : p.after l with _ | q
  · refine ⟨true, fun _ ↦ true, fun i h₀' l' r W h0 hl _ ↦ ?_⟩
    simp only [noMoveB, ← after_sameH hl, ha, all_true', Bool.and_true]
  · cases q with
    | ret a =>
      obtain ⟨b, f, H⟩ := hp a (h₀ ++ l)
      refine ⟨b, f, fun i h₀' l' r W h0 hl hW ↦ ?_⟩
      simp only [noMoveB, ← after_sameH hl, ha]
      exact H i _ r W (h0.append hl) hW
    | _ =>
      refine ⟨true, fun _ ↦ true, fun i h₀' l' r W h0 hl _ ↦ ?_⟩
      simp only [noMoveB, ← after_sameH hl, ha, all_true', Bool.and_true]

/-- **A source read through a map** has the form of the source. -/
theorem formD_map {δ : Type} {φ : γ → δ} {d : ι → List Ev → List Ev → Bool}
    (hd : FormD (fun i W ↦ (rd i W).map φ) d) : FormD rd d := by
  intro h₀ l
  obtain ⟨b, f, H⟩ := hd h₀ l
  exact ⟨b, fun q ↦ f (φ q), fun i h₀' l' r W h0 hl hW ↦ by
    rw [H i h₀' l' r W h0 hl hW, List.all_map]; rfl⟩

end
end Recursion.Density
