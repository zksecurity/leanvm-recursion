/-
  Recursion.Seg.GroupSpec

  Specifications of verifier programs that bound groups of challenges and need no rule for prover
  moves: leanVM's specification calculus without its rules for reads, proofs of work and
  commitments.
-/

module

public import LeanVM.Protocol.EndToEnd.Sound.Frame
public import Recursion.Doom.Rules

/-!
# Group specifications

leanVM's `Spec` (`LeanVM.Protocol.Compile.Spec`) carries a doom predicate that prover moves keep
(`read`, `grind`, `commit`) and a potential that bounds the escape of every group of challenges
(`sample`, `query`, `moveEnd`, `retEnd`, `bound`). The escape bound (`Spec.esc_le`) uses only the
second kind of field. A `GroupSpec` is a `Spec` without the fields of the first kind. It composes
as `Spec` does (`GroupSpec.bind`, `mono`, `congr`, `exPre`, `frame`, `retInv`, the proofs
leanVM's), every `Spec` is one (`Spec.toGroup`), and one more rule needs no precondition:

* `GroupSpec.ofMove`: a specification of a program whose first node is a prover move, from any
  precondition, with doom `True` before that move and the specification's afterwards, and lead `0`.
  A `Spec` cannot have it: the move would have to keep the doom from `True`.

`GroupSpec.esc_le_V`: the escape probability of a group of a whole program is at most the
potential; the bound on its groups is `GroupSpec.bound`. The executable dooms decide a group
specification's doom by the rules of `Recursion.Doom.Rules` (`decides_gbind`, `decides_gframe`,
`decides_ofMove`, ...).
-/

namespace LeanVM.Protocol.Compile

open LeanVM.Parameters VerifierProgram

@[expose] public section

variable {α β : Type}

/-- A **group specification** of the sub-program `p`: a `Spec` without the rules for prover
moves. -/
structure GroupSpec (p : VerifierProgram α) (Pre : List Ev → Prop) (Post : α → List Ev → Prop)
    (εmax L T : ENNReal) where
  /-- Doom, on the local history after `h₀`. -/
  D : List Ev → List Ev → Prop
  /-- The escape potential. -/
  V : List Ev → List Ev → ENNReal
  /-- The potential is a probability bound. -/
  le_one : ∀ h₀ l, V h₀ l ≤ 1
  /-- Doom at the start. -/
  start_D : ∀ h₀, Pre h₀ → D h₀ []
  /-- The lead. -/
  start_V : ∀ h₀, Pre h₀ → V h₀ [] ≤ L
  /-- The potential is a supermartingale over a challenge. -/
  sample : ∀ {h₀ l k}, p.Reach h₀ l → p.after l = some (.sample k) →
    (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, V h₀ (l ++ [Ev.sample c]) ≤ V h₀ l
  /-- An opening does not raise the potential. -/
  query : ∀ {h₀ l i ps k rows}, p.Reach h₀ l → p.after l = some (.query i ps k) →
    answer (h₀ ++ l) i ps = some rows → V h₀ (l ++ [Ev.query rows]) ≤ V h₀ l
  /-- Before a prover move outside doom, the potential is `1`. -/
  moveEnd : ∀ {h₀ l q}, p.Reach h₀ l → p.after l = some q → q.IsMove → ¬ D h₀ l → 1 ≤ V h₀ l
  /-- At a return outside doom, the potential is `1`. -/
  retEnd : ∀ {h₀ l a}, p.Reach h₀ l → p.after l = some (.ret a) → ¬ D h₀ l → 1 ≤ V h₀ l
  /-- At a return in doom, the potential covers the follower's lead. -/
  retDoom : ∀ {h₀ l a}, p.Reach h₀ l → p.after l = some (.ret a) → D h₀ l → min 1 T ≤ V h₀ l
  /-- Returning in doom gives the postcondition. -/
  post : ∀ {h₀ l a}, p.Reach h₀ l → p.after l = some (.ret a) → D h₀ l → Post a (h₀ ++ l)
  /-- At a boundary in doom, the discounted potential is at most `εmax`. -/
  bound : ∀ {h₀ l}, p.Reach h₀ l → l ≠ [] → EndsMove l → D h₀ l →
    (2 : ENNReal)⁻¹ ^ grindBits l * V h₀ l ≤ εmax

variable {p : VerifierProgram α} {Pre Pre' : List Ev → Prop} {Post Post' : α → List Ev → Prop}
  {εmax εmax' L L' T T' : ENNReal}

/-- **A specification is a group specification.** -/
def Spec.toGroup (S : Spec p Pre Post εmax L T) : GroupSpec p Pre Post εmax L T where
  D := S.D
  V := S.V
  le_one := S.le_one
  start_D := S.start_D
  start_V := S.start_V
  sample := S.sample
  query := S.query
  moveEnd := S.moveEnd
  retEnd := S.retEnd
  retDoom := S.retDoom
  post := S.post
  bound := S.bound

theorem Spec.toGroup_D (S : Spec p Pre Post εmax L T) : S.toGroup.D = S.D := rfl

namespace GroupSpec

/-! ## Consequence, transport, dead branches, existential preconditions -/

/-- **Consequence** (`Spec.mono`). -/
def mono (S : GroupSpec p Pre Post εmax L T) (hPre : ∀ h, Pre' h → Pre h)
    (hPost : ∀ a h, Post a h → Post' a h) (hε : εmax ≤ εmax') (hL : L ≤ L') (hT : T' ≤ T) :
    GroupSpec p Pre' Post' εmax' L' T' where
  D := S.D
  V := S.V
  le_one := S.le_one
  start_D h hp := S.start_D h (hPre h hp)
  start_V h hp := (S.start_V h (hPre h hp)).trans hL
  sample := S.sample
  query := S.query
  moveEnd := S.moveEnd
  retEnd := S.retEnd
  retDoom hl ha hD := le_trans (min_le_min_left 1 hT) (S.retDoom hl ha hD)
  post hl ha hD := hPost _ _ (S.post hl ha hD)
  bound hl hne hm hD := (S.bound hl hne hm hD).trans hε

/-- Transport along an equality of programs (`Spec.congr`). -/
def congr {p' : VerifierProgram α} (h : p = p') (S : GroupSpec p Pre Post εmax L T) :
    GroupSpec p' Pre Post εmax L T := h ▸ S

theorem congr_D {p' : VerifierProgram α} (h : p = p') (S : GroupSpec p Pre Post εmax L T) :
    (S.congr h).D = S.D := by
  subst h; rfl

theorem mono_D (S : GroupSpec p Pre Post εmax L T) (hPre : ∀ h, Pre' h → Pre h)
    (hPost : ∀ a h, Post a h → Post' a h) (hε : εmax ≤ εmax') (hL : L ≤ L') (hT : T' ≤ T) :
    (S.mono hPre hPost hε hL hT).D = S.D := rfl

open Classical in
/-- **An existential precondition** (`Spec.exPre`). -/
noncomputable def exPre {ι : Type} {Pre : ι → List Ev → Prop}
    (S : ∀ i, GroupSpec p (Pre i) Post εmax L T) :
    GroupSpec p (fun h ↦ ∃ i, Pre i h) Post εmax L T where
  D h₀ l := if h : ∃ i, Pre i h₀ then (S h.choose).D h₀ l else False
  V h₀ l := if h : ∃ i, Pre i h₀ then (S h.choose).V h₀ l else 1
  le_one h₀ l := by split_ifs <;> first | exact (S _).le_one _ _ | exact le_rfl
  start_D h₀ h := by rw [dite_eq_left h]; exact (S _).start_D h₀ h.choose_spec
  start_V h₀ h := by rw [dite_eq_left h]; exact (S _).start_V h₀ h.choose_spec
  sample hl ha := by
    split_ifs with h
    · exact (S _).sample hl ha
    · exact avg_le_one _ fun _ ↦ le_rfl
  query hl ha hq := by
    split_ifs with h
    · exact (S _).query hl ha hq
    · exact le_rfl
  moveEnd hl ha hm hD := by
    split_ifs at hD ⊢ with h
    · exact (S _).moveEnd hl ha hm hD
    · exact le_rfl
  retEnd hl ha hD := by
    split_ifs at hD ⊢ with h
    · exact (S _).retEnd hl ha hD
    · exact le_rfl
  retDoom hl ha hD := by
    split_ifs at hD ⊢ with h
    exact (S _).retDoom hl ha hD
  post hl ha hD := by
    split_ifs at hD with h
    exact (S _).post hl ha hD
  bound hl hne hm hD := by
    split_ifs at hD ⊢ with h
    exact (S _).bound hl hne hm hD

open Classical in
/-- **The frame rule** (`Spec.frame`). -/
noncomputable def frame (S : GroupSpec p Pre Post εmax L T) (J : List Ev → Prop)
    (hJ : ∀ h₀ l, p.Reach h₀ l → J h₀ → J (h₀ ++ l)) :
    GroupSpec p (fun h ↦ Pre h ∧ J h) (fun a h ↦ Post a h ∧ J h) εmax L T where
  D h₀ l := J h₀ ∧ S.D h₀ l
  V h₀ l := if J h₀ then S.V h₀ l else 1
  le_one h₀ l := by split_ifs; exacts [S.le_one _ _, le_rfl]
  start_D h₀ h := ⟨h.2, S.start_D h₀ h.1⟩
  start_V h₀ h := by simp only [h.2, ↓reduceIte]; exact S.start_V h₀ h.1
  sample {h₀ _ _} hl ha := by
    by_cases hJ0 : J h₀
    · simp only [hJ0, ↓reduceIte]; exact S.sample hl ha
    · simp only [hJ0, ↓reduceIte]; exact avg_le_one _ fun _ ↦ le_rfl
  query {h₀ _ _ _ _ _} hl ha hans := by
    by_cases hJ0 : J h₀
    · simp only [hJ0, ↓reduceIte]; exact S.query hl ha hans
    · simp [hJ0]
  moveEnd {h₀ _ _} hl ha hm hD := by
    by_cases hJ0 : J h₀
    · simp only [hJ0, ↓reduceIte]; exact S.moveEnd hl ha hm fun h ↦ hD ⟨hJ0, h⟩
    · simp [hJ0]
  retEnd {h₀ _ _} hl ha hD := by
    by_cases hJ0 : J h₀
    · simp only [hJ0, ↓reduceIte]; exact S.retEnd hl ha fun h ↦ hD ⟨hJ0, h⟩
    · simp [hJ0]
  retDoom hl ha hD := by simp only [hD.1, ↓reduceIte]; exact S.retDoom hl ha hD.2
  post hl ha hD := ⟨S.post hl ha hD.2, hJ _ _ hl hD.1⟩
  bound hl hne hm hD := by simp only [hD.1, ↓reduceIte]; exact S.bound hl hne hm hD.2

theorem frame_D (S : GroupSpec p Pre Post εmax L T) (J : List Ev → Prop)
    (hJ : ∀ h₀ l, p.Reach h₀ l → J h₀ → J (h₀ ++ l)) (h₀ l : List Ev) :
    (frame S J hJ).D h₀ l ↔ J h₀ ∧ S.D h₀ l := Iff.rfl

/-- **A return invariant** (`Spec.retInv`). -/
def retInv (S : GroupSpec p Pre Post εmax L T) (Q : α → Prop)
    (hQ : ∀ l a, p.after l = some (.ret a) → Q a) :
    GroupSpec p Pre (fun a h ↦ Post a h ∧ Q a) εmax L T where
  D := S.D
  V := S.V
  le_one := S.le_one
  start_D := S.start_D
  start_V := S.start_V
  sample := S.sample
  query := S.query
  moveEnd := S.moveEnd
  retEnd := S.retEnd
  retDoom := S.retDoom
  post hl ha hD := ⟨S.post hl ha hD, hQ _ _ ha⟩
  bound := S.bound

theorem retInv_D (S : GroupSpec p Pre Post εmax L T) (Q : α → Prop)
    (hQ : ∀ l a, p.after l = some (.ret a) → Q a) : (S.retInv Q hQ).D = S.D := rfl

/-! ## A first prover move -/

open Classical in
/-- **A program whose first node is a prover move, from any precondition**: doom `True` before the
move, the specification's after it; potential `0` before the move. -/
noncomputable def ofMove (S : Spec p Pre Post εmax L T) (hm : ∃ q, p.after [] = some q ∧ q.IsMove) :
    GroupSpec p Pre' Post εmax 0 T where
  D h₀ l := l = [] ∨ S.D h₀ l
  V h₀ l := if l = [] then 0 else S.V h₀ l
  le_one h₀ l := by split_ifs; exacts [zero_le, S.le_one _ _]
  start_D _ _ := .inl rfl
  start_V _ _ := by simp
  sample {h₀ l k} hl ha := by
    rcases eq_or_ne l [] with rfl | hne
    · obtain ⟨q, hq, hmv⟩ := hm
      rw [hq, Option.some.injEq] at ha
      subst ha
      exact absurd hmv id
    · simp only [hne, ↓reduceIte, List.append_eq_nil_iff, List.cons_ne_self, and_false]
      exact S.sample hl ha
  query {h₀ l i ps k rows} hl ha hans := by
    rcases eq_or_ne l [] with rfl | hne
    · obtain ⟨q, hq, hmv⟩ := hm
      rw [hq, Option.some.injEq] at ha
      subst ha
      exact absurd hmv id
    · simp only [hne, ↓reduceIte, List.append_eq_nil_iff, List.cons_ne_self, and_false]
      exact S.query hl ha hans
  moveEnd {h₀ l q} hl ha hmv hD := by
    have hne : l ≠ [] := fun h ↦ hD (.inl h)
    simp only [hne, ↓reduceIte]
    exact S.moveEnd hl ha hmv fun h ↦ hD (.inr h)
  retEnd {h₀ l a} hl ha hD := by
    have hne : l ≠ [] := fun h ↦ hD (.inl h)
    simp only [hne, ↓reduceIte]
    exact S.retEnd hl ha fun h ↦ hD (.inr h)
  retDoom {h₀ l a} hl ha hD := by
    rcases eq_or_ne l [] with rfl | hne
    · obtain ⟨q, hq, hmv⟩ := hm
      rw [hq, Option.some.injEq] at ha
      subst ha
      exact absurd hmv id
    · simp only [hne, ↓reduceIte]
      exact S.retDoom hl ha (hD.resolve_left hne)
  post {h₀ l a} hl ha hD := by
    rcases eq_or_ne l [] with rfl | hne
    · obtain ⟨q, hq, hmv⟩ := hm
      rw [hq, Option.some.injEq] at ha
      subst ha
      exact absurd hmv id
    · exact S.post hl ha (hD.resolve_left hne)
  bound {h₀ l} hl hne hmv hD := by
    simp only [hne, ↓reduceIte]
    exact S.bound hl hne hmv (hD.resolve_left hne)

theorem ofMove_D (S : Spec p Pre Post εmax L T) (hm : ∃ q, p.after [] = some q ∧ q.IsMove)
    (h₀ l : List Ev) : (ofMove (Pre' := Pre') S hm).D h₀ l ↔ l = [] ∨ S.D h₀ l := Iff.rfl

/-! ## Sequencing -/

section Bind

variable {f : α → VerifierProgram β} {Q : β → List Ev → Prop} {Lp Lf : ENNReal}
  (S : GroupSpec p Pre Post εmax Lp Lf) (F : ∀ a, GroupSpec (f a) (Post a) Q εmax Lf T)

/-- Doom of `p.bind f` (`Spec.bindD`). -/
def bindD (h₀ l : List Ev) : Prop :=
  match p.retSplit l with
  | none => S.D h₀ l
  | some (a, l₁, l₂) => (l₂ = [] → S.D h₀ l₁) ∧ (F a).D (h₀ ++ l₁) l₂

open Classical in
/-- The potential of `p.bind f` (`Spec.bindV`). -/
noncomputable def bindV (h₀ l : List Ev) : ENNReal :=
  match p.retSplit l with
  | none => S.V h₀ l
  | some (a, l₁, l₂) => if l₂ = [] ∧ ¬ S.D h₀ l₁ then 1 else (F a).V (h₀ ++ l₁) l₂

variable {S F}

theorem bindD_none {h₀ l : List Ev} (hs : p.retSplit l = none) :
    bindD S F h₀ l ↔ S.D h₀ l := by
  unfold bindD; rw [hs]

theorem bindD_some {h₀ l : List Ev} {a : α} {l₁ l₂ : List Ev}
    (hs : p.retSplit l = some (a, l₁, l₂)) :
    bindD S F h₀ l ↔ (l₂ = [] → S.D h₀ l₁) ∧ (F a).D (h₀ ++ l₁) l₂ := by
  unfold bindD; rw [hs]

theorem bindV_none {h₀ l : List Ev} (hs : p.retSplit l = none) :
    bindV S F h₀ l = S.V h₀ l := by
  unfold bindV; rw [hs]

open Classical in
theorem bindV_some {h₀ l : List Ev} {a : α} {l₁ l₂ : List Ev}
    (hs : p.retSplit l = some (a, l₁, l₂)) :
    bindV S F h₀ l = if l₂ = [] ∧ ¬ S.D h₀ l₁ then 1 else (F a).V (h₀ ++ l₁) l₂ := by
  unfold bindV; rw [hs]

theorem bindV_after {h₀ l : List Ev} {a : α} {l₁ l₂ : List Ev}
    (hs : p.retSplit l = some (a, l₁, l₂)) (hne : l₂ ≠ []) :
    bindV S F h₀ l = (F a).V (h₀ ++ l₁) l₂ := by
  rw [bindV_some hs]; simp [hne]

theorem ret_doom {h₀ l₁ : List Ev} {a : α} (hp : p.Reach h₀ l₁)
    (ha : p.after l₁ = some (ret a)) (hD : S.D h₀ l₁) :
    (F a).D (h₀ ++ l₁) [] ∧ (F a).V (h₀ ++ l₁) [] ≤ S.V h₀ l₁ := by
  have hpost := S.post hp ha hD
  exact ⟨(F a).start_D _ hpost,
    le_trans (le_min ((F a).le_one _ _) ((F a).start_V _ hpost)) (S.retDoom hp ha hD)⟩

theorem bindV_le_at_ret {h₀ l₁ : List Ev} {a : α} (hp : p.Reach h₀ l₁)
    (ha : p.after l₁ = some (ret a)) : bindV S F h₀ l₁ ≤ S.V h₀ l₁ := by
  rw [bindV_some (retSplit_self ha)]
  by_cases hD : S.D h₀ l₁
  · simpa [hD] using (ret_doom hp ha hD).2
  · simpa [hD] using S.retEnd hp ha hD

theorem bindD_at_ret {h₀ l₁ : List Ev} {a : α} (hp : p.Reach h₀ l₁)
    (ha : p.after l₁ = some (ret a)) (hD : S.D h₀ l₁) : bindD S F h₀ l₁ :=
  (bindD_some (retSplit_self ha)).2 ⟨fun _ ↦ hD, (ret_doom hp ha hD).1⟩

theorem bindV_le_child {h₀ l : List Ev} {e : Ev} (hs : p.retSplit l = none)
    (hp : p.Reach h₀ (l ++ [e])) : bindV S F h₀ (l ++ [e]) ≤ S.V h₀ (l ++ [e]) := by
  rcases hs' : p.retSplit (l ++ [e]) with _ | ⟨a, l₁, l₂⟩
  · rw [bindV_none hs']
  · obtain ⟨rfl, rfl⟩ := retSplit_concat hs hs'
    exact bindV_le_at_ret hp (by simpa using (retSplit_eq_some_iff.1 hs').2)

theorem bindV_of_not_bindD {h₀ l : List Ev} {a : α} {l₁ l₂ : List Ev}
    (hs : p.retSplit l = some (a, l₁, l₂)) (hD : ¬ bindD S F h₀ l) :
    1 ≤ bindV S F h₀ l ∨ (bindV S F h₀ l = (F a).V (h₀ ++ l₁) l₂ ∧ ¬ (F a).D (h₀ ++ l₁) l₂) := by
  rw [bindD_some hs] at hD
  rw [bindV_some hs]
  by_cases hc : l₂ = [] ∧ ¬ S.D h₀ l₁
  · exact .inl (by simp [hc])
  · refine .inr ⟨by simp [hc], fun hF ↦ hD ⟨fun h ↦ ?_, hF⟩⟩
    by_contra hn
    exact hc ⟨h, hn⟩

theorem bindV_of_bindD {h₀ l : List Ev} {a : α} {l₁ l₂ : List Ev}
    (hs : p.retSplit l = some (a, l₁, l₂)) (hD : bindD S F h₀ l) :
    bindV S F h₀ l = (F a).V (h₀ ++ l₁) l₂ ∧ (F a).D (h₀ ++ l₁) l₂ := by
  rw [bindD_some hs] at hD
  rw [bindV_some hs]
  refine ⟨?_, hD.2⟩
  have : ¬ (l₂ = [] ∧ ¬ S.D h₀ l₁) := fun ⟨h1, h2⟩ ↦ h2 (hD.1 h1)
  simp only [this, ite_false]

variable (S F)

/-- **Sequencing** (`Spec.bind`). -/
noncomputable def bind : GroupSpec (p.bind f) Pre Q εmax Lp T where
  D := bindD S F
  V := bindV S F
  le_one h₀ l := by
    unfold bindV
    split
    · exact S.le_one _ _
    · split_ifs
      · exact le_rfl
      · exact (F _).le_one _ _
  start_D h₀ hPre := by
    rcases hs : p.retSplit [] with _ | ⟨a, l₁, l₂⟩
    · exact (bindD_none hs).2 (S.start_D h₀ hPre)
    · obtain ⟨he, ha⟩ := retSplit_eq_some_iff.1 hs
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 he.symm
      exact bindD_at_ret .nil ha (S.start_D h₀ hPre)
  start_V h₀ hPre := by
    rcases hs : p.retSplit [] with _ | ⟨a, l₁, l₂⟩
    · rw [bindV_none hs]; exact S.start_V h₀ hPre
    · obtain ⟨he, ha⟩ := retSplit_eq_some_iff.1 hs
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 he.symm
      exact (bindV_le_at_ret .nil ha).trans (S.start_V h₀ hPre)
  sample := by
    intro h₀ l k hl ha
    rcases reach_bind_pos hl with ⟨hs, hr, q, hq, hnr, hb⟩ | ⟨a, l₁, l₂, hs, -, -, -, h2, hb⟩
    · rw [ha] at hb
      cases q with
      | ret a => exact absurd rfl (hnr a)
      | sample k' =>
        rw [bindV_none hs]
        calc (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, bindV S F h₀ (l ++ [Ev.sample c])
            ≤ (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, S.V h₀ (l ++ [Ev.sample c]) := by
              gcongr with c
              exact bindV_le_child hs (.sample c hr hq)
          _ ≤ S.V h₀ l := S.sample hr hq
      | _ => simp [VerifierProgram.bind] at hb
    · have hfa : (f a).after l₂ = some (.sample k) := hb.symm.trans ha
      have hc : ∀ c, bindV S F h₀ (l ++ [Ev.sample c]) = (F a).V (h₀ ++ l₁) (l₂ ++ [Ev.sample c]) :=
        fun c ↦ bindV_after (retSplit_append [Ev.sample c] hs) (by simp)
      simp only [hc]
      rw [bindV_some hs]
      split_ifs
      · exact avg_le_one _ fun c ↦ (F a).le_one _ _
      · exact (F a).sample h2 hfa
  query := by
    intro h₀ l i ps k rows hl ha hans
    rcases reach_bind_pos hl with ⟨hs, hr, q, hq, hnr, hb⟩ | ⟨a, l₁, l₂, hs, he, -, -, h2, hb⟩
    · rw [ha] at hb
      cases q with
      | ret a => exact absurd rfl (hnr a)
      | query i' ps' k' =>
        simp only [VerifierProgram.bind, Option.some.injEq, VerifierProgram.query.injEq] at hb
        obtain ⟨rfl, rfl, -⟩ := hb
        rw [bindV_none hs]
        exact (bindV_le_child hs (.query hr hq hans)).trans (S.query hr hq hans)
      | _ => simp [VerifierProgram.bind] at hb
    · have hfa : (f a).after l₂ = some (.query i ps k) := hb.symm.trans ha
      rw [bindV_after (retSplit_append [Ev.query rows] hs) (by simp), bindV_some hs]
      split_ifs
      · exact (F a).le_one _ _
      · exact (F a).query h2 hfa (by rw [List.append_assoc, ← he]; exact hans)
  moveEnd := by
    intro h₀ l q' hl ha hm hD
    rcases reach_bind_pos hl with ⟨hs, hr, q, hq, hnr, hb⟩ | ⟨a, l₁, l₂, hs, -, -, -, h2, hb⟩
    · rw [ha, Option.some.injEq] at hb
      subst hb
      rw [bindV_none hs]
      exact S.moveEnd hr hq ((bind_isMove hnr).1 hm) (fun h ↦ hD ((bindD_none hs).2 h))
    · rcases bindV_of_not_bindD hs hD with h | ⟨h, hn⟩
      · exact h
      · rw [h]; exact (F a).moveEnd h2 (hb.symm.trans ha) hm hn
  retEnd := by
    intro h₀ l b hl ha hD
    rcases reach_bind_pos hl with ⟨hs, hr, q, hq, hnr, hb⟩ | ⟨a, l₁, l₂, hs, -, -, -, h2, hb⟩
    · rw [ha] at hb
      cases q with
      | ret a => exact absurd rfl (hnr a)
      | _ => simp [VerifierProgram.bind] at hb
    · rcases bindV_of_not_bindD hs hD with h | ⟨h, hn⟩
      · exact h
      · rw [h]; exact (F a).retEnd h2 (hb.symm.trans ha) hn
  retDoom := by
    intro h₀ l b hl ha hD
    rcases reach_bind_pos hl with ⟨hs, hr, q, hq, hnr, hb⟩ | ⟨a, l₁, l₂, hs, -, -, -, h2, hb⟩
    · rw [ha] at hb
      cases q with
      | ret a => exact absurd rfl (hnr a)
      | _ => simp [VerifierProgram.bind] at hb
    · obtain ⟨h, hF⟩ := bindV_of_bindD hs hD
      rw [h]; exact (F a).retDoom h2 (hb.symm.trans ha) hF
  post := by
    intro h₀ l b hl ha hD
    rcases reach_bind_pos hl with ⟨hs, hr, q, hq, hnr, hb⟩ | ⟨a, l₁, l₂, hs, he, -, -, h2, hb⟩
    · rw [ha] at hb
      cases q with
      | ret a => exact absurd rfl (hnr a)
      | _ => simp [VerifierProgram.bind] at hb
    · have := (F a).post h2 (hb.symm.trans ha) (bindV_of_bindD hs hD).2
      rwa [List.append_assoc, ← he] at this
  bound := by
    intro h₀ l hl hne hm hD
    rcases reach_bind_pos hl with ⟨hs, hr, -, -, -, -⟩ | ⟨a, l₁, l₂, hs, he, h1, ha1, h2, hb⟩
    · rw [bindV_none hs]
      exact S.bound hr hne hm ((bindD_none hs).1 hD)
    · obtain ⟨hV, hF⟩ := bindV_of_bindD hs hD
      rw [hV]
      by_cases h₂ : l₂ = []
      · subst h₂
        simp only [List.append_nil] at he
        subst he
        have hD₁ := ((bindD_some hs).1 hD).1 rfl
        exact le_trans (by gcongr; exact (ret_doom h1 ha1 hD₁).2) (S.bound h1 hne hm hD₁)
      · subst he
        rw [grindBits_append h₂]
        exact (F a).bound h2 h₂ ((endsMove_append h₂).1 hm) hF

theorem bind_D : (S.bind F).D = bindD S F := rfl

/-- **Sequencing** in `do`-notation. -/
noncomputable def bind' : GroupSpec (p >>= f) Pre Q εmax Lp T := S.bind F

theorem bind'_D : (S.bind' F).D = bindD S F := rfl

end Bind

/-! ## The escape of a group -/

variable {P : VerifierProgram Bool} {PostB : Bool → List Ev → Prop}

/-- **The escape probability of a group is at most the potential**, for a group specification
of a whole program (`Spec.esc_le`). -/
theorem esc_le_V (S : GroupSpec P (fun _ ↦ False) PostB εmax L 0) :
    ∀ (q : VerifierProgram Bool) {l : List Ev}, P.Reachable l → P.after l = some q →
      esc (S.D []) l q ≤ S.V [] l
  | .ret true, l, hl, ha => by
    simp only [esc]
    split_ifs with hD
    · exact zero_le
    · exact S.retEnd (reach_nil_iff.2 hl) ha hD
  | .ret false, l, _, _ => by simp [esc]
  | .fail, l, _, _ => by simp [esc]
  | .read k, l, hl, ha => by
    simp only [esc]
    split_ifs with hD
    · exact zero_le
    · exact S.moveEnd (reach_nil_iff.2 hl) ha trivial hD
  | .grind b k, l, hl, ha => by
    simp only [esc]
    split_ifs with hD
    · exact zero_le
    · exact S.moveEnd (reach_nil_iff.2 hl) ha trivial hD
  | .commit ht w k, l, hl, ha => by
    simp only [esc]
    split_ifs with hD
    · exact zero_le
    · exact S.moveEnd (reach_nil_iff.2 hl) ha trivial hD
  | .sample k, l, hl, ha => by
    simp only [esc]
    calc (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, esc (S.D []) (l ++ [Ev.sample c]) (k c)
        ≤ (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, S.V [] (l ++ [Ev.sample c]) := by
          gcongr with c
          exact esc_le_V S (k c) (.sample c hl ha) (by rw [after_snoc _ ha]; simp [after])
      _ ≤ S.V [] l := S.sample (reach_nil_iff.2 hl) ha
  | .query i ps k, l, hl, ha => by
    simp only [esc]
    split
    · rename_i rows hans
      exact (esc_le_V S (k rows) (.query hl ha hans) (by rw [after_snoc _ ha]; simp [after])).trans
        (S.query (reach_nil_iff.2 hl) ha (by simpa using hans))
    · exact zero_le

end GroupSpec

end
end LeanVM.Protocol.Compile

/-! ## Deciding a group specification's doom -/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile

@[expose] public section

variable {α β : Type} {p : VerifierProgram α} {Pre : List Ev → Prop} {Post : α → List Ev → Prop}
  {εmax L T : ENNReal} {Dom : List Ev → Prop}

/-- **A specification's doom, as a group specification's.** -/
theorem decides_toGroup {S : Spec p Pre Post εmax L T} {d : List Ev → List Ev → Bool}
    (hS : Decides Dom d p S.D) : Decides Dom d p S.toGroup.D := hS

/-- **A sequence** of group specifications (`decides_bind`). -/
theorem decides_gbind {f : α → VerifierProgram β} {Q : β → List Ev → Prop} {Lp Lf : ENNReal}
    {S : GroupSpec p Pre Post εmax Lp Lf} {F : ∀ a, GroupSpec (f a) (Post a) Q εmax Lf T}
    {dS : List Ev → List Ev → Bool} {dF : α → List Ev → List Ev → Bool}
    (hS : Decides Dom dS p S.D) (hF : ∀ a, Decides (RetDom Dom p a) (dF a) (f a) (F a).D) :
    Decides Dom (bindB p dS dF) (p >>= f) (S.bind' F).D := by
  intro h₀ l hD hl hne
  rw [GroupSpec.bind'_D]
  unfold bindB
  rcases hs : p.retSplit l with _ | ⟨a, l₁, l₂⟩
  · rw [GroupSpec.bindD_none hs]
    exact hS h₀ l hD (VerifierProgram.reach_of_reach_bind hl hs) hne
  · rw [GroupSpec.bindD_some hs]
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

/-- **A framed group specification.** -/
theorem decides_gframe {S : GroupSpec p Pre Post εmax L T} {J : List Ev → Prop}
    {hJ : ∀ h₀ l, p.Reach h₀ l → J h₀ → J (h₀ ++ l)} {j : List Ev → Bool}
    {dS : List Ev → List Ev → Bool} (hj : ∀ h₀, Dom h₀ → (j h₀ = true ↔ J h₀))
    (hS : Decides Dom dS p S.D) :
    Decides Dom (frameB j dS) p (GroupSpec.frame S J hJ).D := by
  intro h₀ l hD hl hne
  rw [GroupSpec.frame_D]
  simp only [frameB, Bool.and_eq_true, hj h₀ hD, hS h₀ l hD hl hne]

/-- **A transported group specification.** -/
theorem decides_gcongr {p' : VerifierProgram α} {h : p = p'} {S : GroupSpec p Pre Post εmax L T}
    {d : List Ev → List Ev → Bool} (hS : Decides Dom d p S.D) :
    Decides Dom d p' (S.congr h).D := by
  subst h
  rw [GroupSpec.congr_D]
  exact hS

/-- **A consequence.** -/
theorem decides_gmono {Pre' : List Ev → Prop} {Post' : α → List Ev → Prop} {εmax' L' T' : ENNReal}
    {S : GroupSpec p Pre Post εmax L T} {hPre : ∀ h, Pre' h → Pre h}
    {hPost : ∀ a h, Post a h → Post' a h} {hε : εmax ≤ εmax'} {hL : L ≤ L'} {hT : T' ≤ T}
    {d : List Ev → List Ev → Bool} (hS : Decides Dom d p S.D) :
    Decides Dom d p (S.mono hPre hPost hε hL hT).D :=
  hS

/-- **A return invariant.** -/
theorem decides_gretInv {S : GroupSpec p Pre Post εmax L T} {Q : α → Prop}
    {hQ : ∀ l a, p.after l = some (.ret a) → Q a} {d : List Ev → List Ev → Bool}
    (hS : Decides Dom d p S.D) : Decides Dom d p (S.retInv Q hQ).D :=
  hS

/-- **A first prover move**: on non-empty runs the doom is the specification's. -/
theorem decides_ofMove {Pre' : List Ev → Prop} {S : Spec p Pre Post εmax L T}
    {hm : ∃ q, p.after [] = some q ∧ q.IsMove} {d : List Ev → List Ev → Bool}
    (hS : Decides Dom d p S.D) : Decides Dom d p (GroupSpec.ofMove (Pre' := Pre') S hm).D := by
  intro h₀ l hD hl hne
  rw [GroupSpec.ofMove_D, hS h₀ l hD hl hne]
  exact ⟨.inr, fun h ↦ h.resolve_left hne⟩

/-- **A case split** of group specifications (`decides_dite`). -/
theorem decides_gdite {c : Prop} {i₁ i₂ : Decidable c} {S₁ : c → GroupSpec p Pre Post εmax L T}
    {S₂ : ¬ c → GroupSpec p Pre Post εmax L T} {d₁ d₂ : List Ev → List Ev → Bool}
    (h₁ : ∀ hc, Decides Dom d₁ p (S₁ hc).D) (h₂ : ∀ hc, Decides Dom d₂ p (S₂ hc).D) :
    Decides Dom (@ite _ c i₁ d₁ d₂) p (@dite _ c i₂ S₁ S₂).D := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, ↓reduceDIte]
    exact h₁ hc
  · simp only [hc, ↓reduceIte, ↓reduceDIte]
    exact h₂ hc

/-- **A case split** of group specifications, its condition decided by a Bool
(`decides_dite_of`). -/
theorem decides_gdite_of {c : Prop} [Decidable c] {b : Bool} (hb : b = true ↔ c)
    {S₁ : c → GroupSpec p Pre Post εmax L T} {S₂ : ¬ c → GroupSpec p Pre Post εmax L T}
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

end
end Recursion.Doom
