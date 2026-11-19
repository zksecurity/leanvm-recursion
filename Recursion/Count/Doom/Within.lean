/-
  Recursion.Count.Doom.Within

  The steps of a counted doom per event of its history: the rules' bounds.
-/

module

public import Recursion.Count.Doom.Rules
public import Recursion.Count.Run
public import LeanVM.Protocol.Verifier.Deferred

/-!
# Steps per event

A history is *good* at `N` and `Lw` (`GoodHist N Lw h`) when it has at most `N` events and its
committed words have rows of at most `Lw` words; a prefix of a good history is good.
`Within N Lw C d`: on every good history `h₀ ++ l`, the counted doom `d` at `(h₀, l)` takes at
most `(|l| + 1)·K + C` steps, `K = doomK N = 64·(3N + 4)`.

A sequence walks its first part along `l`, at most `2|l| + 1` steps, and extends the history, at
most `N + 1`, so it adds `S = 3N + 4` to its parts' constants (`bindB_le`). A sequence whose first
part reads an event before it returns (`Consumes`, every part that is not a return,
`consumes_of_ne_ret`) runs its continuation on fewer events and pays up to `K` of the
continuation's constant out of the event (`bindB_le_consumes`): a doom that recurses through such a
sequence has a constant independent of the recursion's depth.
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Front
open Recursion.Counted

@[expose] public section

variable {α : Type}

/-- **A good history**: at most `N` events, and rows of at most `Lw` words in its committed
words. -/
def GoodHist (N Lw : ℕ) (h : List Ev) : Prop :=
  h.length ≤ N ∧ ∀ c ∈ commits h, ∀ v, (c.2.2 v).length ≤ Lw

/-- **A counted doom within `C`**: on every good history `h₀ ++ l`, at most `(|l| + 1)·K + C`
steps. -/
def Within (N Lw C : ℕ) (d : List Ev → List Ev → Counted Bool) : Prop :=
  ∀ h₀ l, GoodHist N Lw (h₀ ++ l) → (d h₀ l).steps ≤ (l.length + 1) * doomK N + C

/-- **A counted predicate within `C` steps** on good histories. -/
def PredWithin (N Lw C : ℕ) (P : List Ev → Counted Bool) : Prop :=
  ∀ h, GoodHist N Lw h → (P h).steps ≤ C

/-- `p` reads an event before it returns. -/
def Consumes (p : VerifierProgram α) : Prop :=
  ∀ l a l₁ l₂, p.retSplit l = some (a, l₁, l₂) → l₁ ≠ []

variable {N Lw C : ℕ}

theorem commits_append (h l : List Ev) : commits (h ++ l) = commits h ++ commits l :=
  commits_append_hist h l

theorem GoodHist.prefix {h l : List Ev} (hg : GoodHist N Lw (h ++ l)) : GoodHist N Lw h := by
  refine ⟨?_, fun c hc v ↦ hg.2 c (by rw [commits_append]; exact List.mem_append_left _ hc) v⟩
  have := hg.1
  simp only [List.length_append] at this
  omega

theorem Within.mono {d : List Ev → List Ev → Counted Bool} {C' : ℕ} (h : Within N Lw C d)
    (hC : C ≤ C') : Within N Lw C' d := fun h₀ l hl ↦ (h h₀ l hl).trans (by omega)

theorem PredWithin.mono {P : List Ev → Counted Bool} {C' : ℕ} (h : PredWithin N Lw C P)
    (hC : C ≤ C') : PredWithin N Lw C' P := fun x hx ↦ (h x hx).trans hC

/-- **A return reads no event**: every other program consumes. -/
theorem consumes_of_ne_ret {p : VerifierProgram α} (hp : ∀ a, p ≠ .ret a) : Consumes p := by
  intro l a l₁ l₂ h h₁
  subst h₁
  obtain ⟨-, ha⟩ := VerifierProgram.retSplit_spec p l h
  cases p with
  | ret b => exact hp b rfl
  | _ => simp [VerifierProgram.after] at ha

theorem consumes_sampleChallenge : Consumes VerifierProgram.sampleChallenge :=
  consumes_of_ne_ret fun _ h ↦ by cases h

theorem consumes_readScalar : Consumes VerifierProgram.readScalar :=
  consumes_of_ne_ret fun _ h ↦ by cases h

theorem consumes_readScalars {k : ℕ} (hk : 0 < k) : Consumes (VerifierProgram.readScalars k) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact consumes_of_ne_ret fun _ h ↦ by cases h

theorem consumes_readCommitment (ht w : ℕ) : Consumes (VerifierProgram.readCommitment ht w) :=
  consumes_of_ne_ret fun _ h ↦ by cases h

theorem consumes_gkrStep (step : ℕ) (s : Verifier.GkrState) : Consumes (Verifier.gkrStep step s) :=
  consumes_of_ne_ret fun _ h ↦ by cases h

theorem retSplit_steps_le : ∀ (p : VerifierProgram α) (l : List Ev),
    (Steps.retSplit p l).steps ≤ 2 * l.length + 1
  | .ret _, _ => by simp [Steps.retSplit]
  | .fail, [] => by simp [Steps.retSplit]
  | .fail, _ :: _ => by simp [Steps.retSplit]
  | .read _, [] => by simp [Steps.retSplit]
  | .sample _, [] => by simp [Steps.retSplit]
  | .grind _ _, [] => by simp [Steps.retSplit]
  | .commit _ _ _, [] => by simp [Steps.retSplit]
  | .query _ _ _, [] => by simp [Steps.retSplit]
  | .read k, e :: es => by
    cases e with
    | read x =>
      have := retSplit_steps_le (k x) es
      simp only [Steps.retSplit, bind_steps, tick_steps, step_steps, List.length_cons]; omega
    | _ => simp [Steps.retSplit]
  | .sample k, e :: es => by
    cases e with
    | sample c =>
      have := retSplit_steps_le (k c) es
      simp only [Steps.retSplit, bind_steps, tick_steps, step_steps, List.length_cons]; omega
    | _ => simp [Steps.retSplit]
  | .grind b k, e :: es => by
    cases e with
    | grind b' =>
      have := retSplit_steps_le k es
      simp only [Steps.retSplit, bind_steps, tick_steps, List.length_cons]
      split
      · simp only [bind_steps, step_steps]; omega
      · simp only [step_steps]; omega
    | _ => simp [Steps.retSplit]
  | .commit h w k, e :: es => by
    cases e with
    | commit h' w' word =>
      have := retSplit_steps_le k es
      simp only [Steps.retSplit, bind_steps, tick_steps, List.length_cons]
      split
      · simp only [bind_steps, step_steps]; omega
      · simp only [step_steps]; omega
    | _ => simp [Steps.retSplit]
  | .query i ps k, e :: es => by
    cases e with
    | query rows =>
      have := retSplit_steps_le (k rows) es
      simp only [Steps.retSplit, bind_steps, tick_steps, step_steps, List.length_cons]; omega
    | _ => simp [Steps.retSplit]

theorem noneB_le (hC : 1 ≤ C) : Within N Lw C Steps.noneB := fun _ _ _ ↦ by
  simp only [Steps.noneB, step_steps]; omega

theorem falseB_le (hC : 1 ≤ C) : Within N Lw C (fun _ _ ↦ step false) := fun _ _ _ ↦ by
  simp only [step_steps]; omega

theorem trueB_le (hC : 1 ≤ C) : Within N Lw C (fun _ _ ↦ step true) := fun _ _ _ ↦ by
  simp only [step_steps]; omega

theorem le_bound_succ {x K l C : ℕ} (h : x ≤ C) : x ≤ (l + 1) * K + C := by
  have := Nat.zero_le ((l + 1) * K); omega

/-- **A sequence**: its walk and the history's extension, then one of the two dooms. -/
theorem bindB_le {p : VerifierProgram α} {dS : List Ev → List Ev → Counted Bool}
    {dF : α → List Ev → List Ev → Counted Bool} {C₁ C₂ : ℕ} (hS : Within N Lw C₁ dS)
    (hF : ∀ a, Within N Lw C₂ (dF a)) (h1 : C₁ + (3 * N + 4) ≤ C) (h2 : C₂ + (3 * N + 4) ≤ C) :
    Within N Lw C (Steps.bindB p dS dF) := by
  intro h₀ l hl
  have hN := hl.1
  simp only [List.length_append] at hN
  have hw := retSplit_steps_le p l
  simp only [Steps.bindB, bind_steps, retSplit_val]
  rcases hr : p.retSplit l with _ | ⟨a, l₁, l₂⟩
  · dsimp only
    have := hS h₀ l hl
    omega
  · obtain ⟨rfl, -⟩ := VerifierProgram.retSplit_spec p _ hr
    dsimp only
    simp only [List.length_append] at hN hw ⊢
    simp only [bind_steps, tick]
    split
    · have := hS h₀ l₁ (GoodHist.prefix (l := l₂) (by rw [List.append_assoc]; exact hl))
      have : (l₁.length + 1) * doomK N ≤ (l₁.length + l₂.length + 1) * doomK N :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · simp only [bind_steps, append_steps, append_val]
      have := hF a (h₀ ++ l₁) l₂ (by rw [List.append_assoc]; exact hl)
      have : (l₂.length + 1) * doomK N ≤ (l₁.length + l₂.length + 1) * doomK N :=
        Nat.mul_le_mul_right _ (by omega)
      omega

/-- **A sequence whose first part reads an event before it returns**: the continuation runs on
fewer events and pays up to `K` of its constant out of the event. -/
theorem bindB_le_consumes {p : VerifierProgram α} (hp : Consumes p)
    {dS : List Ev → List Ev → Counted Bool} {dF : α → List Ev → List Ev → Counted Bool}
    {C₁ C₂ : ℕ} (hS : Within N Lw C₁ dS) (hF : ∀ a, Within N Lw C₂ (dF a))
    (h1 : C₁ + (3 * N + 4) ≤ C) (h2 : C₂ + (3 * N + 4) ≤ C + doomK N) :
    Within N Lw C (Steps.bindB p dS dF) := by
  intro h₀ l hl
  have hN := hl.1
  simp only [List.length_append] at hN
  have hw := retSplit_steps_le p l
  simp only [Steps.bindB, bind_steps, retSplit_val]
  rcases hr : p.retSplit l with _ | ⟨a, l₁, l₂⟩
  · dsimp only
    have := hS h₀ l hl
    omega
  · have hne := hp l a l₁ l₂ hr
    have h1' : 1 ≤ l₁.length := List.length_pos_iff.mpr hne
    obtain ⟨rfl, -⟩ := VerifierProgram.retSplit_spec p _ hr
    dsimp only
    simp only [List.length_append] at hN hw ⊢
    simp only [bind_steps, tick]
    split
    · have := hS h₀ l₁ (GoodHist.prefix (l := l₂) (by rw [List.append_assoc]; exact hl))
      have : (l₁.length + 1) * doomK N ≤ (l₁.length + l₂.length + 1) * doomK N :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · simp only [bind_steps, append_steps, append_val]
      have := hF a (h₀ ++ l₁) l₂ (by rw [List.append_assoc]; exact hl)
      have hm : (l₂.length + 1) * doomK N + doomK N ≤ (l₁.length + l₂.length + 1) * doomK N := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      omega

theorem frameB_le {j : List Ev → Counted Bool} {dS : List Ev → List Ev → Counted Bool}
    {J C₁ : ℕ} (hj : PredWithin N Lw J j) (hS : Within N Lw C₁ dS) (h : J + C₁ + 1 ≤ C) :
    Within N Lw C (Steps.frameB j dS) := by
  intro h₀ l hl
  have := hj h₀ (GoodHist.prefix hl)
  simp only [Steps.frameB, bind_steps]
  split
  · have := hS h₀ l hl; omega
  · simp only [step_steps]; exact le_bound_succ (by omega)

/-- The one-event dooms: the extension by the event, then the predicate. -/
theorem readB_le {post : E → List Ev → Counted Bool} {P : ℕ}
    (hP : ∀ x, PredWithin N Lw P (post x)) (h : N + 2 + P ≤ C) :
    Within N Lw C (Steps.readB post) := by
  intro h₀ l hl
  have hN := hl.1
  simp only [List.length_append] at hN
  unfold Steps.readB
  split
  · rename_i x
    simp only [bind_steps, append_steps, append_val]
    have := hP x (h₀ ++ _) hl
    exact le_bound_succ (by omega)
  · simp only [step_steps]; exact le_bound_succ (by omega)

theorem oneB_le {post : List Ev → Counted Bool} {P : ℕ} (hP : PredWithin N Lw P post)
    (h : N + 2 + P ≤ C) : Within N Lw C (Steps.oneB post) := by
  intro h₀ l hl
  have hN := hl.1
  simp only [List.length_append] at hN
  unfold Steps.oneB
  split
  · simp only [bind_steps, append_steps, append_val]
    have := hP (h₀ ++ _) hl
    exact le_bound_succ (by omega)
  · simp only [step_steps]; exact le_bound_succ (by omega)

theorem sampleB_le {post : E → List Ev → Counted Bool} {P : ℕ}
    (hP : ∀ x, PredWithin N Lw P (post x)) (h : N + 2 + P ≤ C) :
    Within N Lw C (Steps.sampleB post) := by
  intro h₀ l hl
  have hN := hl.1
  simp only [List.length_append] at hN
  unfold Steps.sampleB
  split
  · rename_i x
    simp only [bind_steps, append_steps, append_val]
    have := hP x (h₀ ++ _) hl
    exact le_bound_succ (by omega)
  · simp only [step_steps]; exact le_bound_succ (by omega)

theorem noMoveB_le {p : VerifierProgram α} {post : α → List Ev → Counted Bool} {P : ℕ}
    (hP : ∀ a, PredWithin N Lw P (post a)) (h : 3 * N + 3 + P ≤ C) :
    Within N Lw C (Steps.noMoveB p post) := by
  intro h₀ l hl
  have hN := hl.1
  simp only [List.length_append] at hN
  have := after_steps_le p l
  simp only [Steps.noMoveB, bind_steps]
  split
  · rename_i a _
    simp only [bind_steps, append_steps, append_val]
    have := hP a (h₀ ++ l) hl
    exact le_bound_succ (by omega)
  · simp only [step_steps]; exact le_bound_succ (by omega)

theorem iteD_le (n : ℕ) (c : Prop) [Decidable c] {X : List Ev → List Ev → Counted Bool} {C₁ : ℕ}
    (hX : Within N Lw C₁ X) (h : n + C₁ + 1 ≤ C) : Within N Lw C (Steps.iteD n c X) := by
  intro h₀ l hl
  simp only [Steps.iteD, bind_steps, tick]
  split
  · have := hX h₀ l hl; omega
  · simp only [step_steps]; exact le_bound_succ (by omega)

theorem iteD_le' (n : ℕ) (c : Prop) [Decidable c] {X : List Ev → List Ev → Counted Bool}
    {C₁ : ℕ} (hX : c → Within N Lw C₁ X) (h : n + C₁ + 1 ≤ C) :
    Within N Lw C (Steps.iteD n c X) := by
  intro h₀ l hl
  simp only [Steps.iteD, bind_steps, tick]
  split
  · rename_i hc
    have := hX hc h₀ l hl; omega
  · simp only [step_steps]; exact le_bound_succ (by omega)

theorem iteE_le (n : ℕ) (c : Prop) [Decidable c] {X Y : List Ev → List Ev → Counted Bool}
    {C₁ C₂ : ℕ} (hX : Within N Lw C₁ X) (hY : Within N Lw C₂ Y) (h1 : n + C₁ ≤ C)
    (h2 : n + C₂ ≤ C) : Within N Lw C (Steps.iteE n c X Y) := by
  intro h₀ l hl
  simp only [Steps.iteE, bind_steps, tick]
  split
  · have := hX h₀ l hl; omega
  · have := hY h₀ l hl; omega

theorem iteB_le {c : Counted Bool} {X : List Ev → List Ev → Counted Bool} {B C₁ : ℕ}
    (hc : c.steps ≤ B) (hX : Within N Lw C₁ X) (h : B + C₁ + 1 ≤ C) :
    Within N Lw C (Steps.iteB c X) := by
  intro h₀ l hl
  simp only [Steps.iteB, bind_steps]
  split
  · have := hX h₀ l hl; omega
  · simp only [step_steps]; exact le_bound_succ (by omega)

theorem andThen_steps_le (n : ℕ) (a : Bool) (b : Counted Bool) :
    (Steps.andThen n a b).steps ≤ n + b.steps + 1 := by
  cases a <;> simp [Steps.andThen]

theorem lenTest_le (l : List α) (k : ℕ) : lenTest l k ≤ k + 2 := by
  unfold lenTest; omega

theorem lenTest_le_length (l : List α) (k : ℕ) : lenTest l k ≤ l.length + 1 := by
  unfold lenTest; omega

/-- **Candidates within `Cand` steps, at most `M` of them**, for every word of rows of at most
`Lw` words. -/
def CandsWithin (Lw Cand M : ℕ) {β : Type} (cl : Word → Counted (List β)) : Prop :=
  ∀ W, (∀ v, (W v).length ≤ Lw) → (cl W).steps ≤ Cand ∧ (cl W).val.length ≤ M

theorem firstWord_rows {h : List Ev} {W : Word} (hg : GoodHist N Lw h)
    (hW : LeanVM.Protocol.EndToEnd.Front.firstWord h = some W) : ∀ v, (W v).length ≤ Lw := by
  unfold LeanVM.Protocol.EndToEnd.Front.firstWord at hW
  rcases hc : commits h with _ | ⟨c, cs⟩
  · simp [hc] at hW
  · simp only [hc, List.head?_cons, Option.map_some, Option.some.injEq] at hW
    subst hW
    exact hg.2 c (by rw [hc]; exact List.mem_cons_self)

/-- **The relation asked of each candidate** of the history's first commitment, within `R` steps a
candidate. -/
theorem hdoomB_le {ι : Type} {O : ι → Type} {cl : Word → Counted (List (∀ i, O i))} {Cand M : ℕ}
    (hcl : CandsWithin Lw Cand M cl) {S : Type} (r : S → (∀ i, O i) → Counted Bool) (x : S)
    {R : ℕ} (hr : ∀ o, (r x o).steps ≤ R) :
    PredWithin N Lw (N + Cand + M * (R + 2) + 3) (Steps.hdoomB cl r x) := by
  intro h hg
  have hN := hg.1
  simp only [Steps.hdoomB, bind_steps, Steps.firstWord, priced_steps, priced_val]
  split
  · rename_i W hW
    simp only [bind_steps]
    have := all_steps_le (fun o ↦ notC (r x o)) (R + 1) (cl W).val fun o _ ↦
      (notC_steps_le _).trans (by have := hr o; omega)
    have hc := hcl W (firstWord_rows hg hW)
    have : (cl W).val.length * (R + 1 + 1) ≤ M * (R + 2) := Nat.mul_le_mul_right _ hc.2
    omega
  · simp only [step_steps]; omega

theorem returns_of_after {α : Type} : ∀ (p : VerifierProgram α) (l : List Ev) {a : α},
    p.after l = some (.ret a) → VerifierProgram.Returns p a
  | p, [], a, h => by
    simp only [VerifierProgram.after, Option.some.injEq] at h
    subst h
    exact .ret a
  | p, e :: es, a, h => by
    cases p <;> cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
    all_goals first
      | exact .read _ (returns_of_after _ es h)
      | exact .sample _ (returns_of_after _ es h)
      | exact .query _ _ _ (returns_of_after _ es h)
      | (split at h
         · first
           | exact .grind _ (returns_of_after _ es h)
           | exact .commit _ _ (returns_of_after _ es h)
         · simp at h)

/-- **A sequence whose continuation is bounded at the values the first part returns.** -/
theorem bindB_le_ret {α : Type} {p : VerifierProgram α} {dS : List Ev → List Ev → Counted Bool}
    {dF : α → List Ev → List Ev → Counted Bool} {C₁ C₂ C : ℕ} (hS : Within N Lw C₁ dS)
    (hF : ∀ a l₁, p.after l₁ = some (.ret a) → Within N Lw C₂ (dF a))
    (h1 : C₁ + (3 * N + 4) ≤ C) (h2 : C₂ + (3 * N + 4) ≤ C) :
    Within N Lw C (Steps.bindB p dS dF) := by
  intro h₀ l hl
  have hN := hl.1
  simp only [List.length_append] at hN
  have hw := retSplit_steps_le p l
  simp only [Steps.bindB, bind_steps, retSplit_val]
  rcases hr : p.retSplit l with _ | ⟨a, l₁, l₂⟩
  · dsimp only
    have := hS h₀ l hl
    omega
  · obtain ⟨rfl, ha⟩ := VerifierProgram.retSplit_spec p _ hr
    dsimp only
    simp only [List.length_append] at hN hw ⊢
    simp only [bind_steps, tick]
    split
    · have := hS h₀ l₁ (GoodHist.prefix (l := l₂) (by rw [List.append_assoc]; exact hl))
      have : (l₁.length + 1) * doomK N ≤ (l₁.length + l₂.length + 1) * doomK N :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · simp only [bind_steps, append_steps, append_val]
      have := hF a l₁ ha (h₀ ++ l₁) l₂ (by rw [List.append_assoc]; exact hl)
      have : (l₂.length + 1) * doomK N ≤ (l₁.length + l₂.length + 1) * doomK N :=
        Nat.mul_le_mul_right _ (by omega)
      omega

/-- **A sub-program without moves**, its post bounded at the values it returns. -/
theorem noMoveB_le_ret {α : Type} {p : VerifierProgram α} {post : α → List Ev → Counted Bool}
    {P C : ℕ} (hP : ∀ a l, p.after l = some (.ret a) → PredWithin N Lw P (post a))
    (h : 3 * N + 3 + P ≤ C) : Within N Lw C (Steps.noMoveB p post) := by
  intro h₀ l hl
  have hN := hl.1
  simp only [List.length_append] at hN
  have := after_steps_le p l
  simp only [Steps.noMoveB, bind_steps]
  split
  · rename_i a heq
    simp only [bind_steps, append_steps, append_val]
    have := hP a l (by rw [← after_val]; exact heq) (h₀ ++ l) hl
    exact le_bound_succ (by omega)
  · simp only [step_steps]; exact le_bound_succ (by omega)

end
end Recursion.Steps
