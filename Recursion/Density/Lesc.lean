/-
  Recursion.Density.Lesc

  The escape probability of a group at any return type, its comparisons with leanVM's `esc` and
  along a `bind`, and programs without challenges.
-/

module

public import LeanVM.Protocol.Compile.SpecRules.Bind
public import LeanVM.Protocol.Compile.Prover
public import LeanVM.Protocol.Whir.Sound.Group

/-!
# The escape probability of a group at any return type

leanVM's `esc` is stated for programs returning `Bool`, at which `ret false` escapes nothing. A
sub-program of the verifier returns values of any type, and its returns end a group like a prover
move; `lesc D h p` is the probability over the group's uniform challenges, from history `h` at
node `p`, that the run stops (at a prover move or a return) outside `D`.

* `esc_le_lesc`, `lesc_bind_ret`: the glue to `esc` for a sub-program followed by `ret true`.
* `lesc_le_of_stops`: `lesc` compares as its predicates do at the stops reached by challenges.
* `lesc_bind_le`: inside `q.bind f`, the group of `q` is at most that of `q`, when `f` does not
  start with a challenge where `q` returns after challenges.
* `NoChal`: programs without challenges (prover moves, returns and rejections only).
-/

namespace Recursion.Density

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram

@[expose] public section

variable {α β : Type}

/-- **The escape probability of a group, at any return type**: like leanVM's `esc`, a return ends
the group like a prover move. -/
noncomputable def lesc {α : Type} (D : List Ev → Prop) : List Ev → VerifierProgram α → ENNReal
  | h, .sample k => (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, lesc D (h ++ [Ev.sample c]) (k c)
  | h, .query i ps k => match answer h i ps with
    | some rows => lesc D (h ++ [Ev.query rows]) (k rows)
    | none => 0
  | _, .fail => 0
  | h, _ => by classical exact if D h then 0 else 1

/-! ## Nodes and events of a group -/

/-- The node draws a challenge or opens rows: a group continues through it. -/
def IsChal : VerifierProgram α → Prop
  | .sample _ => True
  | .query _ _ _ => True
  | _ => False

/-- The node ends a group: a prover move or a return. -/
def Stops : VerifierProgram α → Prop
  | .ret _ => True
  | .read _ => True
  | .grind _ _ => True
  | .commit _ _ _ => True
  | _ => False

/-- The events of a group: challenges and openings. -/
def ChalOnly (g : List Ev) : Prop :=
  ∀ e ∈ g, (∃ c, e = Ev.sample c) ∨ ∃ rows, e = Ev.query rows

/-- The events open no column. -/
def NoOpen (g : List Ev) : Prop := ∀ rows, Ev.query rows ∉ g

theorem ChalOnly.cons_sample {g : List Ev} (hg : ChalOnly g) (c : E) :
    ChalOnly (Ev.sample c :: g) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact .inl ⟨c, rfl⟩
  · exact hg e he

theorem ChalOnly.cons_query {g : List Ev} (hg : ChalOnly g) (rows : List (List K)) :
    ChalOnly (Ev.query rows :: g) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact .inr ⟨rows, rfl⟩
  · exact hg e he

theorem chalOnly_nil : ChalOnly [] := fun _ h ↦ absurd h List.not_mem_nil

/-- Challenges that open no column are samples. -/
theorem samples_of_chalOnly {g : List Ev} (hg : ChalOnly g) (hn : NoOpen g) :
    ∀ e ∈ g, ∃ c, e = Ev.sample c := by
  intro e he
  rcases hg e he with h | ⟨rows, rfl⟩
  · exact h
  · exact absurd he (hn rows)

/-- Challenges commit nothing. -/
theorem commits_of_chalOnly : ∀ {g : List Ev}, ChalOnly g → commits g = []
  | [], _ => rfl
  | e :: g, hg => by
    rcases hg e List.mem_cons_self with ⟨c, rfl⟩ | ⟨rows, rfl⟩ <;>
      exact commits_of_chalOnly (g := g) fun e' he' ↦ hg e' (List.mem_cons_of_mem _ he')

/-- A nonempty run of challenges does not end with a prover move. -/
theorem not_endsMove_append {l g : List Ev} (hg : ChalOnly g) (hne : g ≠ []) :
    ¬ EndsMove (l ++ g) := by
  rw [endsMove_append hne]
  obtain ⟨g', e, rfl⟩ := List.eq_nil_or_concat g |>.resolve_left hne
  have he := hg e (by simp)
  unfold EndsMove
  rw [List.concat_eq_append, List.getLast?_append_of_ne_nil _ (by simp)]
  rcases he with ⟨c, rfl⟩ | ⟨rows, rfl⟩ <;> simp

/-! ## Unfolding `lesc` -/

section Unfold

variable {D : List Ev → Prop} {h : List Ev}

open Classical in
theorem lesc_ret (a : α) : lesc D h (.ret a) = if D h then 0 else 1 := rfl

open Classical in
theorem lesc_read (k : E → VerifierProgram α) : lesc D h (.read k) = if D h then 0 else 1 := rfl

open Classical in
theorem lesc_grind (b : ℕ) (k : VerifierProgram α) :
    lesc D h (.grind b k) = if D h then 0 else 1 := rfl

open Classical in
theorem lesc_commit (ht w : ℕ) (k : VerifierProgram α) :
    lesc D h (.commit ht w k) = if D h then 0 else 1 := rfl

theorem lesc_fail : lesc D h (.fail : VerifierProgram α) = 0 := rfl

theorem lesc_sample (k : E → VerifierProgram α) :
    lesc D h (.sample k) =
      (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, lesc D (h ++ [Ev.sample c]) (k c) := rfl

theorem lesc_query {i : ℕ} {ps : List ℕ} {rows : List (List K)}
    (k : List (List K) → VerifierProgram α)
    (hA : answer h i ps = some rows) :
    lesc D h (.query i ps k) = lesc D (h ++ [Ev.query rows]) (k rows) := by
  simp [lesc, hA]

theorem lesc_query_none {i : ℕ} {ps : List ℕ} (k : List (List K) → VerifierProgram α)
    (hA : answer h i ps = none) : lesc D h (.query i ps k) = 0 := by
  simp [lesc, hA]

open Classical in
/-- At a stop, `lesc` reads the predicate. -/
theorem lesc_stop {r : VerifierProgram α} (hr : Stops r) : lesc D h r = if D h then 0 else 1 := by
  cases r <;> first | rfl | exact absurd hr id

open Classical in
/-- At a node without a challenge, `lesc` is at most the indicator of the predicate's failure. -/
theorem lesc_le_of_not_isChal {r : VerifierProgram α} (hr : ¬ IsChal r) :
    lesc D h r ≤ if D h then 0 else 1 := by
  cases r with
  | fail => exact zero_le
  | sample k => exact absurd trivial hr
  | query i ps k => exact absurd trivial hr
  | _ => exact le_rfl

end Unfold

open Classical in
theorem ite_le_ite_of_imp {P P' : Prop} (h : ¬ P → ¬ P') :
    (if P then (0 : ENNReal) else 1) ≤ if P' then 0 else 1 := by
  by_cases hP : P
  · simp [hP]
  · simp [hP, h hP]

/-! ## Comparisons -/

/-- **`lesc` compares as its predicates at the stops**: if every stop reached from `h` by challenges
outside `D` is outside `D'`, the escape for `D` is at most that for `D'`. -/
theorem lesc_le_of_stops {D D' : List Ev → Prop} :
    ∀ (p : VerifierProgram α) (h : List Ev),
      (∀ g r, ChalOnly g → p.after g = some r → Stops r → ¬ D (h ++ g) → ¬ D' (h ++ g)) →
      lesc D h p ≤ lesc D' h p
  | .ret a, h, H => by
    rw [lesc_ret, lesc_ret]
    exact ite_le_ite_of_imp fun hD ↦ by
      simpa using H [] _ chalOnly_nil rfl trivial (by simpa using hD)
  | .read k, h, H => by
    rw [lesc_read, lesc_read]
    exact ite_le_ite_of_imp fun hD ↦ by
      simpa using H [] _ chalOnly_nil rfl trivial (by simpa using hD)
  | .grind b k, h, H => by
    rw [lesc_grind, lesc_grind]
    exact ite_le_ite_of_imp fun hD ↦ by
      simpa using H [] _ chalOnly_nil rfl trivial (by simpa using hD)
  | .commit ht w k, h, H => by
    rw [lesc_commit, lesc_commit]
    exact ite_le_ite_of_imp fun hD ↦ by
      simpa using H [] _ chalOnly_nil rfl trivial (by simpa using hD)
  | .fail, _, _ => le_rfl
  | .sample k, h, H => by
    rw [lesc_sample, lesc_sample]
    gcongr with c
    refine lesc_le_of_stops (k c) _ fun g r hg ha hs hD ↦ ?_
    have := H (Ev.sample c :: g) r (hg.cons_sample c) ha hs (by simpa using hD)
    simpa using this
  | .query i ps k, h, H => by
    rcases hA : answer h i ps with _ | rows
    · rw [lesc_query_none k hA, lesc_query_none k hA]
    · rw [lesc_query k hA, lesc_query k hA]
      refine lesc_le_of_stops (k rows) _ fun g r hg ha hs hD ↦ ?_
      have := H (Ev.query rows :: g) r (hg.cons_query rows) ha hs (by simpa using hD)
      simpa using this

/-- `lesc` is antitone in the predicate. -/
theorem lesc_anti {D D' : List Ev → Prop} (H : ∀ h, D' h → D h) (p : VerifierProgram α)
    (h : List Ev) : lesc D h p ≤ lesc D' h p :=
  lesc_le_of_stops p h fun _ _ _ _ _ hD hD' ↦ hD (H _ hD')

/-- **The group of `q` inside `q.bind f`**: when `f` does not start with a challenge where `q`
returns after challenges, the escape of the group of `q.bind f` is at most that of `q`, for
predicates that compare at the stops of `q`. -/
theorem lesc_bind_le {D D' : List Ev → Prop} (f : α → VerifierProgram β) :
    ∀ (q : VerifierProgram α) (h : List Ev),
      (∀ g a, ChalOnly g → q.after g = some (.ret a) → ¬ IsChal (f a)) →
      (∀ g r, ChalOnly g → q.after g = some r → Stops r → ¬ D (h ++ g) → ¬ D' (h ++ g)) →
      lesc D h (q.bind f) ≤ lesc D' h q
  | .ret a, h, hf, H => by
    rw [ret_bind, lesc_ret]
    refine (lesc_le_of_not_isChal (hf [] a chalOnly_nil rfl)).trans
      (ite_le_ite_of_imp fun hD ↦ ?_)
    simpa using H [] _ chalOnly_nil rfl trivial (by simpa using hD)
  | .fail, _, _, _ => le_rfl
  | .read k, h, _, H => by
    show lesc D h (.read _) ≤ _
    rw [lesc_read, lesc_read]
    exact ite_le_ite_of_imp fun hD ↦ by
      simpa using H [] _ chalOnly_nil rfl trivial (by simpa using hD)
  | .grind b k, h, _, H => by
    show lesc D h (.grind _ _) ≤ _
    rw [lesc_grind, lesc_grind]
    exact ite_le_ite_of_imp fun hD ↦ by
      simpa using H [] _ chalOnly_nil rfl trivial (by simpa using hD)
  | .commit ht w k, h, _, H => by
    show lesc D h (.commit _ _ _) ≤ _
    rw [lesc_commit, lesc_commit]
    exact ite_le_ite_of_imp fun hD ↦ by
      simpa using H [] _ chalOnly_nil rfl trivial (by simpa using hD)
  | .sample k, h, hf, H => by
    show lesc D h (.sample _) ≤ _
    rw [lesc_sample, lesc_sample]
    gcongr with c
    refine lesc_bind_le f (k c) _ (fun g a hg ha ↦ hf (Ev.sample c :: g) a (hg.cons_sample c) ha)
      fun g r hg ha hs hD ↦ ?_
    have := H (Ev.sample c :: g) r (hg.cons_sample c) ha hs (by simpa using hD)
    simpa using this
  | .query i ps k, h, hf, H => by
    show lesc D h (.query _ _ _) ≤ _
    rcases hA : answer h i ps with _ | rows
    · rw [lesc_query_none _ hA, lesc_query_none k hA]
    · rw [lesc_query _ hA, lesc_query k hA]
      refine lesc_bind_le f (k rows) _
        (fun g a hg ha ↦ hf (Ev.query rows :: g) a (hg.cons_query rows) ha)
        fun g r hg ha hs hD ↦ ?_
      have := H (Ev.query rows :: g) r (hg.cons_query rows) ha hs (by simpa using hD)
      simpa using this

/-! ## The glue to `esc` -/

/-- leanVM's `esc` is at most `lesc`: they differ only at `ret false`, which `esc` does not
count. -/
theorem esc_le_lesc (D : List Ev → Prop) (h : List Ev) (p : VerifierProgram Bool) :
    esc D h p ≤ lesc D h p := by
  induction p generalizing h with
  | ret b => cases b <;> simp [esc, lesc]
  | fail => simp [esc, lesc]
  | read k _ => simp [esc, lesc]
  | grind b k _ => simp [esc, lesc]
  | commit ht w k _ => simp [esc, lesc]
  | sample k ih =>
    simp only [esc, lesc]
    gcongr with c
    exact ih c _
  | query i ps k ih =>
    rcases hA : answer h i ps with _ | rows
    · rw [lesc_query_none k hA]
      simp [esc, hA]
    · rw [lesc_query k hA]
      simpa [esc, hA] using ih rows (h ++ [Ev.query rows])

/-- A sub-program followed by `ret true` has the escape of the sub-program. -/
theorem lesc_bind_ret {α} (D : List Ev → Prop) (h : List Ev) (q : VerifierProgram α) :
    lesc D h (q.bind fun _ ↦ .ret true) = lesc D h q := by
  induction q generalizing h with
  | ret a => rfl
  | fail => rfl
  | read k _ => rfl
  | grind b k _ => rfl
  | commit ht w k _ => rfl
  | sample k ih =>
    show lesc D h (.sample _) = _
    rw [lesc_sample, lesc_sample]
    simp only [ih]
  | query i ps k ih =>
    show lesc D h (.query _ _ _) = _
    rcases hA : answer h i ps with _ | rows
    · rw [lesc_query_none _ hA, lesc_query_none k hA]
    · rw [lesc_query _ hA, lesc_query k hA, ih]

/-! ## Programs without challenges -/

/-- Every node of the program is a prover move, a return or a rejection. -/
inductive NoChal : VerifierProgram α → Prop where
  | ret (a : α) : NoChal (.ret a)
  | fail : NoChal .fail
  | read {k : E → VerifierProgram α} : (∀ x, NoChal (k x)) → NoChal (.read k)
  | grind {b : ℕ} {k : VerifierProgram α} : NoChal k → NoChal (.grind b k)
  | commit {ht w : ℕ} {k : VerifierProgram α} : NoChal k → NoChal (.commit ht w k)

theorem NoChal.not_isChal {q : VerifierProgram α} (hq : NoChal q) : ¬ IsChal q := by
  cases hq <;> exact id

theorem NoChal.after {p q : VerifierProgram α} (hp : NoChal p) :
    ∀ {l : List Ev}, p.after l = some q → NoChal q := by
  intro l
  induction l generalizing p with
  | nil => intro h; simp only [VerifierProgram.after, Option.some.injEq] at h; exact h ▸ hp
  | cons e l ih =>
    intro h
    cases hp with
    | ret a => cases e <;> simp [VerifierProgram.after] at h
    | fail => cases e <;> simp [VerifierProgram.after] at h
    | read hk =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      exact ih (hk _) h
    | grind hk =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      split at h
      · exact ih hk h
      · simp at h
    | commit hk =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      split at h
      · exact ih hk h
      · simp at h

theorem NoChal.bind {p : VerifierProgram α} {f : α → VerifierProgram β} (hp : NoChal p)
    (hf : ∀ a, NoChal (f a)) : NoChal (p.bind f) := by
  induction hp with
  | ret a => exact hf a
  | fail => exact .fail
  | read _ ih => exact .read ih
  | grind _ ih => exact .grind ih
  | commit _ ih => exact .commit ih

theorem noChal_readScalar : NoChal readScalar := .read fun x ↦ .ret x

theorem noChal_readScalars : ∀ n, NoChal (readScalars n)
  | 0 => .ret []
  | n + 1 => noChal_readScalar.bind fun _ ↦ (noChal_readScalars n).bind fun _ ↦ .ret _

theorem noChal_sumcheckRoundPoly (count : ℕ) (σ : E) : NoChal (sumcheckRoundPoly count σ none) :=
  noChal_readScalar.bind fun _ ↦ (noChal_readScalars _).bind fun _ ↦ .ret _

theorem noChal_grindProofOfWork (b : ℕ) : NoChal (grindProofOfWork b) := by
  unfold grindProofOfWork
  split
  · exact .ret ()
  · exact .grind (.ret ())

theorem noChal_readCommitment (ht w : ℕ) : NoChal (readCommitment ht w) := .commit (.ret ())

theorem noChal_require (c : Prop) [Decidable c] : NoChal (VerifierProgram.require c) := by
  unfold VerifierProgram.require
  split
  · exact .ret ()
  · exact .fail

/-! ## Runs of challenges -/

/-- A move-free program is reached by challenges only. -/
theorem chalOnly_of_noMoves {p q : VerifierProgram α} (hp : LeanVM.Protocol.Whir.Sound.NoMoves p) :
    ∀ {l : List Ev}, p.after l = some q → ChalOnly l := by
  intro l
  induction l generalizing p with
  | nil => exact fun _ ↦ chalOnly_nil
  | cons e l ih =>
    intro h
    cases hp with
    | ret a => cases e <;> simp [VerifierProgram.after] at h
    | fail => cases e <;> simp [VerifierProgram.after] at h
    | sample hk =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      exact (ih (hk _) h).cons_sample _
    | query hk =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      exact (ih (hk _) h).cons_query _

end
end Recursion.Density
