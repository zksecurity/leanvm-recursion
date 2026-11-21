/-
  Recursion.Salted.Proof.Point

  The point of a history at which a level's query group starts, read off the history itself, and
  where the program is there.
-/

module

public import Recursion.Extractor.LargerQ
public import Recursion.Density.Rules

/-!
# The start of a query group, read off a prefix

A history `h` of the verifier's program is at the start of the query group of level `k` when, read
as the opening's front, its first round polynomial and the levels before `k`, it ends exactly
after level `k`'s proof of work (`queryPoint`). The walk (`walkToQuery`) follows `walkOpening`
with the same sub-programs, and stops at the first level whose moves up to the proof of work
(`preMid`, `preFin`) consume the rest of the history.

* `queryPoint_after`: at such a point the program is the level's query group (`queryFrag`)
  followed by a node that is a prover move.
* `queryPoint_grind`: such a point ends with the proof of work of `Whir.queryGrindingBits` bits.
* `queryPoint_of_openingRun`: along a history whose opening has values `o`, the prefix up to level
  `i`'s proof of work is such a point, with `o`'s values at level `i`, and the query group's run
  that follows in the history returns `o`'s positions, `λ` and rows of level `i`.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open VerifierProgram

@[expose] public section

/-! ## A level up to its proof of work -/

/-- **A level with a next commitment, after its fold rounds, up to its proof of work**: the next
commitment, the out-of-domain point, the answer and its intro polynomial, then the proof of work. -/
def preMid (μ : ℕ) (next : Whir.Level) (r : WhirStateT × List E) :
    VerifierProgram (List E × E × List E) :=
  ((readCommitment (μ - r.1.folds.length - next.fold + next.logInvRate)
      (3 * 2 ^ next.fold)).bind fun _ ↦
    (sampleChallenges (μ - r.1.folds.length)).bind fun z ↦ readScalar.bind fun y ↦
    (sumcheckRoundPoly 3 y none).bind fun hy ↦ .ret (z, y, hy)).bind fun v ↦
  (grindProofOfWork Whir.queryGrindingBits).bind fun _ ↦ .ret v

/-- **The last level, after its fold rounds, up to its proof of work**: the residual, then the
proof of work. -/
def preFin (μ : ℕ) (r : WhirStateT × List E) : VerifierProgram (List E) :=
  (readScalars (2 ^ (μ - r.1.folds.length))).bind fun res ↦
  (grindProofOfWork Whir.queryGrindingBits).bind fun _ ↦ .ret res

section Level

variable {μ ℓ₀ : ℕ} {w : List E → E} {i : ℕ} {level next : Whir.Level} {rest : List Whir.Level}

theorem midStep_pre (r : WhirStateT × List E) :
    midStep μ i level next r = (preMid μ next r).bind fun v ↦
      (queryFrag (μ - r.1.folds.length + level.logInvRate) level.queries i).bind fun g ↦
      (sumcheckRoundPoly 3 (enfOf i r.2 g.1 g.2.1 g.2.2) none).bind fun hq ↦
        .ret ⟨v.1, v.2.1, v.2.2, g.1, g.2.1, g.2.2, hq⟩ := by
  rw [midStep_eq]
  unfold preMid
  simp only [VerifierProgram.bind_assoc, VerifierProgram.ret_bind]

theorem midTail_pre (r : WhirStateT × List E) :
    midTail μ ℓ₀ w i level next rest r = (preMid μ next r).bind fun v ↦
      (queryFrag (μ - r.1.folds.length + level.logInvRate) level.queries i).bind fun g ↦
        midFinish μ ℓ₀ w i next rest r v.1 v.2.1 v.2.2 g.1 g.2.1 g.2.2 := by
  unfold midTail preMid
  simp only [VerifierProgram.bind_assoc, VerifierProgram.ret_bind]
  congr 1; funext _; congr 1; funext _; congr 1; funext _; congr 1; funext _; congr 1; funext _
  exact (query_bind i _ _ _).trans rfl

theorem finStep_pre (r : WhirStateT × List E) :
    finStep μ i level r = (preFin μ r).bind fun res ↦
      (queryFrag (μ - r.1.folds.length + level.logInvRate) level.queries i).bind fun g ↦
        .ret ⟨res, g.1, g.2.1, g.2.2⟩ := by
  rw [finStep_eq]
  unfold preFin
  simp only [VerifierProgram.bind_assoc, VerifierProgram.ret_bind]

theorem finTail_pre (r : WhirStateT × List E) :
    finTail μ ℓ₀ w i level r = (preFin μ r).bind fun res ↦
      (queryFrag (μ - r.1.folds.length + level.logInvRate) level.queries i).bind fun g ↦
        finFinish μ ℓ₀ w i r res g.1 g.2.1 g.2.2 := by
  rw [finTail_eq, finStep_pre]
  simp only [VerifierProgram.bind_assoc, VerifierProgram.ret_bind]

end Level

/-! ## The walk to a query group -/

/-- **What a history holds at the start of a level's query group**: for a level with a next
commitment, the next level, the out-of-domain point, the answer and its intro polynomial; for the
last level, the residual. -/
inductive QueryPre where
  /-- A level with a next commitment. -/
  | mid (next : Whir.Level) (z : List E) (y : E) (hy : List E)
  /-- The last level. -/
  | fin (residual : List E)

/-- **A level at the start of its query group**: its index, the level, the state and fold
challenges after its fold rounds, and what it read after them. -/
structure LevelPoint where
  /-- The level's index. -/
  k : ℕ
  /-- The level. -/
  level : Whir.Level
  /-- The state and fold challenges after the fold rounds. -/
  r : WhirStateT × List E
  /-- What the level read after its fold rounds, up to its proof of work. -/
  pre : QueryPre

/-- **The walk of the levels to the start of a query group**, from level `i` at the state `s`: the
first level whose moves up to its proof of work consume the rest of the history, the levels before
it walked as `walkOpening` walks them. -/
def walkToQuery (μ : ℕ) : ℕ → List Whir.Level → WhirStateT → List Ev → Option LevelPoint
  | _, [], _, _ => none
  | i, [level], s, l =>
    match (foldRoundsT level.fold s []).retSplit l with
    | some (r, _, l₂) =>
      match (preFin μ r).retSplit l₂ with
      | some (res, _, rest) => if rest = [] then some ⟨i, level, r, .fin res⟩ else none
      | none => none
    | none => none
  | i, level :: next :: more, s, l =>
    match (foldRoundsT level.fold s []).retSplit l with
    | some (r, _, l₂) =>
      match (preMid μ next r).retSplit l₂ with
      | some (v, _, rest) =>
        if rest = [] then some ⟨i, level, r, .mid next v.1 v.2.1 v.2.2⟩
        else
          match (midStep μ i level next r).retSplit l₂ with
          | some (m, _, l₃) =>
            walkToQuery μ (i + 1) (next :: more)
              (glueMid μ i r m.z m.y m.hy m.qs m.lam m.rows m.hq) l₃
          | none => none
      | none => none
    | none => none

/-- **The start of a query group in a history**: the announced layout and rate, the claims the
opening batches, the batching challenge, the announced shape's levels, and the level at the start
of its query group. -/
structure QueryPoint where
  /-- The announced layout. -/
  layout : Layout
  /-- The announced rate exponent. -/
  rate : ℕ
  /-- The claims the stacked opening batches. -/
  claims : List StackClaim
  /-- The batching challenge. -/
  batching : E
  /-- The levels of the announced shape. -/
  levels : List Whir.Level
  /-- The level at the start of its query group. -/
  pt : LevelPoint

/-- The depth of the query group's positions. -/
def QueryPoint.depth (q : QueryPoint) : ℕ :=
  q.layout.stackLog - q.pt.r.1.folds.length + q.pt.level.logInvRate

/-- **The query group** of the level. -/
def QueryPoint.frag (q : QueryPoint) : VerifierProgram (List ℕ × E × List (List K)) :=
  queryFrag q.depth q.pt.level.queries q.pt.k

variable (prog : LeanIsaProgram) (input : PublicInput)

/-- **The start of a query group read off the history `h`**: where the verifier's run on `h` has
batched its claims, the announced shape's levels walked from the opening's first round polynomial
to a level whose moves up to its proof of work end the history. -/
def queryPoint (h : List Ev) : Option QueryPoint :=
  match (openingFront (bytecodeWords prog) (publicInputPhase · (publicInputDigest input))).retSplit h with
  | some (((layout, R), claims, ρ), _, l) =>
    match Whir.ladder layout.stackLog R with
    | some levels =>
      match (sumcheckRoundPoly 3 (Doom.batchedT claims ρ) none).retSplit l with
      | some (quad, _, l') =>
        (walkToQuery layout.stackLog 0 levels ⟨Doom.batchedT claims ρ, quad, [], []⟩ l').map
          fun p ↦ ⟨layout, R, claims, ρ, levels, p⟩
      | none => none
    | none => none
  | none => none

/-! ## The program at the start of a query group -/

section Walk

variable {μ ℓ₀ : ℕ} {w : List E → E}

/-- **At the end of the walk the levels' program is the query group, then a prover move.** -/
theorem walkToQuery_after :
    ∀ (levels : List Whir.Level) (i : ℕ) (s : WhirStateT) (l : List Ev) (p : LevelPoint),
      walkToQuery μ i levels s l = some p →
      ∃ cont : List ℕ × E × List (List K) → VerifierProgram Unit,
        (whirLevelsT μ ℓ₀ w i levels s).after l =
          some ((queryFrag (μ - p.r.1.folds.length + p.level.logInvRate) p.level.queries
            p.k).bind cont) ∧ ∀ g, MoveNode (cont g)
  | [], _, _, _, _, h => by simp [walkToQuery] at h
  | [level], i, s, l, p, h => by
    simp only [walkToQuery] at h
    rcases hf : (foldRoundsT level.fold s []).retSplit l with _ | ⟨r, c₁, l₂⟩
    · simp [hf] at h
    simp only [hf] at h
    rcases hp : (preFin μ r).retSplit l₂ with _ | ⟨res, c₂, rest⟩
    · simp [hp] at h
    simp only [hp] at h
    by_cases hr : rest = []
    · subst hr
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      obtain ⟨rfl, hf'⟩ := retSplit_eq_some_iff.1 hf
      obtain ⟨rfl, hp'⟩ := retSplit_eq_some_iff.1 hp
      refine ⟨fun g ↦ finFinish μ ℓ₀ w i r res g.1 g.2.1 g.2.2, ?_, fun g ↦ ?_⟩
      · rw [whirLevels_fin, finProg, after_bind_append _ hf', finTail_pre, List.append_nil,
          ← List.append_nil c₂, after_bind_append _ hp', after_nil]
      · exact moveNode_sumcheckRoundPoly_bind _ _
    · simp [hr] at h
  | level :: next :: more, i, s, l, p, h => by
    simp only [walkToQuery] at h
    rcases hf : (foldRoundsT level.fold s []).retSplit l with _ | ⟨r, c₁, l₂⟩
    · simp [hf] at h
    simp only [hf] at h
    rcases hp : (preMid μ next r).retSplit l₂ with _ | ⟨v, c₂, rest⟩
    · simp [hp] at h
    simp only [hp] at h
    obtain ⟨rfl, hf'⟩ := retSplit_eq_some_iff.1 hf
    by_cases hr : rest = []
    · subst hr
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      obtain ⟨rfl, hp'⟩ := retSplit_eq_some_iff.1 hp
      refine ⟨fun g ↦ midFinish μ ℓ₀ w i next more r v.1 v.2.1 v.2.2 g.1 g.2.1 g.2.2, ?_,
        fun g ↦ ?_⟩
      · rw [whirLevels_mid, midProg, after_bind_append _ hf', midTail_pre, List.append_nil,
          ← List.append_nil c₂, after_bind_append _ hp', after_nil]
      · exact moveNode_sumcheckRoundPoly_bind _ _
    · simp only [hr, ↓reduceIte] at h
      rcases hm : (midStep μ i level next r).retSplit l₂ with _ | ⟨m, c₃, l₃⟩
      · simp [hm] at h
      simp only [hm] at h
      obtain ⟨cont, hc, hmove⟩ := walkToQuery_after (next :: more) (i + 1) _ l₃ p h
      obtain ⟨he, hm'⟩ := retSplit_eq_some_iff.1 hm
      refine ⟨cont, ?_, hmove⟩
      rw [whirLevels_mid, midProg, he, after_bind_append _ hf', midTail_eq,
        after_bind_append _ hm', hc]

end Walk

/-- A run of a program followed by the proof of work and a return ends with the proof of work. -/
theorem after_grind_ret {α β : Type} {X : VerifierProgram α} {F : α → β} {c : List Ev} {b : β}
    (h : (X.bind fun v ↦ (grindProofOfWork Whir.queryGrindingBits).bind fun _ ↦ .ret (F v)).after
      c = some (.ret b)) :
    ∃ c', c = c' ++ [Ev.grind Whir.queryGrindingBits] := by
  obtain ⟨_, l₁, n₁, rfl, -, h2⟩ := after_bind_eq_ret _ _ _ h
  have hb : Whir.queryGrindingBits ≠ 0 := by decide
  simp only [grindProofOfWork, hb, ↓reduceIte, VerifierProgram.bind] at h2
  rcases n₁ with _ | ⟨e, es⟩
  · simp [VerifierProgram.after] at h2
  · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h2
    rename_i b'
    split at h2
    · subst b'
      rcases es with _ | ⟨e', es'⟩
      · exact ⟨l₁, rfl⟩
      · simp [VerifierProgram.after] at h2
    · simp at h2

section Walk

variable {μ : ℕ}

/-- **The walk ends with the proof of work.** -/
theorem walkToQuery_grind :
    ∀ (levels : List Whir.Level) (i : ℕ) (s : WhirStateT) (l : List Ev) (p : LevelPoint),
      walkToQuery μ i levels s l = some p → ∃ c, l = c ++ [Ev.grind Whir.queryGrindingBits]
  | [], _, _, _, _, h => by simp [walkToQuery] at h
  | [level], i, s, l, p, h => by
    simp only [walkToQuery] at h
    rcases hf : (foldRoundsT level.fold s []).retSplit l with _ | ⟨r, c₁, l₂⟩
    · simp [hf] at h
    simp only [hf] at h
    rcases hp : (preFin μ r).retSplit l₂ with _ | ⟨res, c₂, rest⟩
    · simp [hp] at h
    simp only [hp] at h
    by_cases hr : rest = []
    · subst hr
      obtain ⟨rfl, -⟩ := retSplit_eq_some_iff.1 hf
      obtain ⟨rfl, hp'⟩ := retSplit_eq_some_iff.1 hp
      obtain ⟨c', rfl⟩ := after_grind_ret (F := id) hp'
      exact ⟨c₁ ++ c', by simp⟩
    · simp [hr] at h
  | level :: next :: more, i, s, l, p, h => by
    simp only [walkToQuery] at h
    rcases hf : (foldRoundsT level.fold s []).retSplit l with _ | ⟨r, c₁, l₂⟩
    · simp [hf] at h
    simp only [hf] at h
    rcases hp : (preMid μ next r).retSplit l₂ with _ | ⟨v, c₂, rest⟩
    · simp [hp] at h
    simp only [hp] at h
    obtain ⟨rfl, -⟩ := retSplit_eq_some_iff.1 hf
    by_cases hr : rest = []
    · subst hr
      obtain ⟨rfl, hp'⟩ := retSplit_eq_some_iff.1 hp
      obtain ⟨c', rfl⟩ := after_grind_ret (F := id) hp'
      exact ⟨c₁ ++ c', by simp⟩
    · simp only [hr, ↓reduceIte] at h
      rcases hm : (midStep μ i level next r).retSplit l₂ with _ | ⟨m, c₃, l₃⟩
      · simp [hm] at h
      simp only [hm] at h
      obtain ⟨c, hc⟩ := walkToQuery_grind (next :: more) (i + 1) _ l₃ p h
      obtain ⟨he, -⟩ := retSplit_eq_some_iff.1 hm
      exact ⟨c₁ ++ c₃ ++ c, by rw [he, hc]; simp⟩

/-- **The walk's level is the announced shape's**: its index past the start, with the next level of
a level with a next commitment, and the last level's index the last. -/
theorem walkToQuery_level :
    ∀ (levels : List Whir.Level) (i : ℕ) (s : WhirStateT) (l : List Ev) (p : LevelPoint),
      walkToQuery μ i levels s l = some p →
      i ≤ p.k ∧ levels[p.k - i]? = some p.level ∧
        (∀ next z y hy, p.pre = .mid next z y hy → levels[p.k - i + 1]? = some next) ∧
        (∀ res, p.pre = .fin res → levels.length = p.k - i + 1)
  | [], _, _, _, _, h => by simp [walkToQuery] at h
  | [level], i, s, l, p, h => by
    simp only [walkToQuery] at h
    rcases hf : (foldRoundsT level.fold s []).retSplit l with _ | ⟨r, c₁, l₂⟩
    · simp [hf] at h
    simp only [hf] at h
    rcases hp : (preFin μ r).retSplit l₂ with _ | ⟨res, c₂, rest⟩
    · simp [hp] at h
    simp only [hp] at h
    by_cases hr : rest = []
    · subst hr
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨le_rfl, by simp, fun _ _ _ _ h ↦ QueryPre.noConfusion h, fun _ _ ↦ by simp⟩
    · simp [hr] at h
  | level :: next :: more, i, s, l, p, h => by
    simp only [walkToQuery] at h
    rcases hf : (foldRoundsT level.fold s []).retSplit l with _ | ⟨r, c₁, l₂⟩
    · simp [hf] at h
    simp only [hf] at h
    rcases hp : (preMid μ next r).retSplit l₂ with _ | ⟨v, c₂, rest⟩
    · simp [hp] at h
    simp only [hp] at h
    by_cases hr : rest = []
    · subst hr
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨le_rfl, by simp, fun next' _ _ _ h ↦ ?_, fun _ h ↦ QueryPre.noConfusion h⟩
      injection h with h1
      subst h1
      simp
    · simp only [hr, ↓reduceIte] at h
      rcases hm : (midStep μ i level next r).retSplit l₂ with _ | ⟨m, c₃, l₃⟩
      · simp [hm] at h
      simp only [hm] at h
      obtain ⟨hk, h1, h2, h3⟩ := walkToQuery_level (next :: more) (i + 1) _ l₃ p h
      have e : p.k - i = p.k - (i + 1) + 1 := by omega
      refine ⟨by omega, ?_, fun next' z y hy hpre ↦ ?_, fun res hpre ↦ ?_⟩
      · rw [e, List.getElem?_cons_succ]; exact h1
      · rw [e, List.getElem?_cons_succ]; exact h2 next' z y hy hpre
      · rw [List.length_cons, h3 res hpre]; omega

/-- **The walk reaches every level of an opening's walk**: along a history whose levels
`walkOpening` walks, the prefix up to the proof of work of the `j`-th level from the start is a
start of a query group with that level's values, and the history goes on with a run of the query
group that returns the level's positions, `λ` and rows. -/
theorem walkToQuery_of_walkOpening :
    ∀ (levels : List Whir.Level) (i : ℕ) (s : WhirStateT) (l : List Ev)
      (ms : List ((WhirStateT × List E) × MidValues)) (f : (WhirStateT × List E) × FinValues)
      (j : ℕ), walkOpening μ i levels s l = some (ms, f) → j ≤ ms.length →
      ∃ pre e g p, walkToQuery μ i levels s pre = some p ∧ pre ++ e <+: l ∧ p.k = i + j ∧
        (queryFrag (μ - p.r.1.folds.length + p.level.logInvRate) p.level.queries p.k).after e =
          some (.ret g) ∧
        (∀ x, ms[j]? = some x → ∃ next, p.pre = .mid next x.2.z x.2.y x.2.hy ∧ p.r = x.1 ∧
          g = (x.2.qs, x.2.lam, x.2.rows)) ∧
        (j = ms.length → p.pre = .fin f.2.residual ∧ p.r = f.1 ∧
          g = (f.2.qs, f.2.lam, f.2.rows))
  | [], _, _, _, _, _, _, h, _ => by simp [walkOpening] at h
  | [level], i, s, l, ms, f, j, h, hj => by
    simp only [walkOpening] at h
    rcases hf : (foldRoundsT level.fold s []).retSplit l with _ | ⟨r, c₁, l₂⟩
    · simp [hf] at h
    simp only [hf] at h
    rcases hs : (finStep μ i level r).retSplit l₂ with _ | ⟨fv, c₂, l₃⟩
    · simp [hs] at h
    simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain rfl : j = 0 := by simpa using hj
    rw [finStep_pre] at hs
    obtain ⟨res, c₂a, n₁, hpf, hrest, rfl⟩ := retSplit_bind_eq_some hs
    obtain ⟨g, e, n₂, hfr, hret, rfl⟩ := retSplit_bind_eq_some hrest
    obtain ⟨-, hret⟩ := retSplit_eq_some_iff.1 hret
    obtain ⟨rfl, rfl⟩ := ret_after_ret hret
    obtain ⟨rfl, hf'⟩ := retSplit_eq_some_iff.1 hf
    obtain ⟨hl₂, hpf'⟩ := retSplit_eq_some_iff.1 hpf
    obtain ⟨-, hfr'⟩ := retSplit_eq_some_iff.1 hfr
    refine ⟨c₁ ++ c₂a, e, g, ⟨i, level, r, .fin res⟩, ?_, ?_, by simp, hfr', fun x hx ↦ by simp at hx,
      fun _ ↦ ⟨rfl, rfl, rfl⟩⟩
    · have hpf2 : (preFin μ r).retSplit c₂a = some (res, c₂a, []) := by
        simpa using retSplit_of_after _ _ [] hpf'
      simp only [walkToQuery, retSplit_of_after _ _ _ hf', hpf2, ↓reduceIte]
    · rw [hl₂]; exact ⟨l₃, by simp⟩
  | level :: next :: more, i, s, l, ms, f, j, h, hj => by
    simp only [walkOpening] at h
    rcases hf : (foldRoundsT level.fold s []).retSplit l with _ | ⟨r, c₁, l₂⟩
    · simp [hf] at h
    simp only [hf] at h
    rcases hs : (midStep μ i level next r).retSplit l₂ with _ | ⟨m, c₂, l₃⟩
    · simp [hs] at h
    simp only [hs, Option.map_eq_some_iff] at h
    obtain ⟨⟨ms', f'⟩, hw, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨rfl, hf'⟩ := retSplit_eq_some_iff.1 hf
    obtain ⟨hl₂, hs'⟩ := retSplit_eq_some_iff.1 hs
    have hs'' := hs'
    rw [midStep_pre] at hs''
    obtain ⟨v, c₂a, n₁, rfl, hpm', hrest⟩ := after_bind_eq_ret _ _ _ hs''
    obtain ⟨g, e, n₂, rfl, hfr', hret⟩ := after_bind_eq_ret _ _ _ hrest
    rcases j with _ | j
    · obtain ⟨hq, eq, n₃, rfl, -, hret'⟩ := after_bind_eq_ret _ _ _ hret
      obtain ⟨rfl, rfl⟩ := ret_after_ret hret'
      refine ⟨c₁ ++ c₂a, e, g, ⟨i, level, r, .mid next v.1 v.2.1 v.2.2⟩, ?_, ?_, by simp, hfr',
        fun x hx ↦ ?_, fun h ↦ by simp at h⟩
      · have hpm2 : (preMid μ next r).retSplit c₂a = some (v, c₂a, []) := by
          simpa using retSplit_of_after _ _ [] hpm'
        simp only [walkToQuery, retSplit_of_after _ _ _ hf', hpm2, ↓reduceIte]
      · rw [hl₂]; exact ⟨eq ++ l₃, by simp⟩
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
        subst hx
        exact ⟨next, rfl, rfl, rfl⟩
    · obtain ⟨pre, e', g', p, hw', hpre, hk, hfr'', hmid, hfin⟩ :=
        walkToQuery_of_walkOpening (next :: more) (i + 1) _ l₃ ms' f' j hw
          (by simpa using hj)
      obtain ⟨rows, hrows⟩ := Density.mustOpen_queryFrag _ _ _ e g hfr'
      have hne : e ++ n₂ ++ pre ≠ [] := fun h ↦ by simp_all
      refine ⟨c₁ ++ (c₂a ++ (e ++ n₂)) ++ pre, e', g', p, ?_, ?_, by omega, hfr'',
        fun x hx ↦ hmid x (by simpa using hx), fun h ↦ hfin (by simpa using h)⟩
      · have h1 := retSplit_of_after _ _ ((c₂a ++ (e ++ n₂)) ++ pre) hf'
        have h2 := retSplit_of_after _ _ (e ++ n₂ ++ pre) hpm'
        have h3 := retSplit_of_after _ _ pre hs'
        rw [List.append_assoc c₁]
        simp only [walkToQuery, h1]
        rw [show c₂a ++ (e ++ n₂) ++ pre = c₂a ++ (e ++ n₂ ++ pre) by simp, h2]
        simp only [hne, ↓reduceIte]
        rw [show c₂a ++ (e ++ n₂ ++ pre) = c₂a ++ (e ++ n₂) ++ pre by simp, h3]
        exact hw'
      · rw [hl₂]
        obtain ⟨t, rfl⟩ := hpre
        exact ⟨t, by simp⟩

end Walk

/-! ## The start of a query group in a history -/

/-- The decomposition of a start of a query group: the front, the first round polynomial and the
walk. -/
theorem queryPoint_split {h : List Ev} {q : QueryPoint} (hq : queryPoint prog input h = some q) :
    ∃ pf lq l quad, h = pf ++ (lq ++ l) ∧
      (openingFront (bytecodeWords prog) (publicInputPhase · (publicInputDigest input))).after pf =
        some (.ret ((q.layout, q.rate), q.claims, q.batching)) ∧
      Whir.ladder q.layout.stackLog q.rate = some q.levels ∧
      (sumcheckRoundPoly 3 (Doom.batchedT q.claims q.batching) none).after lq = some (.ret quad) ∧
      walkToQuery q.layout.stackLog 0 q.levels ⟨Doom.batchedT q.claims q.batching, quad, [], []⟩ l =
        some q.pt := by
  unfold queryPoint at hq
  rcases hf : (openingFront (bytecodeWords prog) (publicInputPhase · (publicInputDigest input))).retSplit h with
    _ | ⟨⟨⟨layout, R⟩, claims, ρ⟩, pf, l⟩
  · simp [hf] at hq
  simp only [hf] at hq
  rcases hl : Whir.ladder layout.stackLog R with _ | levels
  · simp [hl] at hq
  simp only [hl] at hq
  rcases hs : (sumcheckRoundPoly 3 (Doom.batchedT claims ρ) none).retSplit l with
    _ | ⟨quad, lq, l'⟩
  · simp [hs] at hq
  simp only [hs, Option.map_eq_some_iff] at hq
  obtain ⟨p, hw, rfl⟩ := hq
  obtain ⟨rfl, hf'⟩ := retSplit_eq_some_iff.1 hf
  obtain ⟨rfl, hs'⟩ := retSplit_eq_some_iff.1 hs
  exact ⟨pf, lq, l', quad, rfl, hf', hl, hs', hw⟩

/-- **At the start of a query group the program is the level's query group, then a prover
move.** -/
theorem queryPoint_after {h : List Ev} {q : QueryPoint} (hq : queryPoint prog input h = some q) :
    ∃ cont : List ℕ × E × List (List K) → VerifierProgram Bool,
      (programOf prog input).after h = some (q.frag.bind cont) ∧ ∀ g, MoveNode (cont g) := by
  obtain ⟨pf, lq, l, quad, rfl, hf, hl, hs, hw⟩ := queryPoint_split prog input hq
  rcases hlev : q.levels with _ | ⟨level, rest⟩
  · rw [hlev] at hw; simp [walkToQuery] at hw
  rw [hlev] at hw hl
  obtain ⟨cont, hc, hm⟩ := walkToQuery_after (ℓ₀ := level.fold)
    (w := Doom.batchedW q.claims q.batching) _ _ _ _ _ hw
  refine ⟨fun g ↦ (cont g).bind fun _ ↦ .ret true, ?_, fun g ↦ (hm g).bind _⟩
  rw [moveAt_of_levels (seededLeanVm prog input) (x := ((q.layout, q.rate), q.claims, q.batching)) hf hl hs hc]
  simp only [QueryPoint.frag, QueryPoint.depth, VerifierProgram.bind_assoc]

/-- **A start of a query group ends with the proof of work.** -/
theorem queryPoint_grind {h : List Ev} {q : QueryPoint} (hq : queryPoint prog input h = some q) :
    ∃ c, h = c ++ [Ev.grind Whir.queryGrindingBits] := by
  obtain ⟨pf, lq, l, quad, rfl, -, -, -, hw⟩ := queryPoint_split prog input hq
  obtain ⟨c, rfl⟩ := walkToQuery_grind _ _ _ _ _ hw
  exact ⟨pf ++ (lq ++ c), by simp⟩

/-- **The level at a start of a query group is the announced shape's**, with the next level of a
level with a next commitment, and the last level's index the last. -/
theorem queryPoint_level {h : List Ev} {q : QueryPoint} (hq : queryPoint prog input h = some q) :
    Whir.ladder q.layout.stackLog q.rate = some q.levels ∧ q.levels[q.pt.k]? = some q.pt.level ∧
      (∀ next z y hy, q.pt.pre = .mid next z y hy → q.levels[q.pt.k + 1]? = some next) ∧
      (∀ res, q.pt.pre = .fin res → q.levels.length = q.pt.k + 1) := by
  obtain ⟨_, _, _, _, _, _, hl, _, hw⟩ := queryPoint_split prog input hq
  obtain ⟨-, h1, h2, h3⟩ := walkToQuery_level _ _ _ _ _ hw
  simp only [Nat.sub_zero] at h1 h2 h3
  exact ⟨hl, h1, h2, h3⟩

/-- **Along a history whose opening has the values `o`, the prefix up to level `j`'s proof of
work is a start of a query group with `o`'s values at level `j`**, and the history goes on with a
run of the query group that returns `o`'s positions, `λ` and rows of level `j`. -/
theorem queryPoint_of_openingRun {H : List Ev} {o : OpeningRun}
    (ho : openingRun (seededLeanVm prog input) H = some o) {j : ℕ} (hj : j ≤ o.mids.length) :
    ∃ pre e g q, queryPoint prog input pre = some q ∧ pre ++ e <+: H ∧ q.frag.after e = some (.ret g) ∧
      q.layout = o.layout ∧ q.rate = o.rate ∧ q.claims = o.claims ∧ q.batching = o.batching ∧
      q.levels = o.levels ∧ q.pt.k = j ∧
      (∀ x, o.mids[j]? = some x → ∃ next, q.pt.pre = .mid next x.2.z x.2.y x.2.hy ∧
        q.pt.r = x.1 ∧ g = (x.2.qs, x.2.lam, x.2.rows)) ∧
      (j = o.mids.length → q.pt.pre = .fin o.last.2.residual ∧ q.pt.r = o.last.1 ∧
        g = (o.last.2.qs, o.last.2.lam, o.last.2.rows)) := by
  unfold openingRun at ho
  rcases hf : (openingFront (bytecodeWords prog) (publicInputPhase · (publicInputDigest input))).retSplit H with
    _ | ⟨⟨⟨layout, R⟩, claims, ρ⟩, pf, l⟩
  · simp [hf] at ho
  simp only [hf] at ho
  rcases hl : Whir.ladder layout.stackLog R with _ | levels
  · simp [hl] at ho
  simp only [hl] at ho
  rcases hs : (sumcheckRoundPoly 3 (Doom.batchedT claims ρ) none).retSplit l with
    _ | ⟨quad, lq, l'⟩
  · simp [hs] at ho
  simp only [hs, Option.map_eq_some_iff] at ho
  obtain ⟨⟨ms, f⟩, hw, rfl⟩ := ho
  obtain ⟨rfl, hf'⟩ := retSplit_eq_some_iff.1 hf
  obtain ⟨rfl, hs'⟩ := retSplit_eq_some_iff.1 hs
  obtain ⟨pre, e, g, p, hw', hpre, hk, hfr, hmid, hfin⟩ :=
    walkToQuery_of_walkOpening _ _ _ _ ms f j hw hj
  refine ⟨pf ++ (lq ++ pre), e, g, ⟨layout, R, claims, ρ, levels, p⟩, ?_, ?_, hfr, rfl, rfl, rfl,
    rfl, rfl, by simpa using hk, hmid, hfin⟩
  · simp only [queryPoint, retSplit_of_after _ _ _ hf', hl, retSplit_of_after _ _ _ hs', hw',
      Option.map_some]
  · obtain ⟨t, ht⟩ := hpre
    exact ⟨t, by rw [← ht]; simp⟩

end
end Recursion
