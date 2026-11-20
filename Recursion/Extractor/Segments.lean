/-
  Recursion.Extractor.Segments

  Where a sequence is along a history, and the segments of one WHIR level: its query node, its
  prover moves, and the same segments on a history alike up to the committed words.
-/

module

public import Recursion.Extractor.NoQuery
public import Recursion.Extractor.LevelDoom
public import Recursion.Density.Form

/-!
# The segments of a level

**Returns and nodes.** A program returns at most once along a history (`ret_unique`), and a node
that is no return comes before the return (`length_lt_of_ret`). A query node of `p.bind f` is a
query node of `p`, or of `f a` after `p` returned `a` (`query_split`).

**One level.** Along a level with a next commitment, after its fold rounds `lf` and the run `run`
of its moves (`MidRun`), the only query node of the level is its query group's opening of its own
commitment at the group's positions (`midProg_query`); after the fold rounds, after the
out-of-domain point and after the query group the level is at a prover move (`midProg_after_b`,
`midProg_after_oz`, `midProg_after_e`). The same for the last level (`finProg_query`,
`finProg_after_b`, `finProg_after_e`), whose moves after its query group open nothing.

**Alike histories.** A history alike up to the committed words to a run of a level's moves is a
run of the same moves with the same values, its segments of the same lengths (`MidRun.sameH`,
`FinRun.sameH`).
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open Recursion.Density
open VerifierProgram LeanVM.Protocol.Compile.Rom

@[expose] public section

/-! ## Returns and nodes -/

section Nodes

variable {α β : Type}

/-- **A program returns at most once along a history**, with one value. -/
theorem ret_unique {p : VerifierProgram α} {y z t₁ t₂ : List Ev} {a b : α}
    (hy : p.after y = some (.ret a)) (hz : p.after z = some (.ret b)) (he : y ++ t₁ = z ++ t₂) :
    y = z ∧ a = b := by
  have hyz : y = z := by
    rcases le_total y.length z.length with hl | hl
    · obtain ⟨t, rfl⟩ : y <+: z :=
        List.prefix_of_prefix_length_le ⟨t₁, rfl⟩ ⟨t₂, he.symm⟩ hl
      rw [EndToEnd.Sound.eq_of_after_ret (l' := t) hy (by rw [hz]; rfl), List.append_nil]
    · obtain ⟨t, rfl⟩ : z <+: y :=
        List.prefix_of_prefix_length_le ⟨t₂, he.symm⟩ ⟨t₁, rfl⟩ hl
      rw [EndToEnd.Sound.eq_of_after_ret (l' := t) hz (by rw [hy]; rfl), List.append_nil]
  subst hyz
  rw [hy] at hz
  simp only [Option.some.injEq, VerifierProgram.ret.injEq] at hz
  exact ⟨rfl, hz⟩

/-- **A node that is no return comes before the return** along a common history. -/
theorem length_lt_of_ret {p q : VerifierProgram α} {y z t₁ t₂ : List Ev} {b : α}
    (hy : p.after y = some q) (hq : ∀ a, q ≠ .ret a) (hz : p.after z = some (.ret b))
    (he : y ++ t₁ = z ++ t₂) : y.length < z.length := by
  by_contra hl
  obtain ⟨t, rfl⟩ : z <+: y :=
    List.prefix_of_prefix_length_le ⟨t₂, he.symm⟩ ⟨t₁, rfl⟩ (by omega)
  rw [VerifierProgram.after_append, hz, Option.bind_some] at hy
  rcases t with _ | ⟨e, es⟩
  · simp only [VerifierProgram.after, Option.some.injEq] at hy
    exact hq b hy.symm
  · cases e <;> simp [VerifierProgram.after] at hy

/-- **A query node of a sequence** is one of its first program, or of the second after the first
returned. -/
theorem query_split {p : VerifierProgram α} {f : α → VerifierProgram β} {y : List Ev} {j : ℕ}
    {ps : List ℕ} {k : List (List K) → VerifierProgram β}
    (h : (p.bind f).after y = some (.query j ps k)) :
    (∃ k', p.after y = some (.query j ps k')) ∨
      ∃ a y₁ y₂, y = y₁ ++ y₂ ∧ p.after y₁ = some (.ret a) ∧
        (f a).after y₂ = some (.query j ps k) := by
  rcases after_bind_cases f h with ⟨q, hq, hr⟩ | ⟨a, y₁, y₂, rfl, h1, -, h3⟩
  · cases q with
    | ret a => exact .inr ⟨a, y, [], by simp, hq, by simpa [VerifierProgram.after] using hr.symm⟩
    | query i ps' k' =>
      simp only [VerifierProgram.bind, VerifierProgram.query.injEq] at hr
      obtain ⟨rfl, rfl, -⟩ := hr
      exact .inl ⟨k', hq⟩
    | _ => simp [VerifierProgram.bind] at hr
  · exact .inr ⟨a, y₁, y₂, rfl, h1, h3⟩

/-- A query node of a sequence whose first program has none is one of the second. -/
theorem query_split_noQuery {p : VerifierProgram α} {f : α → VerifierProgram β} {y : List Ev}
    {j : ℕ} {ps : List ℕ} {k : List (List K) → VerifierProgram β} (hp : NoQuery p)
    (h : (p.bind f).after y = some (.query j ps k)) :
    ∃ a y₁ y₂, y = y₁ ++ y₂ ∧ p.after y₁ = some (.ret a) ∧
      (f a).after y₂ = some (.query j ps k) := by
  rcases query_split h with ⟨k', hk⟩ | h
  · exact absurd hk hp.after_ne_query
  · exact h

/-- A prover move or the program's next scalar: a read, a proof of work or a commitment. -/
def MoveNode : VerifierProgram α → Prop
  | .read _ => True
  | .grind _ _ => True
  | .commit _ _ _ => True
  | _ => False

theorem MoveNode.bind {q : VerifierProgram α} (hq : MoveNode q) (f : α → VerifierProgram β) :
    MoveNode (q.bind f) := by
  cases q <;> simp_all [MoveNode, VerifierProgram.bind]

theorem MoveNode.ne_ret {q : VerifierProgram α} (hq : MoveNode q) (a : α) : q ≠ .ret a := by
  rintro rfl; exact hq

theorem MoveNode.move {q : VerifierProgram Bool} (hq : MoveNode q) : Move q := by
  cases q <;> simp_all [MoveNode, Move]

end Nodes

/-! ## Event counts -/

theorem folds_foldRoundsT : ∀ (n : ℕ) (s : WhirStateT) (lf : List E) (l : List Ev)
    {r : WhirStateT × List E}, (foldRoundsT n s lf).after l = some (.ret r) →
      r.1.folds.length = s.folds.length + n
  | 0, s, lf, l, r, h => by
    obtain ⟨-, rfl⟩ := ret_after_ret h
    simp
  | n + 1, s, lf, l, r, h => by
    simp only [foldRoundsT, bind_eq, sampleChallenge] at h
    obtain ⟨c, l₁, l₂, rfl, h1, h2⟩ := after_bind_eq_ret _ _ _ h
    obtain ⟨q, l₃, l₄, rfl, -, h4⟩ := after_bind_eq_ret _ _ _ h2
    rw [folds_foldRoundsT n _ _ l₄ h4]
    simp only [List.length_append, List.length_singleton]
    omega

theorem length_sampleQueriesAux_le (d : ℕ) : ∀ (fuel rem : ℕ) (l : List Ev) {qs : List ℕ},
    (sampleQueriesAux d fuel rem).after l = some (.ret qs) → qs.length ≤ rem
  | 0, _, l, qs, h => by
    obtain ⟨-, rfl⟩ := ret_after_ret h
    simp
  | fuel + 1, rem, l, qs, h => by
    unfold sampleQueriesAux at h
    split at h
    · obtain ⟨-, rfl⟩ := ret_after_ret h
      simp
    · simp only [bind_eq] at h
      obtain ⟨c, l₁, l₂, rfl, -, h2⟩ := after_bind_eq_ret _ _ _ h
      obtain ⟨rest, l₃, l₄, rfl, h3, h4⟩ := after_bind_eq_ret _ _ _ h2
      obtain ⟨-, rfl⟩ := ret_after_ret h4
      have := length_sampleQueriesAux_le d fuel _ l₃ h3
      simp only [List.length_append, List.length_map, List.length_range]
      omega

/-- **A query group draws at most its number of positions.** -/
theorem length_queryFrag_le {d t i : ℕ} {l : List Ev} {g : List ℕ × E × List (List K)}
    (h : (queryFrag d t i).after l = some (.ret g)) : g.1.length ≤ t := by
  simp only [queryFrag, bind_eq] at h
  obtain ⟨qs, l₁, l₂, rfl, h1, h2⟩ := after_bind_eq_ret _ _ _ h
  obtain ⟨lam, l₃, l₄, rfl, -, h4⟩ := after_bind_eq_ret _ _ _ h2
  obtain ⟨rows, l₅, l₆, rfl, -, h6⟩ := after_bind_eq_ret _ _ _ h4
  obtain ⟨-, rfl⟩ := ret_after_ret h6
  exact length_sampleQueriesAux_le d t t l₁ h1

/-! ## The query group -/

/-- **The query node of a query group** is its opening of commitment `i` at the positions it
drew, before the group's return. -/
theorem queryFrag_query {d t i : ℕ} {y lq t₁ t₂ : List Ev} {j : ℕ} {ps : List ℕ}
    {k : List (List K) → VerifierProgram (List ℕ × E × List (List K))}
    {g : List ℕ × E × List (List K)} (h : (queryFrag d t i).after y = some (.query j ps k))
    (hq : (queryFrag d t i).after lq = some (.ret g)) (he : y ++ t₁ = lq ++ t₂) :
    j = i ∧ ps = g.1 ∧ y ≠ [] ∧ y.length < lq.length := by
  have hlt := length_lt_of_ret h (fun a h' ↦ by cases h') hq he
  have hq' := hq
  unfold queryFrag at h hq'
  simp only [bind_eq] at h hq'
  obtain ⟨qs, y₁, y₂, rfl, h1, h2⟩ := query_split_noQuery (noQuery_sampleQueries d t) h
  obtain ⟨lam, y₃, y₄, rfl, h3, h4⟩ :=
    query_split_noQuery noQuery_sampleChallenge h2
  obtain ⟨g', l₁, l₂, rfl, hg1, hg2⟩ := after_bind_eq_ret _ _ _ hq'
  obtain ⟨-, rfl⟩ := (ret_unique h1 hg1 (by simpa using he))
  obtain ⟨lam', l₃, l₄, rfl, -, hg4⟩ := after_bind_eq_ret _ _ _ hg2
  obtain ⟨rows, l₅, l₆, rfl, -, hg6⟩ := after_bind_eq_ret _ _ _ hg4
  obtain ⟨-, rfl⟩ := ret_after_ret hg6
  rcases y₄ with _ | ⟨e, es⟩
  · simp only [queryOpenings, VerifierProgram.bind, VerifierProgram.after, Option.some.injEq,
      VerifierProgram.query.injEq] at h4
    obtain ⟨rfl, rfl, -⟩ := h4
    refine ⟨rfl, rfl, ?_, hlt⟩
    have : y₃ ≠ [] := fun h ↦ by
      subst h
      simp [sampleChallenge, VerifierProgram.after] at h3
    simp [this]
  · cases e <;> simp only [queryOpenings, VerifierProgram.bind, VerifierProgram.after,
      reduceCtorEq] at h4
    rcases es with _ | ⟨e', es'⟩
    · simp [VerifierProgram.after] at h4
    · cases e' <;> simp [VerifierProgram.after] at h4

/-! ## One level -/

section Level

variable {μ ℓ₀ : ℕ} {w : List E → E} {i : ℕ} {level next : Whir.Level} {rest : List Whir.Level}

/-- `midStep` around its query group. -/
theorem midStep_eq (r : WhirStateT × List E) :
    midStep μ i level next r =
      (readCommitment (μ - r.1.folds.length - next.fold + next.logInvRate)
          (3 * 2 ^ next.fold)).bind fun _ ↦
      (sampleChallenges (μ - r.1.folds.length)).bind fun z ↦ readScalar.bind fun y ↦
      (sumcheckRoundPoly 3 y none).bind fun hy ↦
      (grindProofOfWork Whir.queryGrindingBits).bind fun _ ↦
      (queryFrag (μ - r.1.folds.length + level.logInvRate) level.queries i).bind fun g ↦
      (sumcheckRoundPoly 3 (enfOf i r.2 g.1 g.2.1 g.2.2) none).bind fun hq ↦
        .ret ⟨z, y, hy, g.1, g.2.1, g.2.2, hq⟩ := by
  unfold midStep queryFrag
  simp only [bind_eq, pure_eq, VerifierProgram.bind_assoc, VerifierProgram.ret_bind]

/-- `finStep` around its query group. -/
theorem finStep_eq (r : WhirStateT × List E) :
    finStep μ i level r =
      (readScalars (2 ^ (μ - r.1.folds.length))).bind fun res ↦
      (grindProofOfWork Whir.queryGrindingBits).bind fun _ ↦
      (queryFrag (μ - r.1.folds.length + level.logInvRate) level.queries i).bind fun g ↦
        .ret ⟨res, g.1, g.2.1, g.2.2⟩ := by
  unfold finStep queryFrag
  simp only [bind_eq, pure_eq, VerifierProgram.bind_assoc, VerifierProgram.ret_bind]

theorem grind_eq_ret {eg : Ev} (h : (grindProofOfWork Whir.queryGrindingBits).after [eg] =
    some (.ret ())) : eg = .grind Whir.queryGrindingBits := by
  have hb : Whir.queryGrindingBits ≠ 0 := by decide
  simp only [grindProofOfWork, hb, ↓reduceIte] at h
  cases eg <;> simp only [VerifierProgram.after, reduceCtorEq] at h
  split at h
  · subst_vars; rfl
  · simp at h

theorem commit_of_readCommitment {ht wd : ℕ} {ec : Ev}
    (h : (readCommitment ht wd).after [ec] = some (.ret ())) : ∃ W, ec = .commit ht wd W := by
  cases ec <;> simp only [readCommitment, VerifierProgram.after, reduceCtorEq] at h
  split at h
  · rename_i hc
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨_, rfl⟩
  · simp at h

/-- **The query node of a level with a next commitment** is its query group's opening of its own
commitment at the group's positions, between the proof of work and the end of the group; or a
query node of the next levels. -/
theorem midProg_query {s : WhirStateT} {lf : List Ev} {r : WhirStateT × List E} {m : MidValues}
    (hf : (foldRoundsT level.fold s []).after lf = some (.ret r))
    (run : MidRun μ i level next r m) {y t x : List Ev} (he : y ++ t = lf ++ run.events ++ x)
    {j : ℕ} {ps : List ℕ} {k : List (List K) → VerifierProgram Unit}
    (h : (whirLevelsT μ ℓ₀ w i (level :: next :: rest) s).after y = some (.query j ps k)) :
    (j = i ∧ ps = m.qs ∧
      (lf ++ [run.ec] ++ run.lz ++ run.ly ++ run.lhy ++ [run.eg]).length < y.length ∧
      y.length < (lf ++ [run.ec] ++ run.lz ++ run.ly ++ run.lhy ++ [run.eg] ++ run.lq).length) ∨
    ∃ y', y = lf ++ run.events ++ y' ∧
      (whirLevelsT μ ℓ₀ w (i + 1) (next :: rest)
        (glueMid μ i r m.z m.y m.hy m.qs m.lam m.rows m.hq)).after y' =
          some (.query j ps k) := by
  rw [whirLevels_mid, midProg] at h
  obtain ⟨r', y₁, y₂, rfl, h1, h2⟩ := query_split_noQuery (noQuery_foldRoundsT _ _ _) h
  obtain ⟨rfl, rfl⟩ := ret_unique h1 hf (t₂ := run.events ++ x) (by simpa using he)
  simp only [List.append_assoc, List.append_cancel_left_eq] at he
  rw [midTail_eq, midStep_eq] at h2
  simp only [VerifierProgram.bind_assoc] at h2
  obtain ⟨_, y₃, y₄, rfl, h3, h4⟩ := query_split_noQuery (noQuery_readCommitment _ _) h2
  obtain ⟨rfl, -⟩ := ret_unique h3 run.hc (by simpa [MidRun.events] using he)
  simp only [MidRun.events, List.append_assoc, List.append_cancel_left_eq,
    List.cons_append, List.cons.injEq, true_and] at he
  obtain ⟨z, y₅, y₆, rfl, h5, h6⟩ := query_split_noQuery (noQuery_sampleChallenges _) h4
  obtain ⟨rfl, rfl⟩ := ret_unique h5 run.hz (by simpa using he)
  simp only [List.append_assoc, List.append_cancel_left_eq] at he
  obtain ⟨yv, y₇, y₈, rfl, h7, h8⟩ := query_split_noQuery noQuery_readScalar h6
  obtain ⟨rfl, rfl⟩ := ret_unique h7 run.hy (by simpa using he)
  simp only [List.append_assoc, List.append_cancel_left_eq] at he
  obtain ⟨hy, y₉, y₁₀, rfl, h9, h10⟩ := query_split_noQuery (noQuery_sumcheckRoundPoly _ _ _) h8
  obtain ⟨rfl, rfl⟩ := ret_unique h9 run.hhy (by simpa using he)
  simp only [List.append_assoc, List.append_cancel_left_eq] at he
  obtain ⟨_, y₁₁, y₁₂, rfl, h11, h12⟩ :=
    query_split_noQuery (noQuery_grindProofOfWork _) h10
  obtain ⟨rfl, -⟩ := ret_unique h11 run.hg (by simpa using he)
  simp only [List.append_assoc, List.append_cancel_left_eq,
    List.cons_append, List.cons.injEq, true_and] at he
  rcases query_split h12 with ⟨k', hk⟩ | ⟨g, y₁₃, y₁₄, rfl, h13, h14⟩
  · obtain ⟨rfl, rfl, hne, hlt⟩ := queryFrag_query hk run.hq (by simpa using he)
    refine .inl ⟨rfl, rfl, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]
      have := List.length_pos_iff.2 hne
      omega
    · simp only [List.length_append, List.length_singleton]
      omega
  · obtain ⟨rfl, rfl⟩ := ret_unique h13 run.hq (by simpa using he)
    simp only [List.append_assoc, List.append_cancel_left_eq] at he
    obtain ⟨hq, y₁₅, y₁₆, rfl, h15, h16⟩ :=
      query_split_noQuery (noQuery_sumcheckRoundPoly _ _ _) h14
    obtain ⟨rfl, rfl⟩ := ret_unique h15 run.hhq (by simpa using he)
    refine .inr ⟨y₁₆, by simp [MidRun.events], ?_⟩
    simpa only [VerifierProgram.ret_bind] using h16

/-- **The query node of the last level** is its query group's opening of its own commitment at the
group's positions, between the proof of work and the end of the group. -/
theorem finProg_query {s : WhirStateT} {lf : List Ev} {r : WhirStateT × List E} {f : FinValues}
    (hf : (foldRoundsT level.fold s []).after lf = some (.ret r))
    (run : FinRun μ i level r f) {y t x : List Ev} (he : y ++ t = lf ++ run.events ++ x)
    {j : ℕ} {ps : List ℕ} {k : List (List K) → VerifierProgram Unit}
    (h : (whirLevelsT μ ℓ₀ w i [level] s).after y = some (.query j ps k)) :
    j = i ∧ ps = f.qs ∧ (lf ++ run.lres ++ [run.eg]).length < y.length ∧
      y.length < (lf ++ run.lres ++ [run.eg] ++ run.lq).length := by
  rw [whirLevels_fin, finProg] at h
  obtain ⟨r', y₁, y₂, rfl, h1, h2⟩ := query_split_noQuery (noQuery_foldRoundsT _ _ _) h
  obtain ⟨rfl, rfl⟩ := ret_unique h1 hf (t₂ := run.events ++ x) (by simpa using he)
  simp only [List.append_assoc, List.append_cancel_left_eq] at he
  rw [finTail_eq, finStep_eq] at h2
  simp only [VerifierProgram.bind_assoc] at h2
  obtain ⟨res, y₃, y₄, rfl, h3, h4⟩ := query_split_noQuery (noQuery_readScalars _) h2
  obtain ⟨rfl, rfl⟩ := ret_unique h3 run.hres (by simpa [FinRun.events] using he)
  simp only [FinRun.events, List.append_assoc, List.append_cancel_left_eq] at he
  obtain ⟨_, y₅, y₆, rfl, h5, h6⟩ := query_split_noQuery (noQuery_grindProofOfWork _) h4
  obtain ⟨rfl, -⟩ := ret_unique h5 run.hg (by simpa using he)
  simp only [List.append_assoc, List.append_cancel_left_eq,
    List.cons_append, List.cons.injEq, true_and] at he
  rcases query_split h6 with ⟨k', hk⟩ | ⟨g, y₇, y₈, rfl, h7, h8⟩
  · obtain ⟨rfl, rfl, hne, hlt⟩ := queryFrag_query hk run.hq (by simpa using he)
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]
      have := List.length_pos_iff.2 hne
      omega
    · simp only [List.length_append, List.length_singleton]
      omega
  · obtain ⟨rfl, rfl⟩ := ret_unique h7 run.hq (by simpa using he)
    simp only [VerifierProgram.ret_bind] at h8
    exact absurd h8 (noQuery_finFinish _ _ _ _ _ _ _ _ _).after_ne_query

end Level

end
end Recursion
