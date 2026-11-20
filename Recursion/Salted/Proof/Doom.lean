/-
  Recursion.Salted.Proof.Doom

  A doom predicate for the events of a proof's challenge groups: no group of the history so far has
  challenges bad on its boundary or lets an unsupported member pass its query group. At every
  reachable boundary its escape, discounted by the proof of work, is at most `2^-128`.
-/

module

public import Recursion.Salted.Proof.Point
public import Recursion.Extractor.QueryDensity
public import Recursion.Density

/-!
# The doom of a proof's challenge groups

A group of a history, from a boundary `h` to its end `h_e`, has a **bad end** (`BadEnd`) when its
challenges are bad on `h` (`BadChallenges`), or `h` is the start of a level's query group
(`queryPoint`) whose commitment and arithmetic have the level's shape (`QueryPoint.Shaped`) and the
group's run lets an unsupported member or residual pass (`QueryPoint.Passes`, the event `Q` of
`QueryPassMid` and `QueryPassLast` with the values read off `h` and the group's positions, `λ` and
rows). **The doom** (`ProofDoom`) of a history is that none of its groups has a bad end.

**`proofDoom_group`**: at every reachable boundary of the verifier's program at which the doom
holds, the group's escape from it, discounted by the proof of work before the group, is at most
`2^-128`. At the start of a query group the escape is that of `Q`, bounded by lemma Q
(`escRet_queryFrag_unsupported_le`, `escRet_queryFrag_unsupported_final_le`) and leanVM's
`whirEps`; elsewhere it is the share of bad challenges, bounded by `badChallenges_rare`.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound
open VerifierProgram
open scoped ENNReal

@[expose] public section

/- The lists and the query lemmas of the extractor's files enumerate `K` by `instFintypeK`. -/
attribute [local instance high] instFintypeK

/-! ## The event at a start of a query group -/

/-- The code of level `k` of the announced shape. -/
noncomputable def QueryPoint.code (q : QueryPoint) (k : ℕ) : LevelCode :=
  Params.deployedCodes q.layout.stackLog q.rate k

/-- **An unsupported member or residual passes the query group** of the level of `q`, over the
commitments `cs`, with the group's positions, `λ` and rows `g`: at a level with a next commitment,
the members of the next list are separated at the out-of-domain point and an unsupported member
satisfies the glued claim (as `QueryPassMid`); at the last level, the residual is unsupported and
satisfies the glued claim (as `QueryPassLast`). -/
def QueryPoint.Passes (q : QueryPoint) (cs : List (ℕ × ℕ × Word))
    (g : List ℕ × E × List (List K)) : Prop :=
  let P := q.code q.pt.k
  let Φ := runW (Doom.batchedW q.claims q.batching) laneBits
  match q.pt.pre with
  | .mid next z y hy =>
    let P' := q.code (q.pt.k + 1)
    let nextList := listedO (q.pt.k + 1) cs P'.n
    let nextWord := rowsOf next.fold (laneO (q.pt.k + 1) cs P'.n)
    let glued := glueMid q.layout.stackLog q.pt.k q.pt.r z y hy g.1 g.2.1 g.2.2 []
    OodSep P' nextList nextWord z ∧
      ∃ V ∈ iListOn P'.code P'.thr nextList nextWord,
        ¬ SupportedMember P P' next.fold (listedO q.pt.k cs P.n) (foldedWord q.pt.k cs P q.pt.r.2)
          (Φ q.pt.r.1) q.pt.r.1.target V ∧
        claimSum (Φ glued) (decode P' V) = glued.target
  | .fin res =>
    let glued := glueFin q.layout.stackLog q.pt.k q.pt.r g.1 g.2.1 g.2.2 []
    ¬ Supported P (listedO q.pt.k cs P.n) (foldedWord q.pt.k cs P q.pt.r.2) (Φ q.pt.r.1)
        q.pt.r.1.target (resMsg res) ∧
      ∑ x : Fin P.κ → Bool, Φ glued (bitsL x) * resMsg res x = glued.target

/-- **The level of `q` has its code's shape** over the commitments `cs`: its message variables and
rate exponent are the code's, it has one fold challenge per folded variable, and its commitment has
the code's height and the level's width. -/
def QueryPoint.Shaped (q : QueryPoint) (cs : List (ℕ × ℕ × Word)) : Prop :=
  q.layout.stackLog - q.pt.r.1.folds.length = (q.code q.pt.k).κ ∧
    q.pt.level.logInvRate = (q.code q.pt.k).R ∧ q.pt.r.2.length = q.pt.level.fold ∧
    ∃ W, cs[q.pt.k]? = some ((q.code q.pt.k).κ + (q.code q.pt.k).R, wdOf q.pt.k q.pt.level.fold, W)

variable (prog : LeanIsaProgram) (input : PublicInput)

/-- **An unsupported member or residual passes the query group from `h` to `h_e`**: `h` is the start
of a level's query group, of the level's shape, and `h_e` is `h` followed by a run of the group
that lets an unsupported member or residual pass. -/
def QueryPassEnd (h h_e : List Ev) : Prop :=
  ∃ q, queryPoint prog input h = some q ∧ q.Shaped (commits h) ∧
    ∃ l g, h_e = h ++ l ∧ q.frag.after l = some (.ret g) ∧ q.Passes (commits h) g

/-- **The group from `h` to `h_e` has a bad end**: its challenges are bad on `h`, or an unsupported
member or residual passes. -/
def BadEnd (h h_e : List Ev) : Prop :=
  BadChallenges prog input h h_e ∨ QueryPassEnd prog input h h_e

/-- **The doom of a proof's challenge groups**: no group of the history has a bad end. -/
def ProofDoom (h : List Ev) : Prop :=
  ¬ ∃ h₁ h₂, h₂ <+: h ∧ Boundary h₁ ∧ GroupEnd (programOf prog input) h₁ h₂ ∧
    BadEnd prog input h₁ h₂

/-! ## Escapes along a group -/

/-- A challenge or an opening. -/
def ChalEv : Ev → Prop
  | .sample _ => True
  | .query _ => True
  | _ => False

theorem not_boundary_of_chal {h : List Ev} {e : Ev} (he : ChalEv e) : ¬ Boundary (h ++ [e]) := by
  cases e with
  | sample c => exact not_boundary_append_sample h c
  | query rows => exact not_boundary_append_query h rows
  | _ => exact absurd he id

/-- **Two doom predicates that agree at the group's ends have the same escape.** -/
theorem esc_congr_ends {D D' : List Ev → Prop} :
    ∀ (p : VerifierProgram Bool) (h : List Ev),
      (∀ l q, (∀ e ∈ l, ChalEv e) → p.after l = some q → Move q → (D (h ++ l) ↔ D' (h ++ l))) →
      esc D h p = esc D' h p
  | .sample k, h, hA => by
    rw [esc_sample, esc_sample]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ esc_congr_ends (k c) _ fun l q hl hq hm ↦ ?_
    have := hA (.sample c :: l) q (by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · trivial
      · exact hl e he) (by simpa [VerifierProgram.after] using hq) hm
    simpa using this
  | .query i ps k, h, hA => by
    rw [esc_query, esc_query]
    split
    · rename_i rows _
      refine esc_congr_ends (k rows) _ fun l q hl hq hm ↦ ?_
      have := hA (.query rows :: l) q (by
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · trivial
        · exact hl e he) (by simpa [VerifierProgram.after] using hq) hm
      simpa using this
    · rfl
  | .ret true, h, hA => by
    have := hA [] _ (by simp) rfl trivial
    simp only [List.append_nil] at this
    simp only [esc]
    rw [propext this]
  | .ret false, _, _ => by simp only [esc]
  | .fail, _, _ => by simp only [esc]
  | .read k, h, hA => by
    have := hA [] _ (by simp) rfl trivial
    simp only [List.append_nil] at this
    simp only [esc]
    rw [propext this]
  | .grind b k, h, hA => by
    have := hA [] _ (by simp) rfl trivial
    simp only [List.append_nil] at this
    simp only [esc]
    rw [propext this]
  | .commit ht w k, h, hA => by
    have := hA [] _ (by simp) rfl trivial
    simp only [List.append_nil] at this
    simp only [esc]
    rw [propext this]

/-- A move node does not continue with a challenge or an opening. -/
theorem after_move_chal {q : VerifierProgram Bool} (hm : Move q) {e : Ev} (he : ChalEv e)
    (l : List Ev) : q.after (e :: l) = none := by
  cases q with
  | ret a => cases e <;> simp_all [VerifierProgram.after, ChalEv]
  | read k => cases e <;> simp_all [VerifierProgram.after, ChalEv]
  | grind b k => cases e <;> simp_all [VerifierProgram.after, ChalEv]
  | commit ht w k => cases e <;> simp_all [VerifierProgram.after, ChalEv]
  | sample k => exact absurd hm id
  | query i ps k => exact absurd hm id
  | fail => exact absurd hm id

theorem noBnd_of_chal {h l : List Ev} (hl : ∀ e ∈ l, ChalEv e) : NoBnd h (h ++ l) := by
  intro n hn hn'
  obtain ⟨m, rfl⟩ : ∃ m, n = h.length + m + 1 := ⟨n - h.length - 1, by omega⟩
  have hm : m < l.length := by simp at hn'; omega
  rw [show h.length + m + 1 = (h ++ l.take m).length + 1 by simp; omega,
    show h ++ l = (h ++ l.take m) ++ (l[m] :: l.drop (m + 1)) by simp,
    List.take_length_add_append, List.take_one, List.head?_cons, Option.toList_some]
  exact not_boundary_of_chal (hl _ (List.getElem_mem hm))

/-- **At the end of a group from a doomed boundary, doom is the absence of a bad end of that
group.** -/
theorem proofDoom_end_iff {h : List Ev} {p : VerifierProgram Bool} (hb : Boundary h)
    (ha : (programOf prog input).after h = some p) (hD : ProofDoom prog input h) {l : List Ev}
    {q : VerifierProgram Bool} (hl : ∀ e ∈ l, ChalEv e) (hq : p.after l = some q) (hm : Move q) :
    ProofDoom prog input (h ++ l) ↔ ¬ BadEnd prog input h (h ++ l) := by
  have hafter : (programOf prog input).after (h ++ l) = some q := by
    rw [VerifierProgram.after_append, ha, Option.bind_some, hq]
  constructor
  · intro hD' hbad
    exact hD' ⟨h, h ++ l, List.prefix_refl _, hb, ⟨List.prefix_append _ _, noBnd_of_chal hl,
      q, hafter, hm⟩, hbad⟩
  · rintro hno ⟨h₁, h₂, hp, hb₁, ⟨hp₁, hnb, q₂, ha₂, hm₂⟩, hbad⟩
    by_cases hle : h₂.length ≤ h.length
    · exact hD ⟨h₁, h₂, List.prefix_of_prefix_length_le hp (List.prefix_append _ _) hle, hb₁,
        ⟨hp₁, hnb, q₂, ha₂, hm₂⟩, hbad⟩
    have hh₂ : h₂ = h ++ l := by
      obtain ⟨t, ht⟩ := hp
      rcases t with _ | ⟨e, t⟩
      · simpa using ht
      · exfalso
        have hpre : h <+: h₂ := List.prefix_of_prefix_length_le (List.prefix_append _ _)
          ⟨_, ht⟩ (by omega)
        obtain ⟨l₁, rfl⟩ := hpre
        have hl' : l = l₁ ++ e :: t := by simpa using ht.symm
        have he : ChalEv e := hl e (by rw [hl']; simp)
        rw [hl', ← List.append_assoc, VerifierProgram.after_append, ha₂, Option.bind_some,
          after_move_chal hm₂ he] at hafter
        cases hafter
    subst hh₂
    have hh₁ : h₁ = h := by
      rcases lt_trichotomy h₁.length h.length with hlt | heq | hgt
      · exfalso
        have := hnb h.length hlt (by simp)
        rw [List.take_left] at this
        exact this hb
      · exact List.prefix_of_prefix_length_le hp₁ (List.prefix_append _ _) heq.le |>.eq_of_length heq
      · exfalso
        obtain ⟨l₁, rfl⟩ : h <+: h₁ := List.prefix_of_prefix_length_le (List.prefix_append _ _)
          hp₁ hgt.le
        obtain ⟨t, ht⟩ := hp₁
        have hl' : l = l₁ ++ t := by simpa using ht.symm
        obtain ⟨l₂, e, rfl⟩ : ∃ l₂ e, l₁ = l₂ ++ [e] := by
          rcases List.eq_nil_or_concat l₁ with h0 | ⟨l₂, e, h0⟩
          · subst h0; simp at hgt
          · exact ⟨l₂, e, by simp [h0]⟩
        have he : ChalEv e := hl e (by rw [hl']; simp)
        rw [← List.append_assoc] at hb₁
        exact not_boundary_of_chal he hb₁
    subst hh₁
    exact hno hbad

/-- **A group that is a fragment without moves, then a move, escapes at most as the fragment's
return breaks `Post`**, when a return that breaks `Post` is all an escape can be. -/
theorem esc_bind_le_escRet {α : Type} {p₀ : VerifierProgram α} {f : α → VerifierProgram Bool}
    (hf : ∀ a, MoveNode (f a)) (D : List Ev → Prop) (Post : α → List Ev → Prop) (h₀ : List Ev)
    (hpost : ∀ l a, p₀.after l = some (.ret a) → ¬ D (h₀ ++ l) → ¬ Post a (h₀ ++ l)) :
    ∀ (p : VerifierProgram α) (l : List Ev), Whir.Sound.NoMoves p → p₀.after l = some p →
      esc D (h₀ ++ l) (p.bind f) ≤ escRet Post h₀ l p
  | .ret a, l, _, hl => by
    simp only [VerifierProgram.ret_bind, escRet, retExp]
    by_cases hD : D (h₀ ++ l)
    · have h0 : esc D (h₀ ++ l) (f a) = 0 := by
        have := hf a
        cases hfa : f a <;> rw [hfa] at this <;> simp_all [esc, MoveNode]
      rw [h0]; exact zero_le
    · simp only [hpost l a hl hD, ↓reduceIte]
      exact esc_le_one (D := D) _ _
  | .fail, _, _, _ => by simp [VerifierProgram.bind, esc]
  | .read _, _, hn, _ => by cases hn
  | .grind _ _, _, hn, _ => by cases hn
  | .commit _ _ _, _, hn, _ => by cases hn
  | .sample k, l, hn, hl => by
    cases hn with
    | sample hk =>
      simp only [VerifierProgram.bind, esc_sample, escRet, retExp]
      gcongr with c
      have := esc_bind_le_escRet hf D Post h₀ hpost (k c) (l ++ [.sample c]) (hk c)
        (by rw [VerifierProgram.after_append, hl]; simp [VerifierProgram.after])
      simpa [escRet] using this
  | .query i ps k, l, hn, hl => by
    cases hn with
    | query hk =>
      simp only [VerifierProgram.bind, esc_query, escRet, retExp]
      rcases ha : answer (h₀ ++ l) i ps with _ | rows
      · exact le_rfl
      · have := esc_bind_le_escRet hf D Post h₀ hpost (k rows) (l ++ [.query rows]) (hk rows)
          (by rw [VerifierProgram.after_append, hl]; simp [VerifierProgram.after])
        simpa [escRet] using this

/-! ## The query event's density at a start of a query group -/

/-! ## The query event's density at a start of a query group -/

/-- **At a start of a query group of the level's shape, the query event's escape, discounted by
the proof of work, is at most `2^-128`.** -/
theorem escRet_passes_le {h : List Ev} {q : QueryPoint} (hq : queryPoint prog input h = some q)
    (hs : q.Shaped (commits h)) :
    (2 : ℝ≥0∞)⁻¹ ^ Whir.queryGrindingBits *
      escRet (fun g _ ↦ ¬ q.Passes (commits h) g) h [] q.frag ≤ (2 : ℝ≥0∞)⁻¹ ^ 128 := by
  obtain ⟨hlad, hlv, hmid, hfin⟩ := queryPoint_level prog input hq
  obtain ⟨hκ0, hR0, hlf, W, hW⟩ := hs
  obtain ⟨l₀, rest, hlev⟩ : ∃ l₀ rest, q.levels = l₀ :: rest := by
    rcases h' : q.levels with _ | ⟨l₀, rest⟩
    · rw [h'] at hlv; simp at hlv
    · exact ⟨l₀, rest, rfl⟩
  rw [hlev] at hlad hlv
  have hd := Whir.Params.deployed_spec_hyps (admissible_of_ladder hlad) hlad
  have hfrag : q.frag = queryFrag ((q.code q.pt.k).κ + (q.code q.pt.k).R) q.pt.level.queries
      q.pt.k := by
    simp only [QueryPoint.frag, QueryPoint.depth, hκ0, hR0]
  rw [hfrag]
  have hΛ : ∀ v : Fin (q.code q.pt.k).n, (W v).length = wdOf q.pt.k q.pt.level.fold →
      v ∈ listedO q.pt.k (commits h) (q.code q.pt.k).n := fun v hv ↦ (mem_listedO hW v).2 hv
  have hword : wordOf (commits h) q.pt.k = W := by simp [wordOf, hW]
  have hε := hd.2.2.2.2.2.2
  rcases hpre : q.pt.pre with ⟨next, z, y, hy⟩ | res
  · -- a level with a next commitment
    have hn := hmid next z y hy hpre
    rw [hlev] at hn
    obtain ⟨pre', h1, h2⟩ := ladderArith_at (codes := Params.deployedCodes q.layout.stackLog q.rate)
      _ 0 0 q.pt.k hd.2.2.2.2.2.1 hlv hn
    simp only [zero_add] at h1 h2
    have hκ : (q.code q.pt.k).κ = next.fold + (q.code (q.pt.k + 1)).κ := by
      show (Params.deployedCodes q.layout.stackLog q.rate q.pt.k).κ =
        next.fold + (Params.deployedCodes q.layout.stackLog q.rate (q.pt.k + 1)).κ
      omega
    have hεq := levelEps_query_le (codes := Params.deployedCodes q.layout.stackLog q.rate)
      (l₀ :: rest) 0 q.pt.k hlv hn
    simp only [zero_add] at hεq
    by_cases hsep : OodSep (q.code (q.pt.k + 1)) (listedO (q.pt.k + 1) (commits h)
      (q.code (q.pt.k + 1)).n) (rowsOf next.fold (laneO (q.pt.k + 1) (commits h)
        (q.code (q.pt.k + 1)).n)) z
    · have hb := escRet_queryFrag_unsupported_le (q.code q.pt.k) (q.code (q.pt.k + 1)) hκ
        q.pt.level.queries q.pt.k h hW (listedO q.pt.k (commits h) (q.code q.pt.k).n) hΛ
        (listedO (q.pt.k + 1) (commits h) (q.code (q.pt.k + 1)).n)
        (rowsOf next.fold (laneO (q.pt.k + 1) (commits h) (q.code (q.pt.k + 1)).n))
        (foldedWord q.pt.k (commits h) (q.code q.pt.k) q.pt.r.2)
        (runW (Doom.batchedW q.claims q.batching) laneBits q.pt.r.1) q.pt.r.1.target z y hsep
        (fun g _ ↦ ¬ q.Passes (commits h) g) ?_
      · calc (2 : ℝ≥0∞)⁻¹ ^ Whir.queryGrindingBits *
              escRet (fun g _ ↦ ¬ q.Passes (commits h) g) h []
                (queryFrag ((q.code q.pt.k).κ + (q.code q.pt.k).R) q.pt.level.queries q.pt.k)
            ≤ (2 : ℝ≥0∞)⁻¹ ^ Whir.queryGrindingBits *
                eQuery (q.code q.pt.k) (q.code (q.pt.k + 1)) q.pt.level.queries := by gcongr
          _ ≤ _ := hεq
          _ ≤ _ := hε
      · intro qs lam hr hlen hl hno hpass
        simp only [QueryPoint.Passes, hpre] at hpass
        obtain ⟨-, V, hV, hns, heq⟩ := hpass
        rw [glueMid_runW, glueMid_target, hκ0] at heq
        have henf := enfOf_eq (P := q.code q.pt.k) (cs := commits h) (i := q.pt.k) q.pt.r.2 hlf qs
          hr (fun q' hq' ↦ by rw [hword]; exact hl q' hq') lam
        rw [hword] at henf
        rw [henf] at heq
        clear henf hεq h1 h2 hΛ hsep hW
        revert hno hκ V
        generalize q.code q.pt.k = P
        generalize q.code (q.pt.k + 1) = P'
        intro hκ hno V hV hns heq
        exact hno V hV (fun hsup ↦ hns ⟨hκ, hsup⟩) heq
    · have h0 : escRet (fun g _ ↦ ¬ q.Passes (commits h) g) h []
          (queryFrag ((q.code q.pt.k).κ + (q.code q.pt.k).R) q.pt.level.queries q.pt.k) = 0 := by
        have hall : ∀ g, ¬ q.Passes (commits h) g := by
          intro g hpass
          simp only [QueryPoint.Passes, hpre] at hpass
          exact hsep hpass.1
        unfold escRet
        simp only [hall, not_false_eq_true, ↓reduceIte]
        exact retExp_zero _ _ _
      rw [h0, mul_zero]
      exact zero_le
  · -- the last level
    have hl := hfin res hpre
    rw [hlev] at hl
    have hεf := levelEps_final_le (codes := Params.deployedCodes q.layout.stackLog q.rate)
      (l₀ :: rest) 0 q.pt.k hlv hl
    simp only [zero_add] at hεf
    by_cases hns : Supported (q.code q.pt.k) (listedO q.pt.k (commits h) (q.code q.pt.k).n)
      (foldedWord q.pt.k (commits h) (q.code q.pt.k) q.pt.r.2)
      (runW (Doom.batchedW q.claims q.batching) laneBits q.pt.r.1) q.pt.r.1.target (resMsg res)
    · have h0 : escRet (fun g _ ↦ ¬ q.Passes (commits h) g) h []
          (queryFrag ((q.code q.pt.k).κ + (q.code q.pt.k).R) q.pt.level.queries q.pt.k) = 0 := by
        have hall : ∀ g, ¬ q.Passes (commits h) g := by
          intro g hpass
          simp only [QueryPoint.Passes, hpre] at hpass
          exact hpass.1 hns
        unfold escRet
        simp only [hall, not_false_eq_true, ↓reduceIte]
        exact retExp_zero _ _ _
      rw [h0, mul_zero]
      exact zero_le
    · have hb := escRet_queryFrag_unsupported_final_le (q.code q.pt.k) q.pt.level.queries q.pt.k h
        hW _ hΛ (foldedWord q.pt.k (commits h) (q.code q.pt.k) q.pt.r.2)
        (runW (Doom.batchedW q.claims q.batching) laneBits q.pt.r.1) q.pt.r.1.target (resMsg res)
        hns (fun g _ ↦ ¬ q.Passes (commits h) g) ?_
      · calc (2 : ℝ≥0∞)⁻¹ ^ Whir.queryGrindingBits *
              escRet (fun g _ ↦ ¬ q.Passes (commits h) g) h []
                (queryFrag ((q.code q.pt.k).κ + (q.code q.pt.k).R) q.pt.level.queries q.pt.k)
            ≤ (2 : ℝ≥0∞)⁻¹ ^ Whir.queryGrindingBits *
                eQueryFinal (q.code q.pt.k) q.pt.level.queries := by gcongr
          _ ≤ _ := hεf
          _ ≤ _ := hε
      · intro qs lam hr hlen hl' hne hpass
        simp only [QueryPoint.Passes, hpre] at hpass
        obtain ⟨-, heq⟩ := hpass
        refine hne ?_
        simp only [glueFin_runW, glueFin_target, hκ0] at heq
        have henf := enfOf_eq (P := q.code q.pt.k) (cs := commits h) (i := q.pt.k) q.pt.r.2 hlf qs
          hr (fun q' hq' ↦ by rw [hword]; exact hl' q' hq') lam
        rw [hword] at henf
        rw [henf] at heq
        exact heq

/-! ## The group bound -/

/-- **The doom of a proof's challenge groups escapes rarely**: at every reachable boundary at
which it holds, the group's escape, discounted by the proof of work before the group, is at most
`2^-128`. -/
theorem proofDoom_group {h : List Ev} {p : VerifierProgram Bool}
    (hr : (programOf prog input).Reachable h) (hb : Boundary h)
    (ha : (programOf prog input).after h = some p) (hD : ProofDoom prog input h) :
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * esc (ProofDoom prog input) h p ≤
      (2 : ℝ≥0∞)⁻¹ ^ 128 := by
  have hcongr : esc (ProofDoom prog input) h p = esc (fun h' ↦ ¬ BadEnd prog input h h') h p :=
    esc_congr_ends p h fun l q hl hq hm ↦ proofDoom_end_iff prog input hb ha hD hl hq hm
  rw [hcongr]
  by_cases hQ : ∃ q, queryPoint prog input h = some q ∧ q.Shaped (commits h)
  · obtain ⟨q, hq, hs⟩ := hQ
    obtain ⟨cont, hc, hm⟩ := queryPoint_after prog input hq
    rw [ha] at hc
    cases hc
    obtain ⟨c, hc⟩ := queryPoint_grind prog input hq
    have hgb : grindBits h = Whir.queryGrindingBits := by
      rw [hc, grindBits_append_grind]
    have hle : esc (fun h' ↦ ¬ BadEnd prog input h h') h (q.frag.bind cont) ≤
        escRet (fun g _ ↦ ¬ q.Passes (commits h) g) h [] q.frag := by
      have := esc_bind_le_escRet (p₀ := q.frag) hm (fun h' ↦ ¬ BadEnd prog input h h')
        (fun g _ ↦ ¬ q.Passes (commits h) g) h ?_ q.frag [] (Whir.Sound.noMoves_queryFrag _ _ _)
        (by simp [VerifierProgram.after])
      · simpa using this
      · intro l a hl hbad
        simp only [not_not] at hbad ⊢
        rcases hbad with hbc | ⟨q', hq', -, l', g', he, hl', hp'⟩
        · obtain ⟨rows, hrows⟩ := Density.mustOpen_queryFrag _ _ _ l a hl
          exact absurd ⟨rows, by simpa using hrows⟩ hbc.2.1
        · rw [hq] at hq'
          cases hq'
          obtain rfl := List.append_cancel_left he
          rw [hl] at hl'
          cases hl'
          exact hp'
    have hgb' : min (grindBits h) 64 = Whir.queryGrindingBits := by
      rw [hgb]; decide
    rw [hgb']
    calc _ ≤ (2 : ℝ≥0∞)⁻¹ ^ Whir.queryGrindingBits *
          escRet (fun g _ ↦ ¬ q.Passes (commits h) g) h [] q.frag := by gcongr
      _ ≤ _ := escRet_passes_le prog input hq hs
  · have hbs : esc (fun h' ↦ ¬ BadEnd prog input h h') h p = badShare prog input h p := by
      unfold badShare
      congr 1
      funext h'
      simp only [BadEnd, QueryPassEnd, eq_iff_iff]
      constructor
      · intro hn hbc; exact hn (Or.inl hbc)
      · rintro hn (hbc | ⟨q, hq, hs, -⟩)
        · exact hn hbc
        · exact hQ ⟨q, hq, hs⟩
    rw [hbs]
    exact badChallenges_rare prog input h p hr hb ha

end
end Recursion
