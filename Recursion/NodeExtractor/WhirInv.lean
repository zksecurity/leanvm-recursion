/-
  Recursion.NodeExtractor.WhirInv

  What the verifier's moves keep of the state, what they return, and the shapes of the ladders.
-/

module

public import Recursion.NodeExtractor.ArithCost

/-!
# The moves' invariants and the ladders' shapes

* `Inv L s`: the sponge holds at most four waiting scalars (`StateOk`), the roots have heights at
  most `64` and widths at most `64` (`RootsOk 64`), the openings left have leaf indices of at most
  `L` limbs (`OpeningsOk L`); every move keeps it, a root read adds one root (`commitS_inv`), the
  rest keep the roots (`*_inv`).
* What the moves return: the query positions are below `2^64` and at most as many as asked
  (`sampleQueriesS_lt`, `length_sampleQueriesS_le`); an opening returns one row of the root's width
  per position (`queryS_inv`).
* `LadderOk μ levels`: at most six levels, folds at most `6`, the deeper levels' folds at most `4`,
  rate exponents at most `20`, at most `226` positions, the folds summing to at most `μ` and leaving
  at most `5` variables. Every ladder of a stack of at most `2^30` rows has it (`ladderOk_of_ladder`,
  decided over the shapes).
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Parameters
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## The state's invariant -/

/-- **The state's invariant**: the sponge's, the roots' shapes, the leaf indices' limbs. -/
def Inv (L : ℕ) (s : VerifierProgramState) : Prop :=
  StateOk s ∧ RootsOk 64 s ∧ OpeningsOk L s

theorem readS_inv {L : ℕ} {s : VerifierProgramState} (h : Inv L s) {r : E × VerifierProgramState}
    (hr : readS s = some r) : Inv L r.2 ∧ r.2.roots = s.roots := by
  have hok := readS_ok h.1 hr
  unfold readS at hr
  split at hr
  · simp at hr
  · obtain rfl := Option.some.inj hr
    exact ⟨⟨hok, h.2.1, h.2.2⟩, rfl⟩

theorem readNS_inv : ∀ (n : ℕ) {L : ℕ} {s : VerifierProgramState}, Inv L s →
    ∀ {r : List E × VerifierProgramState}, readNS n s = some r → Inv L r.2 ∧ r.2.roots = s.roots
  | 0, L, s, h, r, hr => by simp only [readNS, Option.some.injEq] at hr; subst hr; exact ⟨h, rfl⟩
  | n + 1, L, s, h, r, hr => by
    simp only [readNS] at hr
    obtain ⟨r1, h1, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
    obtain ⟨i1, e1⟩ := readS_inv h h1
    obtain ⟨i2, e2⟩ := readNS_inv n i1 ht
    exact ⟨i2, e2.trans e1⟩

theorem sampleS_roots (s : VerifierProgramState) : (sampleS s).2.roots = s.roots := by
  simp only [sampleS]

theorem sampleS_openings (s : VerifierProgramState) : (sampleS s).2.openings = s.openings := by
  simp only [sampleS]

theorem sampleS_inv {L : ℕ} {s : VerifierProgramState} (h : Inv L s) :
    Inv L (sampleS s).2 ∧ (sampleS s).2.roots = s.roots := by
  refine ⟨⟨sampleS_ok h.1, ?_, ?_⟩, sampleS_roots s⟩
  · intro r hr; rw [sampleS_roots] at hr; exact h.2.1 r hr
  · intro ph hph; rw [sampleS_openings] at hph; exact h.2.2 ph hph

theorem length_sampleNS : ∀ (n : ℕ) (s : VerifierProgramState), (sampleNS n s).1.length = n
  | 0, _ => rfl
  | n + 1, s => by simp only [sampleNS, List.length_cons, length_sampleNS n]

theorem sampleNS_inv : ∀ (n : ℕ) {L : ℕ} {s : VerifierProgramState}, Inv L s →
    Inv L (sampleNS n s).2 ∧ (sampleNS n s).2.roots = s.roots
  | 0, _, _, h => ⟨h, rfl⟩
  | n + 1, _, _, h => by
    obtain ⟨i1, e1⟩ := sampleS_inv h
    obtain ⟨i2, e2⟩ := sampleNS_inv n i1
    exact ⟨i2, e2.trans e1⟩

theorem roundPlainS_inv {L count : ℕ} {claim : E} {s : VerifierProgramState} (h : Inv L s)
    {r : List E × VerifierProgramState} (hr : roundPlainS count claim s = some r) :
    Inv L r.2 ∧ r.2.roots = s.roots := by
  unfold roundPlainS at hr
  obtain ⟨r1, h1, hr⟩ := Option.bind_eq_some_iff.1 hr
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
  obtain ⟨i1, e1⟩ := readS_inv h h1
  obtain ⟨i2, e2⟩ := readNS_inv _ i1 ht
  exact ⟨i2, e2.trans e1⟩

theorem roundPlainS_length {count : ℕ} {claim : E} {s : VerifierProgramState} (hc : 2 ≤ count)
    {r : List E × VerifierProgramState} (hr : roundPlainS count claim s = some r) :
    r.1.length = count := by
  unfold roundPlainS at hr
  obtain ⟨r1, h1, hr⟩ := Option.bind_eq_some_iff.1 hr
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
  have := readNS_length _ _ ht
  simp only [List.length_cons, this]
  omega

theorem grindS_inv {L bits : ℕ} {s : VerifierProgramState} (h : Inv L s) {s' : VerifierProgramState}
    (hr : grindS bits s = some s') : Inv L s' ∧ s'.roots = s.roots := by
  have hok := grindS_ok h.1 hr
  unfold grindS at hr
  split at hr
  · obtain rfl := Option.some.inj hr; exact ⟨h, rfl⟩
  · split at hr
    · simp at hr
    · rename_i n xs _
      rcases hq : squeezeK (absorbK s.sponge n dsPowNonce) with ⟨c, sp⟩
      simp only [hq] at hr
      split at hr
      · obtain rfl := Option.some.inj hr
        exact ⟨⟨hok, h.2.1, h.2.2⟩, rfl⟩
      · simp at hr

theorem sampleQueriesS_inv (depth : ℕ) : ∀ (n remaining : ℕ) {L : ℕ} {s : VerifierProgramState},
    Inv L s → Inv L (sampleQueriesS depth n remaining s).2 ∧
      (sampleQueriesS depth n remaining s).2.roots = s.roots
  | 0, _, _, _, h => ⟨h, rfl⟩
  | n + 1, remaining, L, s, h => by
    unfold sampleQueriesS
    split
    · exact ⟨h, rfl⟩
    · obtain ⟨i1, e1⟩ := sampleS_inv h
      obtain ⟨i2, e2⟩ := sampleQueriesS_inv depth n _ i1
      exact ⟨i2, e2.trans e1⟩

/-- **A root read keeps the invariant**, a root of height and width at most `64`. -/
theorem commitS_inv {L height width : ℕ} {s : VerifierProgramState} (h : Inv L s) (hh : height ≤ 64)
    (hw : width ≤ 64) {s' : VerifierProgramState} (hr : commitS height width s = some s') :
    Inv L s' ∧ s'.roots.length = s.roots.length + 1 := by
  have hok := commitS_ok h.1 hr
  obtain ⟨root, hroots⟩ := commitS_roots hr
  have ho : s'.openings = s.openings := by
    unfold commitS at hr
    split at hr
    · split at hr
      · obtain rfl := Option.some.inj hr; rfl
      · simp at hr
    · simp at hr
  refine ⟨⟨hok, fun r hr' ↦ ?_, fun ph hph ↦ h.2.2 ph (ho ▸ hph)⟩, by simp [hroots]⟩
  rw [hroots] at hr'
  rcases List.mem_append.1 hr' with hr' | hr'
  · exact h.2.1 r hr'
  · rw [List.mem_singleton.1 hr']; exact ⟨hh, hw⟩

theorem openAllS_rows (H : Bytes → Option Digest) (root : Digest) (height width : ℕ) :
    ∀ (ps : List ℕ) (os : List Opening) {rows : List (List K)},
      openAllS H root height width ps os = some rows →
      rows.length = ps.length ∧ ∀ row ∈ rows, row.length = width
  | [], _, rows, hr => by simp only [openAllS, Option.some.injEq] at hr; subst hr; simp
  | _ :: _, [], _, hr => by simp [openAllS] at hr
  | q :: qs, o :: os, rows, hr => by
    simp only [openAllS] at hr
    obtain ⟨ok, h1, hr⟩ := Option.bind_eq_some_iff.1 hr
    split at hr
    · obtain ⟨rest, h2, rfl⟩ := Option.map_eq_some_iff.1 hr
      obtain ⟨l2, w2⟩ := openAllS_rows H root height width qs os h2
      have hshape : shapeOk height width o = true := by
        unfold openOneS at h1
        split at h1
        · assumption
        · simp at h1; subst h1; simp_all
      simp only [shapeOk, lengthIs_eq, Bool.and_eq_true, decide_eq_true_eq] at hshape
      refine ⟨by simp [l2], fun row hrow ↦ ?_⟩
      rcases List.mem_cons.1 hrow with rfl | hrow
      · exact hshape.1
      · exact w2 row hrow
    · simp at hr

/-- **An opening returns one row of the root's width per position**, and keeps the invariant. -/
theorem queryS_inv (H : Bytes → Option Digest) {L : ℕ} {i : ℕ} {ps : List ℕ}
    {s : VerifierProgramState} (h : Inv L s) {r : List (List K) × VerifierProgramState}
    (hr : queryS H i ps s = some r) :
    Inv L r.2 ∧ r.2.roots = s.roots ∧ r.1.length = ps.length ∧ ∀ row ∈ r.1, row.length ≤ 64 := by
  unfold queryS at hr
  split at hr
  · rename_i root height width phase rest hroot hos
    obtain ⟨rows, h1, rfl⟩ := Option.map_eq_some_iff.1 hr
    unfold openPhaseS at h1
    split at h1
    · obtain ⟨hl, hw⟩ := openAllS_rows H root height width ps phase h1
      have hwid : width ≤ 64 := (h.2.1 _ (List.mem_of_getElem? hroot)).2
      refine ⟨⟨h.1, h.2.1, fun ph hph o ho ↦ h.2.2 ph (by rw [hos]; exact List.mem_cons_of_mem _ hph) o ho⟩,
        rfl, hl, fun row hrow ↦ (hw row hrow).trans_le hwid⟩
    · simp at h1
  · simp at hr

/-! ## What the query positions are -/

theorem mem_sampleQueriesS_lt (depth : ℕ) : ∀ (n remaining : ℕ) (s : VerifierProgramState),
    ∀ q ∈ (sampleQueriesS depth n remaining s).1, q < 2 ^ depth
  | 0, _, _, q, hq => by simp [sampleQueriesS] at hq
  | n + 1, remaining, s, q, hq => by
    unfold sampleQueriesS at hq
    split at hq
    · simp at hq
    · rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hq
        exact Nat.mod_lt _ (Nat.two_pow_pos _)
      · exact mem_sampleQueriesS_lt depth n _ _ q hq

theorem length_sampleQueriesS_le (depth : ℕ) : ∀ (n remaining : ℕ) (s : VerifierProgramState),
    (sampleQueriesS depth n remaining s).1.length ≤ remaining
  | 0, _, _ => by simp [sampleQueriesS]
  | n + 1, remaining, s => by
    unfold sampleQueriesS
    split
    · simp
    · have := length_sampleQueriesS_le depth n (remaining - min (192 / depth) remaining) (sampleS s).2
      simp only [List.length_append, List.length_map, List.length_range]
      omega

/-! ## The ladders' shapes -/

/-- **A ladder of bounded shape** for a stack of `2^μ` rows: at most six levels, folds at most `6`,
the deeper levels' folds at most `4`, rate exponents at most `20`, at most `226` positions, the folds
summing to at most `μ` and leaving at most `5` variables. -/
def LadderOk (μ : ℕ) (levels : List Whir.Level) : Prop :=
  levels.length ≤ 6 ∧ (∀ l ∈ levels, l.fold ≤ 6 ∧ l.logInvRate ≤ 20 ∧ l.queries ≤ 226) ∧
    (∀ l ∈ levels.tail, l.fold ≤ 4) ∧ (levels.map (·.fold)).sum ≤ μ ∧
    μ ≤ (levels.map (·.fold)).sum + 5

instance (μ : ℕ) (levels : List Whir.Level) : Decidable (LadderOk μ levels) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem ladderOk_table : ∀ μ < 31, ∀ R < 5,
    ((Whir.ladder μ R).map fun levels ↦ decide (LadderOk μ levels)).getD true = true := by
  decide +kernel

/-- **Every ladder of a stack of at most `2^30` rows has a bounded shape.** -/
theorem ladderOk_of_ladder {μ R : ℕ} {levels : List Whir.Level} (h : Whir.ladder μ R = some levels) :
    LadderOk μ levels := by
  have hadm : Whir.Admissible μ R := by
    by_contra hn
    simp [Whir.ladder, hn] at h
  have := ladderOk_table μ (by have := hadm.2.1; unfold Whir.maxLogStack at this; omega) R
    (by have := hadm.2.2.2; omega)
  rw [h] at this
  simpa using this

end

end Recursion.NodeExtractor
