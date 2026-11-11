/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.Count
public import LeanVmSecurity.Compiled.ErrorLevels

/-! Every WHIR column-query key is the challenge drawn right after a 17-bit grinding nonce. A
presentation is labeled by the column-query flags of its ranks when each flagged challenge directly
follows a 17-bit grind; the production presentation is labeled by its authored error table. -/

set_option autoImplicit false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace LeanVmSecurity.Compiled
open LeanVmSecurity.Field LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs StateRestoration

/-- The grinding bits of the nonce immediately before the challenge a key ends at, if any. -/
def Presentation.keyGrind : {original : Protocol} → (presentation : Presentation original) →
    Prefix PUnit (compiledCoin Commit.Digest presentation.coin) → Option ℕ → Option ℕ
  | _, .refine wire _, pre, before => wire.keyGrind pre before
  | _, .done, pre, _ => nomatch pre
  | _, @Presentation.sender _ _ _ _ next, pre, _ => (next pre.1).keyGrind pre.2 none
  | _, @Presentation.reveal _ _ _ _ _ next, pre, _ => next.keyGrind pre.2 none
  | _, @Presentation.merkle _ _ _ _ _ next, pre, _ => next.keyGrind pre.2 none
  | _, @Presentation.announce _ _ _ _ _ next, pre, _ => (next pre.1).keyGrind pre.2 none
  | _, .grind bits next, pre, _ => next.keyGrind pre.2 (some bits)
  | _, @Presentation.challenge _ _ _ _ _ _ _ _ next, pre, before => match pre with
      | .inl _ => before
      | .inr pair => next.keyGrind pair.2 none

/-- Every challenge flagged in rank order directly follows a 17-bit grind. -/
def Presentation.Labeled : {original : Protocol} → Presentation original → List Bool → Option ℕ → Prop
  | _, .refine wire _, labels, before => wire.Labeled labels before
  | _, .done, labels, _ => labels = []
  | _, @Presentation.sender _ _ _ _ next, labels, _ => ∀ move, (next move).Labeled labels none
  | _, @Presentation.reveal _ _ _ _ _ next, labels, _ => next.Labeled labels none
  | _, @Presentation.merkle _ _ _ _ _ next, labels, _ => next.Labeled labels none
  | _, @Presentation.announce _ _ _ _ _ next, labels, _ => ∀ move, (next move).Labeled labels none
  | _, .grind bits next, labels, _ => next.Labeled labels (some bits)
  | _, @Presentation.challenge _ _ _ _ _ _ _ _ next, labels, before =>
      ∃ label rest, labels = label :: rest ∧ (label = true → before = some 17) ∧ next.Labeled rest none

/-- A flagged rank's key follows a 17-bit grind. -/
theorem Presentation.Labeled.keyGrind {original : Protocol} (presentation : Presentation original)
    (labels : List Bool) (before : Option ℕ) (labeled : presentation.Labeled labels before)
    (pre : Prefix PUnit (compiledCoin Commit.Digest presentation.coin))
    (flagged : labels[prefixRank presentation.coin pre]? = some true) :
    presentation.keyGrind pre before = some 17 := by
  induction presentation generalizing labels before with
  | refine wire projection ih => exact ih labels before labeled pre flagged
  | done => exact nomatch pre
  | sender encode next ih => exact ih pre.1 labels none (labeled pre.1) pre.2 flagged
  | reveal encode next ih => exact ih labels none labeled pre.2 flagged
  | merkle layout next ih => exact ih labels none labeled pre.2 flagged
  | announce encode valid next ih => exact ih pre.1 labels none (labeled pre.1) pre.2 flagged
  | grind bits next ih => exact ih labels (some bits) labeled pre.2 flagged
  | challenge move shape draw next ih =>
      obtain ⟨label, rest, rfl, grinds, labeled⟩ := labeled
      match pre with
      | .inl _ =>
          change some label = some true at flagged
          exact grinds (Option.some.inj flagged)
      | .inr pair =>
          change (label :: rest)[prefixRank next.coin pair.2 + 1]? = some true at flagged
          rw [List.getElem?_cons_succ] at flagged
          exact ih rest none labeled pair.2 flagged

/-- A counted presentation is labeled by all-false flags. -/
theorem Presentation.Counted.labeled {original : Protocol} (presentation : Presentation original)
    {count : ℕ} (counted : presentation.Counted count) (before : Option ℕ) :
    presentation.Labeled (List.replicate count false) before := by
  induction presentation generalizing count before with
  | refine wire projection ih => exact ih counted before
  | done =>
      change List.replicate count false = []
      rw [show count = 0 from counted, List.replicate_zero]
  | sender encode next ih => exact fun move => ih move (counted move) none
  | reveal encode next ih => exact ih counted none
  | merkle layout next ih => exact ih counted none
  | announce encode valid next ih => exact fun move => ih move (counted move) none
  | grind bits next ih => exact ih counted (some bits)
  | challenge move shape draw next ih =>
      obtain ⟨rest, rfl, counted⟩ := counted
      exact ⟨false, List.replicate rest false, rfl, nofun, ih counted none⟩

/-- Labels concatenate under sequential composition with a suffix labeled after any move. -/
theorem Presentation.Labeled.append {first second : Protocol} (presentation : Presentation first)
    (suffix : Presentation second) {labels suffixLabels : List Bool} {before : Option ℕ}
    (labeled : presentation.Labeled labels before)
    (suffixLabeled : ∀ before, suffix.Labeled suffixLabels before) :
    (presentation.append suffix).Labeled (labels ++ suffixLabels) before := by
  induction presentation generalizing labels before with
  | refine wire projection ih => exact ih labeled
  | done =>
      change labels = [] at labeled
      subst labeled
      exact suffixLabeled before
  | sender encode next ih => exact fun move => ih move (labeled move)
  | reveal encode next ih => exact ih labeled
  | merkle layout next ih => exact ih labeled
  | announce encode valid next ih => exact fun move => ih move (labeled move)
  | grind bits next ih => exact ih labeled
  | challenge move shape draw next ih =>
      obtain ⟨label, rest, rfl, grinds, labeled⟩ := labeled
      exact ⟨label, rest ++ suffixLabels, rfl, grinds, ih labeled⟩

/-- WHIR scalar rounds prepend unflagged ranks. -/
theorem whirRounds_labeled {tail : Protocol} (suffix : Presentation tail) {labels : List Bool}
    (labeled : ∀ before, suffix.Labeled labels before) (rounds : ℕ) (before : Option ℕ) :
    (whirRounds suffix rounds).Labeled (List.replicate rounds false ++ labels) before := by
  induction rounds generalizing before with
  | zero => exact labeled before
  | succ rounds ih =>
      exact fun _ => ⟨false, List.replicate rounds false ++ labels, by
        rw [List.replicate_succ, List.cons_append], nofun, ih none⟩

/-- Whether an authored challenge is a WHIR column query. -/
def isColumnQuery : Compose.Challenge → Bool
  | .whirQueries _ => true
  | _ => false

/-- The column-query flags of a list of error rows. -/
def queryLabels (rows : List Compose.ErrorRow) : List Bool := rows.map fun row => isColumnQuery row.challenge

set_option smartUnfolding true in
/-- The WHIR presentation is labeled by its error rows' column-query flags. -/
theorem whirPresentation_labeled {n : ℕ} (schedule : Whir.Schedule K n)
    (security : Whir.SecurityParameters schedule) (claims level : ℕ) (before : Option ℕ) :
    (whirPresentation schedule).Labeled (queryLabels (Compose.whirErrorRows schedule security claims level))
      before := by
  change (whirWirePresentation schedule).Labeled _ before
  induction schedule generalizing claims level before with
  | last lanes tail encoding queries =>
      have close : ∀ before, (whirRounds .done tail).Labeled (List.replicate tail false) before := by
        intro before
        simpa only [List.append_nil] using
          whirRounds_labeled (labels := []) Presentation.done (fun _ => rfl) tail before
      have rows : queryLabels (Compose.whirErrorRows (.last lanes tail encoding queries) security claims level) =
          false :: (List.replicate lanes false ++ true :: false :: List.replicate tail false) := by
        simp only [List.append_assoc, queryLabels, Compose.whirErrorRows, List.map_append, List.map_cons, List.map_map,
          isColumnQuery, Function.comp_def, List.map_const', List.length_range,
          List.cons_append, List.nil_append]
      rw [rows]
      refine ⟨false, _, rfl, nofun, ?_⟩
      apply whirRounds_labeled (labels := true :: false :: List.replicate tail false)
      intro _ _ _
      refine ⟨true, _, rfl, fun _ => rfl, ?_⟩
      exact ⟨false, _, rfl, nofun, close none⟩
  | more lanes encoding queries rest ih =>
      have rows : queryLabels (Compose.whirErrorRows (.more lanes encoding queries rest) security claims level) =
          false :: (List.replicate lanes false ++ false :: true ::
            queryLabels (Compose.whirErrorRows rest security.2 (queries + 2) (level + 1))) := by
        simp only [List.append_assoc, queryLabels, Compose.whirErrorRows, List.map_append, List.map_cons, List.map_map,
          isColumnQuery, Function.comp_def, List.map_const', List.length_range,
          List.cons_append, List.nil_append]
      rw [rows]
      refine ⟨false, _, rfl, nofun, ?_⟩
      apply whirRounds_labeled (labels := false :: true ::
        queryLabels (Compose.whirErrorRows rest security.2 (queries + 2) (level + 1)))
      intro _ _
      refine ⟨false, _, rfl, nofun, ?_⟩
      intro _ _
      exact ⟨true, _, rfl, fun _ => rfl, ih security.2 (queries + 2) (level + 1) none⟩

/-- No bus row is a column query. -/
theorem busErrorRows_rows (list : ℝ) : (radices : List ℕ) → (used layer : ℕ) →
    ∀ row ∈ Compose.busErrorRows list radices used layer, ∀ level, row.challenge ≠ .whirQueries level
  | [], _, _ => by simp only [Compose.busErrorRows, List.not_mem_nil, false_imp_iff, implies_true]
  | radix :: rest, used, layer => by
    simp only [Compose.busErrorRows, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map,
      List.mem_range, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨⟨⟨nofun, fun _ _ => nofun⟩, fun _ _ => nofun⟩, busErrorRows_rows list rest _ _⟩

/-- No outer row is a column query. -/
theorem outerErrorRows_rows (prog : Semantics.Program) (layout : Layout) (packs : ℕ) (list : ℝ) :
    ∀ row ∈ Compose.outerErrorRows prog layout packs list, ∀ level, row.challenge ≠ .whirQueries level := by
  simp only [Compose.outerErrorRows, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map,
    List.mem_range, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨⟨⟨⟨⟨nofun, busErrorRows_rows list _ 0 0⟩, nofun⟩, fun _ _ => nofun⟩, nofun⟩, ?_⟩,
    fun _ _ => nofun⟩
  intro row member
  obtain ⟨step, -, found⟩ := List.mem_filterMap.mp member
  cases step with
  | message _ => cases found
  | challenge kind => cases found; exact nofun

/-- The outer rows carry no column-query flag. -/
theorem outerErrorRows_labels (prog : Semantics.Program) (layout : Layout) (packs : ℕ) (list : ℝ) :
    queryLabels (Compose.outerErrorRows prog layout packs list) =
      List.replicate (Compose.outerErrorRows prog layout packs list).length false := by
  rw [List.eq_replicate_iff]
  refine ⟨by simp only [queryLabels, List.length_map], fun label member => ?_⟩
  obtain ⟨row, rowMember, rfl⟩ := List.mem_map.mp member
  have notQuery := (outerErrorRows_rows prog layout packs list row rowMember)
  cases challenge : row.challenge <;> simp only [isColumnQuery]
  exact absurd challenge (notQuery _)

/-- The production presentation is labeled by its error table's column-query flags. -/
theorem presentation_labeled {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) :
    (presentation params).Labeled
      (queryLabels (Compose.errorTable prog params.layout p params.schedule params.security
        Compose.openingClaimBound)) none := by
  intro _
  change ((outerPresentation prog params.layout p).append (whirPresentation params.schedule)).Labeled _ none
  rw [Compose.errorTable, queryLabels, List.map_append, ← queryLabels, ← queryLabels,
    outerErrorRows_labels, outerRankCount_eq _ _ _ (Compose.initialListBound params.schedule params.security) |>.symm]
  apply Presentation.Labeled.append
  · rw [outerRankCount_eq _ _ _ (Compose.initialListBound params.schedule params.security)]
    exact Presentation.Counted.labeled _
      (outerPresentation_counted prog params.layout p (Compose.initialListBound params.schedule params.security)) none
  · exact whirPresentation_labeled params.schedule params.security Compose.openingClaimBound 0

/-- Every column-query key of a family follows a 17-bit grinding nonce. -/
theorem Indexed.columnQuery_keyGrind {S : Type} (family : Indexed.Family S)
    (key : WitnessRandomOracle.ChallengeKey (Com := Commit.Digest) (Indexed.coin family))
    (query : Indexed.ColumnQuery family key) :
    (presentation (family.params key.1)).keyGrind key.2 none = some 17 := by
  obtain ⟨level, challenge⟩ := query
  apply Presentation.Labeled.keyGrind _ _ none (presentation_labeled (family.params key.1))
  unfold Indexed.keyChallenge errorChallenges at challenge
  rw [List.getElem?_map] at challenge
  unfold queryLabels
  rw [List.getElem?_map]
  obtain ⟨row, found, rowChallenge⟩ := Option.map_eq_some_iff.mp challenge
  change (Option.map _ (Compose.errorTable _ _ _ _ _ _)[prefixRank (Indexed.coin family key.1) key.2]?) = _
  rw [found]
  simp only [Option.map_some, rowChallenge, isColumnQuery]

end LeanVmSecurity.Compiled
