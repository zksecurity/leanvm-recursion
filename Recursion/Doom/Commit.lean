/-
  Recursion.Doom.Commit

  The executable doom of the stack's root decides leanVM's.
-/

module

public import RecursionStatement.Doom.Commit
public import Recursion.Doom.Rules
public import LeanVM.Protocol.Extraction.Prune
public import LeanVM.Protocol.EndToEnd.Sound.Extractor

/-!
# The stack's root

* `mem_candList`: at the deployed shapes, the computed candidates are `Candidates` at the Johnson
  threshold (leanVM's `candidates_subset_decodeStacks`, `mem_candidates`, `candidates_of_values`).
* `sizesOf_verifierLayout`: the sizes are read back from the verifier's layout; `sizesOf_good`: an
  announced value's sizes are the computed ones, the choice of `bodySpec`.
* `ListsC`, `ListsStacks`: a list source holding exactly a family of candidates, a source of
  candidates holding exactly the candidates at `thrOf` (`listsStacks_stackCands`), hence `Cs` at the
  first word (`listsC_firstCandsWith`).
* `commitDoomB_iff`, `stackShapeB_iff`, `commitPostB_iff`: the commitment's doom, the stack's shape
  on partly shaped words, and their conjunction; `decides_commitSpec`: the stack's root; at Keccak's
  segments (`deployedSegments`), where the relation of the stack's root is leanVM's.
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Sound

@[expose] public section

/-! ## Candidates -/

/-- **A candidate agrees on enough listed columns**: the listed agreement of a candidate has at
least the threshold's columns. -/
theorem le_card_listedAgreement {μ R A : ℕ} {W : Word} {q : Column μ}
    (hq : q ∈ Candidates μ R A W) : A ≤ (listedAgreement R W q.values).card := by
  obtain ⟨S, hS, hl, hag⟩ := hq
  refine hS.trans ?_
  rw [← Finset.card_map Fin.valEmbedding]
  refine Finset.card_le_card fun v hv ↦ ?_
  obtain ⟨v, hvS, rfl⟩ := Finset.mem_map.mp hv
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr v.isLt, fun u ↦ ?_⟩,
    hl v hvS⟩
  have h : laneOf W u v = ofK (Extraction.encode (μ := μ) q.values u v) :=
    (hag v hvS u).trans (Sound.encode_eq q u v)
  exact ofK_injective h

/-- **Enough listed agreement makes a candidate.** -/
theorem candidate_of_listedAgreement {μ R A : ℕ} {W : Word} {q : Vector K (2 ^ μ)}
    (hq : A ≤ (listedAgreement R W q).card) : (⟨q⟩ : Column μ) ∈ Candidates μ R A W := by
  let S : Finset (Fin (2 ^ (μ - laneBits + R))) :=
    Finset.univ.filter fun v ↦ (v : ℕ) ∈ listedAgreement R W q
  refine ⟨S, hq.trans ?_, fun v hv ↦ ?_, fun v hv u ↦ ?_⟩
  · rw [← Finset.card_map Fin.valEmbedding]
    refine Finset.card_le_card fun v hv ↦ ?_
    have hlt : v < 2 ^ (μ - laneBits + R) :=
      Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
    exact Finset.mem_map.mpr ⟨⟨v, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
  · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hv).2).2
  · have h := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).2).1).2 u
    refine Eq.trans ?_ (Sound.encode_eq (R := R) ⟨q⟩ u v).symm
    exact congrArg ofK h

/-- **The computed candidates are the candidates at the Johnson threshold**, at the deployed
shapes. -/
theorem mem_candList {μ R : ℕ} (hμ : 16 ≤ μ ∧ μ ≤ 30) (hR : 1 ≤ R ∧ R ≤ 4) (W : Word)
    (q : Column μ) : q ∈ candList μ R W ↔ q ∈ Candidates μ R (Extraction.johnsonThreshold μ R) W := by
  obtain ⟨q⟩ := q
  simp only [candList, List.mem_map, List.mem_filter, decide_eq_true_eq, Column.mk.injEq]
  constructor
  · rintro ⟨v, ⟨-, hv⟩, rfl⟩
    exact candidate_of_listedAgreement hv
  · intro hq
    have hv : q ∈ Extraction.Candidates μ R (Extraction.johnsonThreshold μ R) W :=
      Sound.mem_candidates hq le_rfl
    have hd := Extraction.PruneProofs.candidates_subset_decodeStacks hμ hR W hv
    simp only [Set.mem_ofPred_eq] at hd
    exact ⟨q, ⟨hd, le_card_listedAgreement hq⟩, rfl⟩

theorem admissible_bounds {μ R : ℕ} (h : Whir.Admissible μ R) : (16 ≤ μ ∧ μ ≤ 30) ∧ 1 ≤ R ∧ R ≤ 4 :=
  ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩

/-- At an admissible shape, `thrOf` is the Johnson threshold. -/
theorem thrOf_eq {μ R : ℕ} (h : Whir.Admissible μ R) : thrOf μ R = Extraction.johnsonThreshold μ R := by
  obtain ⟨level, rest, hc⟩ := Sound.exists_ladder h
  exact thrOf_eq_johnsonThreshold h hc

/-- **The computed candidates are the candidates at `thrOf`**, at an admissible shape. -/
theorem mem_candList_thrOf {μ R : ℕ} (h : Whir.Admissible μ R) (W : Word) (q : Column μ) :
    q ∈ candList μ R W ↔ q ∈ Candidates μ R (thrOf μ R) W := by
  rw [thrOf_eq h]
  exact mem_candList (admissible_bounds h).1 (admissible_bounds h).2 W q

/-! ## Sizes -/

theorem logMemory_verifierLayout (prog : LeanIsaProgram) (s : Sizes) :
    (verifierLayout prog s).logMemory = s.logMem := rfl

theorem rowsOf_verifierLayout (prog : LeanIsaProgram) (s : Sizes) (t : Fin 6) :
    rowsOf (verifierLayout prog s) t = s.rows t := by
  rw [rowsOf, Complete.layout_push]
  obtain ⟨b, hb, ho, -⟩ := exists_pushBlock s t
  have hex : ((Complete.pushBlocks s).find? fun b ↦ decide (b.owner = t.val)).isSome := by
    rw [List.find?_isSome]
    exact ⟨b, hb, decide_eq_true ho⟩
  obtain ⟨b', hf⟩ := Option.isSome_iff_exists.mp hex
  rw [hf]
  have hm := List.mem_of_find?_eq_some hf
  have ho' : b'.owner = t.val := by simpa using List.find?_some hf
  exact rows_of_mem_pushBlocks s hm t ho'

/-- **The sizes are read back from the verifier's layout.** -/
theorem sizesOf_verifierLayout (prog : LeanIsaProgram) (s : Sizes) :
    sizesOf (verifierLayout prog s) = some s := by
  have hpos : 0 < (verifierLayout prog s).logMemory := s.logMem_pos
  simp only [sizesOf, hpos, ↓reduceDIte]
  obtain ⟨m, hm, r⟩ := s
  congr
  funext t
  exact rowsOf_verifierLayout prog ⟨m, hm, r⟩ t

/-- **An announced value's sizes are the computed ones.** -/
theorem sizesOf_good {prog : LeanIsaProgram} {a : Verifier.Layout × ℕ} {s : Sizes}
    (h : Good prog a s) : sizesOf a.1 = some s := by
  rw [h.1]
  exact sizesOf_verifierLayout prog s

/-! ## Sources of candidates -/

/-- The list `cl h` holds exactly the candidates `C h`. -/
def ListsC {β : Type} (cl : List Ev → List β) (C : List Ev → Set β) : Prop :=
  ∀ h q, q ∈ cl h ↔ q ∈ C h

/-- **A source listing the candidates**: at every admissible shape, `cands s ρ W` holds exactly
the candidates of `W` at the threshold `thrOf`. -/
def ListsStacks (prog : LeanIsaProgram) (cands : CandSource prog) : Prop :=
  ∀ (s : Sizes) (ρ : ℕ), Whir.Admissible (verifierLayout prog s).stackLog ρ → ∀ W q,
    q ∈ cands s ρ W ↔
      q ∈ Candidates (verifierLayout prog s).stackLog ρ (thrOf (verifierLayout prog s).stackLog ρ) W

/-- **The computed candidates list the candidates.** -/
theorem listsStacks_stackCands (prog : LeanIsaProgram) : ListsStacks prog (stackCands prog) :=
  fun _ _ hw W q ↦ mem_candList_thrOf hw W q

theorem castColumn_symm_cast {a b : ℕ} (h : a = b) (q : Column a) :
    castColumn h.symm (castColumn h q) = q := by
  subst h; rfl

theorem castColumn_cast_symm {a b : ℕ} (h : a = b) (q : Column b) :
    castColumn h (castColumn h.symm q) = q := by
  subst h; rfl

/-- **A listing source lists `Cs`** at the history's first word. -/
theorem listsC_firstCandsWith {prog : LeanIsaProgram} {cands : CandSource prog}
    (hc : ListsStacks prog cands) {s : Sizes} {ρ : ℕ}
    (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ) :
    ListsC (firstCandsWith (cands s ρ)) (Cs prog s ρ) := by
  intro h q
  rcases hW : firstWord h with _ | W
  · simp [firstCandsWith, Cs, candsL, hW]
  · simp only [firstCandsWith, hW]
    rw [cs_eq prog s ρ hW]
    exact hc s ρ hw W q

/-! ## The commitment's doom -/

/-- **`CommitDoom`, decided**, at sizes `s` with an admissible stack, from a listing source. -/
theorem commitDoomB_iff (prog : LeanIsaProgram) (input : PublicInput) {cands : CandSource prog}
    (hc : ListsStacks prog cands) {s : Sizes} {ρ : ℕ}
    (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ) (h : List Ev) :
    commitDoomB deployedSegments prog input cands (verifierLayout prog s, ρ) h = true ↔
      CommitDoom prog input thrOf (verifierLayout prog s, ρ) h := by
  have e := stackLog_verifierLayout prog s
  simp only [commitDoomB, sizesOf_verifierLayout, Bool.and_eq_true, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨W, hW⟩, hq⟩
    refine ⟨s, W, rfl, hW, fun q hq' ↦ ?_⟩
    have H := hq (castColumn e.symm q) (by
      simp only [firstCandsWith, hW]
      rw [hc s ρ hw W, ← mem_candidates_castColumn e, castColumn_cast_symm]
      exact hq')
    rwa [toI, castColumn_cast_symm] at H
  · rintro ⟨s', W, hs, hW, hq⟩
    obtain rfl := verifierLayout_injective prog hs
    refine ⟨⟨W, hW⟩, fun q hq' ↦ hq _ ?_⟩
    simp only [firstCandsWith, hW] at hq'
    exact (mem_candidates_castColumn e ρ W q).2 ((hc s ρ hw W q).1 hq')

/-- **`StackShape`, decided** on partly shaped words, at an admissible shape. -/
theorem stackShapeB_iff {μ R : ℕ} (hw : Whir.Admissible μ R) {h : List Ev} (hs : ShapedHist h) :
    stackShapeB μ R h = true ↔ StackShape μ R h := by
  obtain ⟨level, rest, hc⟩ := Sound.exists_ladder hw
  obtain ⟨-, -, hκ, hR, -⟩ := Whir.Params.deployed_spec_hyps hw hc
  simp only [stackShapeB, StackShape, Whir.Sound.ShapeOK, code₀, hκ, hR, Whir.Sound.wdOf,
    ↓reduceIte]
  rcases hcs : commits h with _ | ⟨⟨ht, w, W⟩, _ | ⟨c, cs⟩⟩
  · simp
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_singleton, zero_add,
      List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq, true_and]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨W, ⟨rfl, rfl, rfl⟩, hs _ (by rw [hcs]; exact List.mem_singleton_self _)⟩
    · rintro ⟨W', ⟨h1, h2, -⟩, -⟩
      exact ⟨h1, h2⟩
  · simp

/-- **`CommitPost`, decided** on partly shaped words, at sizes `s` with an admissible stack. -/
theorem commitPostB_iff (prog : LeanIsaProgram) (input : PublicInput) {cands : CandSource prog}
    (hc : ListsStacks prog cands) {s : Sizes} {ρ : ℕ}
    (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ) {h : List Ev} (hs : ShapedHist h) :
    commitPostB deployedSegments prog input cands (verifierLayout prog s, ρ) h = true ↔
      CommitPost prog input (verifierLayout prog s, ρ) () h := by
  simp only [commitPostB, Bool.and_eq_true, CommitPost, commitDoomB_iff prog input hc hw,
    stackShapeB_iff hw hs]

/-! ## The stack's root -/

/-- **The stack's root, decided**, from partly shaped histories. -/
theorem decides_commitSpec (prog : LeanIsaProgram) (input : PublicInput) {cands : CandSource prog}
    (hc : ListsStacks prog cands) {s : Sizes} {ρ : ℕ}
    (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ) {εmax T : ENNReal} (hT : T ≤ εmax)
    {Dom : List Ev → Prop} (hD : ∀ h₀, Dom h₀ → ShapedHist h₀) :
    Decides Dom (commitB deployedSegments prog input cands (verifierLayout prog s, ρ))
      (commitStack (verifierLayout prog s).stackLog ρ)
      (commitSpec (CommitPost prog input (verifierLayout prog s, ρ))
        (verifierLayout prog s).stackLog ρ hT).D := by
  refine decides_bind ?_ fun config ↦ ?_
  · cases Whir.ladder (verifierLayout prog s).stackLog ρ with
    | none => exact decides_fail
    | some c => exact decides_ret
  cases config with
  | nil => exact decides_fail
  | cons level rest =>
    refine decides_commitP fun h₀ word h0 hword ↦ ?_
    refine commitPostB_iff prog input hc hw ?_
    obtain ⟨h₁, l, h1, hl, -, rfl⟩ := h0
    refine (shapedHist_of_reach hl (hD h₁ h1)) |> fun H ↦ shapedHist_append.2 ⟨H, fun c hc ↦ ?_⟩
    simp only [commits, List.mem_singleton] at hc
    subst hc
    exact hword

end
end Recursion.Doom
