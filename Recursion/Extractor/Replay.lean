/-
  Recursion.Extractor.Replay

  The extractor's replay is the listed history, when the list has no collision: the answers through
  the index are the listed answers (lemma M (a)), and the words inverted through the index are the
  listed history's (lemma M (b)).
-/

module

public import Recursion.Core
public import RecursionStatement.Extractor

/-!
# The replay is the listed history

Let `Hl` be the answers the list explains (`listedTable`) and assume no collision among the listed
inputs and the IV input, so `Hl` is injective.

* **Lemma M (a)** (`indexAnswers_eq`): the hash answered through the list's index is `Hl`. A listed
  input is the one distinct listed input of its length with its digest, so the index returns it; an
  input the index returns is listed.
* **Lemma M (b)** (`markedWord_eq_extract`): the word a root commits to through the index is the
  word of the listed history (`extract`): the descent through the index (leanVM's `descend`) finds
  the leaf of an accepted opening when there is one (`descend_of_openOne`), and what it finds is the
  leaf of an accepted opening (`openOne_of_descend`). The IV input, of `9 + 8n` bytes, is neither a
  node nor a leaf, so the index of the list and the index of the list with the IV input agree at
  the lengths the descent asks (`preimage_listedTable`).
* **`replayHistory_eq`**: so the replay, a run with these answers and words, is the listed
  history's run, and accepts with it.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom
open LeanVM.Extraction LeanVM.Extraction.MerkleProofs

@[expose] public section

variable {prog : LeanIsaProgram} {input : PublicInput} {hash : Bytes → Option Digest}
  {L : List Bytes}

/-! ## The listed answers -/

/-- Without a collision, the answers the list explains are injective. -/
theorem answersInj_of_not_collision (hc : ¬ Collision prog hash L) :
    Compile.Rom.AnswersInj (listedTable prog hash L) := by
  by_contra hn
  exact hc (collision_of_not_answersInj hn)

/-- The pairs of the listed answers at the list are the hash's. -/
theorem answerPairs_listedAnswers (H : Bytes → Option Digest) (keys : List Bytes) :
    answerPairs (listedAnswers H keys) keys = answerPairs H keys := by
  unfold answerPairs
  refine List.filterMap_congr fun x hx ↦ ?_
  simp [listedAnswers, hx]

/-- The listed answers of a sublist of injective answers are injective. -/
theorem answersInj_listedAnswers (hinj : Compile.Rom.AnswersInj (listedTable prog hash L)) :
    MerkleProofs.AnswersInj (listedAnswers hash L) := by
  intro x y v hx hy
  refine hinj x y v ?_ ?_
  · obtain ⟨hxL, hx⟩ := listedAnswers_eq_some.mp hx
    exact listedAnswers_eq_some.mpr ⟨List.mem_cons_of_mem _ hxL, hx⟩
  · obtain ⟨hyL, hy⟩ := listedAnswers_eq_some.mp hy
    exact listedAnswers_eq_some.mpr ⟨List.mem_cons_of_mem _ hyL, hy⟩

/-- **Lemma M (a): the hash answered through the list's index is the listed answers.** -/
theorem indexAnswers_eq (hinj : Compile.Rom.AnswersInj (listedTable prog hash L)) :
    indexAnswers prog hash (listIndex hash L) = listedTable prog hash L := by
  funext x
  have hc : KeysCover (listedAnswers hash L) L := keysCover_listedAnswers hash L
  have hpre : listIndex hash L = preimage (answerPairs (listedAnswers hash L) L) := by
    rw [listIndex, answerPairs_listedAnswers]
  unfold indexAnswers
  split_ifs with hx
  · subst hx
    simp [listedTable, listedAnswers]
  · rw [hpre]
    rcases hh : hash x with _ | d
    · simp only [Option.bind_none]
      symm
      rw [listedTable, listedAnswers]
      split_ifs <;> simp [hh]
    · simp only [Option.bind_some]
      by_cases hxL : x ∈ L
      · have hla : listedAnswers hash L x = some d := listedAnswers_eq_some.mpr ⟨hxL, hh⟩
        rw [preimage_of_answer (answersInj_listedAnswers hinj) hc hla]
        simp [listedTable, listedAnswers, hxL, hh]
      · have hnot : preimage (answerPairs (listedAnswers hash L) L) d x.length ≠ some x := by
          intro hp
          obtain ⟨hla, -, -⟩ := (preimage_eq_some_iff hc).mp hp
          exact hxL (listedAnswers_eq_some.mp hla).1
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
        simp [listedTable, listedAnswers, hx, hxL]

/-! ## The words -/

theorem size_markedLeaves (pre : Digest → ℕ → Option Bytes) (w h : ℕ) (d : Digest) :
    (markedLeaves pre w h d).size = 2 ^ h := by
  induction h generalizing d with
  | zero => rfl
  | succ h ih =>
    simp only [markedLeaves]
    split
    · rw [Array.size_append, ih, ih, pow_succ]; ring
    · simp

/-- **The leaves through the index are the descents' results.** -/
theorem markedLeaves_getD (pairs : List (Bytes × Digest)) (w h : ℕ) (d : Digest) {v : ℕ}
    (hv : v < 2 ^ h) :
    (markedLeaves (preimage pairs) w h d).getD v [] = (descend pairs w h d v).getD [] := by
  induction h generalizing d v with
  | zero =>
    obtain rfl : v = 0 := by simpa using hv
    simp only [markedLeaves, descend]
    rcases preimage pairs d (8 * w) <;> rfl
  | succ h ih =>
    simp only [markedLeaves, descend]
    split
    · rename_i x hx
      rw [hx, Option.bind_some]
      by_cases hlo : v < 2 ^ h
      · rw [Array.getD_eq_getD_getElem?,
          Array.getElem?_append_left (by rwa [size_markedLeaves]),
          ← Array.getD_eq_getD_getElem?, ih _ hlo, Nat.testBit_lt_two_pow hlo]
        rfl
      · have hr : v - 2 ^ h < 2 ^ h := by rw [pow_succ] at hv; omega
        have hv' : v = 2 ^ h + (v - 2 ^ h) := by omega
        rw [Array.getD_eq_getD_getElem?,
          Array.getElem?_append_right (by rw [size_markedLeaves]; omega), size_markedLeaves,
          ← Array.getD_eq_getD_getElem?, ih _ hr]
        have hbit : v.testBit h = true := by
          rw [hv', Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hr]; rfl
        rw [hbit, ite_eq_left rfl]
        congr 1
        refine descend_congr_bits pairs w _ fun i hi ↦ ?_
        conv_rhs => rw [hv']
        exact (Nat.testBit_two_pow_add_gt hi _).symm
    · rename_i hx
      rw [hx]
      simp [Array.getD_eq_getD_getElem?, hv]

/-- At the lengths of a node and of a leaf, the index of the list is the index of the list with
the IV input: the IV input has `9 + 8n` bytes. -/
theorem preimage_listedTable {d : Digest} {len : ℕ} (hlen : len % 8 = 0) :
    preimage (answerPairs (listedTable prog hash L) (ivInput prog :: L)) d len =
      listIndex hash L d len := by
  have hc : KeysCover (listedTable prog hash L) (ivInput prog :: L) :=
    keysCover_listedAnswers hash _
  have hc' : KeysCover (listedAnswers hash L) L := keysCover_listedAnswers hash L
  rw [listIndex, ← answerPairs_listedAnswers hash L]
  apply Option.ext
  intro x
  rw [preimage_eq_some_iff hc, preimage_eq_some_iff hc']
  have hiv : ∀ y : Bytes, y.length = len → y ≠ ivInput prog := by
    intro y hy he
    have := ivInput_length_mod prog
    rw [← he, hy] at this
    omega
  have heq : ∀ y : Bytes, y.length = len →
      listedTable prog hash L y = listedAnswers hash L y := by
    intro y hy
    simp [listedTable, listedAnswers, hiv y hy]
  constructor
  · rintro ⟨hx, hxl, hu⟩
    refine ⟨by rw [← heq x hxl]; exact hx, hxl, fun y hy hyl ↦ hu y ?_ hyl⟩
    rw [heq y hyl]; exact hy
  · rintro ⟨hx, hxl, hu⟩
    refine ⟨by rw [heq x hxl]; exact hx, hxl, fun y hy hyl ↦ hu y ?_ hyl⟩
    rw [← heq y hyl]; exact hy

/-- The descent through the list's index is the descent through the index of the list with the
IV input. -/
theorem descend_listedTable (w : ℕ) :
    ∀ (h : ℕ) (d : Digest) (v : ℕ),
      descend (answerPairs (listedTable prog hash L) (ivInput prog :: L)) w h d v =
        descend (answerPairs hash L) w h d v
  | 0, d, v => by
    simp only [descend]
    rw [preimage_listedTable (by omega), listIndex]
  | h + 1, d, v => by
    simp only [descend]
    rw [preimage_listedTable (by omega), listIndex]
    congr 1
    funext x
    exact descend_listedTable w h _ v

/-- **Lemma M (b): the word a root commits to through the list's index is the listed history's
word.** -/
theorem markedWord_eq_extract (hinj : Compile.Rom.AnswersInj (listedTable prog hash L))
    (root : Digest) (ht w : ℕ) :
    markedWord (listIndex hash L) root ht w = Rom.extract (listedTable prog hash L) root ht w := by
  funext v
  have hc : KeysCover (listedTable prog hash L) (ivInput prog :: L) :=
    keysCover_listedAnswers hash _
  have hinj' : MerkleProofs.AnswersInj (listedTable prog hash L) := hinj
  have hmod : v % 2 ^ ht < 2 ^ ht := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hdesc : descend (answerPairs hash L) w ht root (v % 2 ^ ht) =
      descend (answerPairs hash L) w ht root v :=
    descend_congr_bits _ _ _ fun i hi ↦ by rw [Nat.testBit_mod_two_pow]; simp [hi]
  simp only [markedWord, listIndex]
  rw [markedLeaves_getD _ _ _ _ hmod, hdesc, ← descend_listedTable]
  unfold Rom.extract pickLeaf
  split
  · rename_i h
    rw [descend_of_openOne hinj' hc w v h.choose_spec]
    rfl
  · rename_i h
    cases hd : descend (answerPairs (listedTable prog hash L) (ivInput prog :: L)) w ht root v with
    | none => rfl
    | some l =>
      obtain ⟨o, ho, -⟩ := openOne_of_descend hc w v hd
      exact absurd ⟨o, ho⟩ h

/-! ## The replay -/

variable (H : Bytes → Option Digest) (F : KeccakState → Option KeccakState)

/-- The run with the words `extract H` is the compiled run with its history. -/
theorem xrunWith_extract {α : Type} :
    ∀ (p : VerifierProgram α) (s : VerifierProgramState) (h : List Ev),
      xrunWith H F (Rom.extract H) p s h = xrun H F p s h
  | .ret _, _, _ => rfl
  | .fail, _, _ => rfl
  | .read k, ⟨sponge, stream, openings, roots⟩, h => by
    rcases stream with _ | ⟨x, xs⟩
    · rfl
    · simp only [xrunWith, xrun]
      congr 1
      funext sp
      exact xrunWith_extract _ _ _
  | .sample k, s, h => by
    simp only [xrunWith, xrun]
    congr 1
    funext r
    exact xrunWith_extract _ _ _
  | .grind bits k, ⟨sponge, stream, openings, roots⟩, h => by
    rcases stream with _ | ⟨x, xs⟩
    · rfl
    · simp only [xrunWith, xrun]
      congr 1
      funext sp
      congr 1
      funext r
      split
      · exact xrunWith_extract _ _ _
      · rfl
  | .commit height width k, ⟨sponge, stream, openings, roots⟩, h => by
    rcases stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
    · rfl
    · rfl
    · simp only [xrunWith, xrun]
      congr 1
      funext sp0
      congr 1
      funext sp1
      rcases digestFromHalves (x0, x1) with _ | root
      · rfl
      · exact xrunWith_extract _ _ _
  | .query i ps k, ⟨sponge, stream, openings, roots⟩, h => by
    simp only [xrunWith, xrun]
    rcases h1 : roots[i]? with _ | ⟨root, height, width⟩ <;>
      rcases openings with _ | ⟨phase, rest⟩ <;> simp only
    rcases openPhaseWithHash (m := Option) H root height width ps phase with _ | _ | rows <;>
      simp only
    exact xrunWith_extract _ _ _

/-- **The replay is the listed history**: without a collision, when the verifier accepts with the
answers the list explains, the replay through the list's index accepts and its history is the
listed history. -/
theorem replayHistory_eq (perm : KeccakState → Option KeccakState) (π : Proof)
    (hinj : Compile.Rom.AnswersInj (listedTable prog hash L))
    (hacc : Accepted (seededLeanVm prog input) (listedTable prog hash L) perm π) :
    replayHistory (seededLeanVm prog input) hash (listIndex hash L) perm π =
      some (listedHistory (seededLeanVm prog input) hash perm L π) := by
  have hw : markedWord (listIndex hash L) = Rom.extract (listedTable prog hash L) := by
    funext root ht w
    exact markedWord_eq_extract hinj root ht w
  unfold replayHistory
  rw [indexAnswers_eq hinj, hw]
  unfold Accepted Rom.verify at hacc
  simp only [bind, Option.bind_eq_some_iff] at hacc
  obtain ⟨seed, hseed, hv⟩ := hacc
  simp only [runProofWithHash, bind, Option.bind_eq_some_iff] at hv
  obtain ⟨r, hr, hv⟩ := hv
  rcases r with _ | ⟨_ | _, s⟩
  · simp [pure] at hv
  · simp [pure] at hv
  · simp only [pure, Option.some.injEq] at hv
    obtain ⟨hist, hx⟩ := xrun_of_run _ _ _ _ [] hr
    rw [hseed]
    simp only
    rw [xrunWith_extract, hx]
    simp only [hv, ↓reduceIte, Option.some.injEq]
    unfold listedHistory extractedHistory extractedFrom
    rw [hseed]
    simp only [hx]

end
end Recursion
