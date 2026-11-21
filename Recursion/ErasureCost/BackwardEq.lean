/-
  Recursion.ErasureCost.BackwardEq

  The machine's backward pass is the extractor's.
-/

module

public import Recursion.ErasureCost.BackwardCost
public import Recursion.Doom.WhirList

/-!
# The machine's backward pass is the extractor's

With the commitments given by their leaves (`wordsOf`: the word of a commitment of height `h` reads
its leaf `v mod 2^h`):

* `foldsN_eq`: the folds of a column's lanes are the machine's halvings (`(1 − c)·a + c·b =
  a + c·(a + b)` in characteristic two);
* `enc_eq`: the encoding of a message at a column is the machine's, limb by limb by `novelFwd`;
* `agreeingColumns_eq`: the agreeing columns are the machine's;
* `levelLanes_rel`: a level's lanes are the machine's, or neither exists;
* **`backwardM_rel`**: the backward pass is the machine's: both return lanes or neither does, and
  then the lanes agree at every lane below `2^ℓ` and coefficient below `2^κ`, `ℓ` the first
  level's lane bits and `κ` its message variables;
* **`backwardTop_rel`**: from the roots through the list's index, the extractor's backward pass on
  the words the roots commit to through the list's index (`markedWord` at `listIndex`).
-/

namespace Recursion.ErasureCost

open LeanVM LeanVM.Parameters LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound Recursion.Decoder
open LeanVM.Extraction.NovelProofs

public section

attribute [local instance] lexOrd

/-- **The commitments as words**: a commitment of height `h` with the leaves `lv` holds at column
`v` the leaf `v mod 2^h`. -/
def wordsOf (cs : List (ℕ × ℕ × Array (List K))) : List (ℕ × ℕ × Word) :=
  cs.map fun c ↦ (c.1, c.2.1, fun v ↦ c.2.2.getD (v % 2 ^ c.1) [])

/-- **The lanes agree** at every lane below `2^ℓ` and coefficient below `2^κ`. -/
def LanesAgree (ℓ κ : ℕ) (g : ℕ → ℕ → E) (LA : Array (Array E)) : Prop :=
  ∀ u < 2 ^ ℓ, ∀ j < 2 ^ κ, (LA.getD u #[]).getD j 0 = g u j

/-- **The extractor's lanes and the machine's**: both exist or neither does, and then they agree
at every lane below `2^ℓ` and coefficient below `2^κ`. -/
def LanesRel (ℓ κ : ℕ) (o : Option (ℕ → ℕ → E)) (o' : Option (Array (Array E))) : Prop :=
  (o = none ↔ o' = none) ∧ ∀ g LA, o = some g → o' = some LA → LanesAgree ℓ κ g LA

/-! ## The commitments -/

theorem getElem?_wordsOf (cs : List (ℕ × ℕ × Array (List K))) (i : ℕ) :
    (wordsOf cs)[i]? = cs[i]?.map fun c ↦ (c.1, c.2.1, fun v ↦ c.2.2.getD (v % 2 ^ c.1) []) := by
  simp [wordsOf]

theorem headD_drop {α : Type} (l : List α) (i : ℕ) (d : α) : (l.drop i).headD d = l[i]?.getD d := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih => cases i <;> simp

/-- The word of commitment `i` is read off the leaves of the `i`-th commitment, the empty
commitment past them. -/
theorem wordOf_wordsOf (cs : List (ℕ × ℕ × Array (List K))) (i v : ℕ) :
    wordOf (wordsOf cs) i v =
      ((cs.drop i).headD (0, 0, #[])).2.2.getD (v % 2 ^ ((cs.drop i).headD (0, 0, #[])).1) [] := by
  rw [wordOf, getElem?_wordsOf, headD_drop]
  cases cs[i]? <;> simp

theorem width_wordsOf (cs : List (ℕ × ℕ × Array (List K))) (i : ℕ) :
    (((wordsOf cs)[i]?).map fun c ↦ c.2.1).getD 0 = ((cs.drop i).headD (0, 0, #[])).2.1 := by
  rw [getElem?_wordsOf, headD_drop]
  cases cs[i]? <;> simp

/-! ## The folds and the encoding -/

theorem halveLanes_getD (c : E) (a : Array E) (j : ℕ) :
    (halveLanes c a).getD j 0 = (1 - c) * a.getD (2 * j) 0 + c * a.getD (2 * j + 1) 0 := by
  have e : ∀ x y : E, x + c * (x + y) = (1 - c) * x + c * y := fun x y ↦ by
    rw [CharTwo.sub_eq_add]; ring
  unfold halveLanes
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  split
  · simp only [Option.getD_some]
    exact e _ _
  · have h1 : a.size ≤ 2 * j := by omega
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega : a.size ≤ 2 * j),
      Array.getElem?_eq_none (by omega : a.size ≤ 2 * j + 1)]

/-- **The folds are the machine's halvings.** -/
theorem foldsN_eq {ι : Type} (x : ι) : ∀ (lf : List E) (a : Array E) (O : ℕ → ι → E),
    (∀ j, O j x = a.getD j 0) →
      ∀ j, foldsN lf O j x = (lf.foldl (fun a c ↦ halveLanes c a) a).getD j 0
  | [], a, O, hO, j => hO j
  | c :: lf, a, O, hO, j => by
    rw [List.foldl_cons]
    refine foldsN_eq x lf (halveLanes c a) (foldN c O) (fun j ↦ ?_) j
    rw [halveLanes_getD, foldN, hO, hO]

theorem getD_map_limb (G : Array E) (l : Fin 3) (j : ℕ) :
    (G.map (·.limb l)).getD j 0 = (G.getD j 0).limb l := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases G[j]? <;> simp [limb_zero]

/-- **The encoding is the machine's**, limb by limb by `novelFwd`, for a message array that agrees
with the message below `2^κ`. -/
theorem enc_eq {κ R : ℕ} (hκ : κ ≤ 64) (G : ℕ → E) (GA : Array E)
    (hG : ∀ j < 2 ^ κ, GA.getD j 0 = G j) {v : ℕ} (hv : v < 2 ^ (κ + R)) :
    enc κ R (fun u ↦ G (bitsToNat u)) ⟨v, hv⟩ =
      E.ofLimbs ((novelFwd κ R (GA.map (·.limb 0))).getD v 0)
        ((novelFwd κ R (GA.map (·.limb 1))).getD v 0) ((novelFwd κ R (GA.map (·.limb 2))).getD v 0) := by
  have key : ∀ l : Fin 3, (enc κ R (fun u ↦ G (bitsToNat u)) ⟨v, hv⟩).limb l =
      (novelFwd κ R (GA.map (·.limb l))).getD v 0 := by
    intro l
    rw [Doom.limb_enc κ R _ hv, novelFwd_getD hκ _ hv]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj := Finset.mem_range.1 hj
    rw [getD_map_limb, hG j hj, Doom.bitsToNat_natBits hj]
  apply E.ext
  intro l
  rw [limb_ofLimbs]
  fin_cases l <;> exact key _

/-! ## A level -/

theorem toArray_getD (l : List E) (j : ℕ) : l.toArray.getD j 0 = l.getD j 0 := by
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]

theorem laneTable_getD (i h n : ℕ) (lv : Array (List K)) {v : ℕ} (hv : v < n) :
    (laneTable i h n lv).getD v #[] = (lanesOf i (lv.getD (v % 2 ^ h) [])).toArray := by
  rw [laneTable, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp [hv]

theorem map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp

/-- **The agreeing columns are the machine's**, for a message array that agrees with the message
below `2^κ`. -/
theorem agreeingColumns_eq {κ R : ℕ} (hκ : κ ≤ 64) (i : ℕ) (cs : List (ℕ × ℕ × Array (List K)))
    (lf : List E) (G : ℕ → E) (GA : Array E) (hG : ∀ j < 2 ^ κ, GA.getD j 0 = G j) :
    agreeingColumns i κ R (wordsOf cs) lf G =
      agreeingM κ R ((cs.drop i).headD (0, 0, #[]))
        (laneTable i ((cs.drop i).headD (0, 0, #[])).1 (2 ^ (κ + R))
          ((cs.drop i).headD (0, 0, #[])).2.2) lf GA := by
  unfold agreeingColumns agreeingM
  rw [← map_val_finRange, List.filterMap_map]
  refine List.filterMap_congr fun v _ ↦ ?_
  simp only [Function.comp_apply]
  have hlisted : v ∈ listedO i (wordsOf cs) (2 ^ (κ + R)) ↔
      (((cs.drop i).headD (0, 0, #[])).2.2.getD
        (v.val % 2 ^ ((cs.drop i).headD (0, 0, #[])).1) []).length =
        ((cs.drop i).headD (0, 0, #[])).2.1 := by
    rw [listedO, Finset.mem_filter, width_wordsOf, wordOf_wordsOf]
    simp
  have hfold : foldsN lf (laneO i (wordsOf cs) (2 ^ (κ + R))) 0 v =
      foldLanesM lf ((laneTable i ((cs.drop i).headD (0, 0, #[])).1 (2 ^ (κ + R))
        ((cs.drop i).headD (0, 0, #[])).2.2).getD v.val #[]) := by
    unfold foldLanesM
    refine foldsN_eq v lf _ _ (fun j ↦ ?_) 0
    rw [laneO, laneTable_getD _ _ _ _ v.isLt, toArray_getD, wordOf_wordsOf]
  rw [hfold, enc_eq hκ G GA hG v.isLt]
  by_cases hl : v ∈ listedO i (wordsOf cs) (2 ^ (κ + R))
  · simp only [hl, true_and, hlisted.1 hl, ↓reduceIte]
  · have hn : ¬(((cs.drop i).headD (0, 0, #[])).2.2.getD
        (v.val % 2 ^ ((cs.drop i).headD (0, 0, #[])).1) []).length =
        ((cs.drop i).headD (0, 0, #[])).2.1 := fun h ↦ hl (hlisted.2 h)
    simp only [hl, false_and, ↓reduceIte, hn]

theorem decodeLimb_congr {κ R : ℕ} {loc : Locator} {y y' : ℕ → K}
    (h : ∀ p ∈ loc.weights, y p.1 = y' p.1) : decodeLimb κ R loc y = decodeLimb κ R loc y' := by
  have hA : loc.weights.foldl (fun A p ↦ A.setIfInBounds p.1 (y p.1 * p.2))
      (Array.replicate (2 ^ (κ + R)) 0) = loc.weights.foldl
        (fun A p ↦ A.setIfInBounds p.1 (y' p.1 * p.2)) (Array.replicate (2 ^ (κ + R)) 0) :=
    List.foldl_ext _ _ _ fun A p hp ↦ by rw [h p hp]
  simp only [decodeLimb, hA]

theorem decode_congr {κ R : ℕ} {loc : Locator} {y y' : ℕ → E}
    (h : ∀ p ∈ loc.weights, y p.1 = y' p.1) (j : ℕ) :
    Decoder.decode κ R loc y j = Decoder.decode κ R loc y' j := by
  simp only [Decoder.decode, decodeLimb_congr (κ := κ) (R := R) (y := fun v ↦ (y v).limb 0)
    (y' := fun v ↦ (y' v).limb 0) (fun p hp ↦ by rw [h p hp]),
    decodeLimb_congr (κ := κ) (R := R) (y := fun v ↦ (y v).limb 1)
    (y' := fun v ↦ (y' v).limb 1) (fun p hp ↦ by rw [h p hp]),
    decodeLimb_congr (κ := κ) (R := R) (y := fun v ↦ (y v).limb 2)
    (y' := fun v ↦ (y' v).limb 2) (fun p hp ↦ by rw [h p hp])]

/-- **A level's lanes are the machine's**, for a message array that agrees with the message below
`2^κ`. -/
theorem levelLanes_rel {κ R : ℕ} (hκ : κ ≤ 64) (i ℓ : ℕ) (cs : List (ℕ × ℕ × Array (List K)))
    (lf : List E) (G : ℕ → E) (GA : Array E) (hG : ∀ j < 2 ^ κ, GA.getD j 0 = G j) :
    LanesRel ℓ κ (levelLanes i κ R (wordsOf cs) lf G)
      (levelM i κ R ℓ ((cs.drop i).headD (0, 0, #[])) lf GA) := by
  have hS := agreeingColumns_eq (R := R) hκ i cs lf G GA hG
  have hW := wordOf_wordsOf cs i
  unfold levelLanes levelM
  dsimp only
  rw [hS]
  generalize (cs.drop i).headD (0, 0, #[]) = c at hS hW ⊢
  split_ifs with h
  · refine ⟨by simp, fun g LA hg hLA u hu j hj ↦ ?_⟩
    rw [Option.some.injEq] at hg hLA
    subst hg hLA
    have hT : ((agreeingM κ R c (laneTable i c.1 (2 ^ (κ + R)) c.2.2) lf GA).take
        (2 ^ κ)).Pairwise (· < ·) :=
      (pairwise_agreeingM κ R c _ lf GA).sublist (List.take_sublist _ _)
    have hlt : ∀ v ∈ (agreeingM κ R c (laneTable i c.1 (2 ^ (κ + R)) c.2.2) lf GA).take (2 ^ κ),
        v < 2 ^ (κ + R) := fun v hv ↦ mem_agreeingM (List.mem_of_mem_take hv)
    rw [levelDecodeM_getD hT hlt _ hu hj]
    refine decode_congr (fun p hp ↦ ?_) j
    have hpn := hlt _ (locator_weights_mem hp)
    show ((laneTable i c.1 (2 ^ (κ + R)) c.2.2).getD p.1 #[]).getD u 0 =
      (lanesOf i (wordOf (wordsOf cs) i p.1)).getD u 0
    rw [laneTable_getD _ _ _ _ hpn, toArray_getD, hW]
  · exact ⟨by simp, fun g LA hg _ ↦ by simp at hg⟩

/-! ## The levels -/

theorem joinM_getD {κ ℓ κ' : ℕ} (hκ' : κ' = κ - ℓ) (g : ℕ → ℕ → E) (LA : Array (Array E))
    (hLA : LanesAgree ℓ κ' g LA) : ∀ p < 2 ^ κ, (joinM κ ℓ LA).getD p 0 = joinLanes ℓ g p := by
  intro p hp
  rw [joinM, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [hp, dite_true, Option.getD_some, joinLanes]
  refine hLA _ (Nat.mod_lt _ (Nat.two_pow_pos ℓ)) _ ?_
  rw [hκ', Nat.div_lt_iff_lt_mul (Nat.two_pow_pos ℓ)]
  rcases le_or_gt ℓ κ with h | h
  · rw [← pow_add, Nat.sub_add_cancel h]; exact hp
  · rw [Nat.sub_eq_zero_of_le h.le, pow_zero, one_mul]
    exact lt_of_lt_of_le hp (Nat.pow_le_pow_right (by norm_num) h.le)

/-- **The backward pass is the machine's**: from level `i` after `pre` fold variables, the
extractor's lanes on the commitments' words and the machine's on their leaves both exist or neither
does, and then agree at every lane below `2^ℓ` and coefficient below `2^κ` of the first level. -/
theorem backwardM_rel (μ : ℕ) (hμ : μ ≤ 64) (cs : List (ℕ × ℕ × Array (List K))) :
    ∀ (levels : List Whir.Level) (i pre : ℕ) (lfs : List (List E)) (res : List E),
      LanesRel (levels.headD ⟨0, 0, 0⟩).fold (μ - (pre + (levels.headD ⟨0, 0, 0⟩).fold))
        (backward μ (wordsOf cs) i pre levels lfs res) (backwardM μ i pre levels lfs (cs.drop i) res)
  | [], i, pre, lfs, res => ⟨by simp [backward, backwardM], fun g LA hg ↦ by simp [backward] at hg⟩
  | [level], i, pre, [], res =>
    ⟨by simp [backward, backwardM], fun g LA hg ↦ by simp [backward] at hg⟩
  | [level], i, pre, [lf], res => by
    simp only [backward, backwardM, List.headD_cons]
    exact levelLanes_rel (by omega) i level.fold cs lf _ res.toArray
      (fun j _ ↦ by rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray,
        ← List.getD_eq_getElem?_getD])
  | [level], i, pre, lf :: lf' :: lfs, res =>
    ⟨by simp [backward, backwardM], fun g LA hg ↦ by simp [backward] at hg⟩
  | level :: next :: rest, i, pre, [], res =>
    ⟨by simp [backward, backwardM], fun g LA hg ↦ by simp [backward] at hg⟩
  | level :: next :: rest, i, pre, lf :: lfs, res => by
    have ih := backwardM_rel μ hμ cs (next :: rest) (i + 1) (pre + level.fold) lfs res
    simp only [List.headD_cons] at ih ⊢
    rw [← List.drop_drop, List.drop_one] at ih
    simp only [backward, backwardM]
    rcases hb : backward μ (wordsOf cs) (i + 1) (pre + level.fold) (next :: rest) lfs res with _ | g
    · have hb' := ih.1.1 hb
      rw [hb'] at ih ⊢
      exact ⟨by simp, fun g LA hg ↦ by simp at hg⟩
    · rcases hm : backwardM μ (i + 1) (pre + level.fold) (next :: rest) lfs (cs.drop i).tail res
        with _ | LA
      · rw [hm] at ih
        exact absurd (ih.1.2 rfl) (by rw [hb]; simp)
      · rw [hb, hm] at ih
        have hag := ih.2 g LA rfl rfl
        simp only [Option.bind_some]
        exact levelLanes_rel (by omega) i level.fold cs lf _ _
          (joinM_getD (by omega) g LA hag)

/-- **The backward pass from the roots, through the list's index, is the extractor's** on the
words the roots commit to through the list's index, roots of width at most `64`. -/
theorem backwardTop_rel (μ : ℕ) (hμ : μ ≤ 64) (L : List Bytes) (roots : List (Digest × ℕ × ℕ))
    (hw : ∀ r ∈ roots, r.2.2 ≤ 64) (levels : List Whir.Level) (lfs : List (List E))
    (res : List E) :
    LanesRel (levels.headD ⟨0, 0, 0⟩).fold (μ - (levels.headD ⟨0, 0, 0⟩).fold)
      (backward μ (roots.map fun r ↦
          (r.2.1, r.2.2, markedWord (listIndex keccakAnswers L) r.1 r.2.1 r.2.2)) 0 0 levels lfs res)
      (backwardTop μ (listedIndexOf L) roots levels lfs res) := by
  have hcs : roots.map (fun r ↦
      (r.2.1, r.2.2, markedWord (listIndex keccakAnswers L) r.1 r.2.1 r.2.2)) =
      wordsOf (leavesOfRoots (listedIndexOf L) roots) := by
    simp only [wordsOf, leavesOfRoots, List.map_map]
    refine List.map_congr_left fun r hr ↦ ?_
    simp only [Function.comp_apply, Prod.mk.injEq, true_and]
    funext v
    rw [markedWord, markedLeavesIn_listedIndexOf L (hw r hr)]
  have := backwardM_rel μ hμ (leavesOfRoots (listedIndexOf L) roots) levels 0 0 lfs res
  rw [Nat.zero_add, List.drop_zero] at this
  rw [hcs]
  exact this

end

end Recursion.ErasureCost
