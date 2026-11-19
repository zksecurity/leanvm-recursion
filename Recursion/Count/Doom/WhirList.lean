/-
  Recursion.Count.Doom.WhirList

  The counted WHIR lists compute the lists, within their prices.
-/

module

public import RecursionStatement.Count.Doom.WhirList
public import Recursion.Count
public import Recursion.Count.WhirDecoder
public import Recursion.Doom.WhirList
public import Recursion.Count.Rel.Encode

/-!
# The WHIR lists, counted, proved

* `laneOIC_val`, `foldsNC_val`, `limbColC_val`: the lanes, their folds and the limbs' columns
  are leanVM's; `pruneUpTo_congr`: the pruning reads a word on the code's columns only, so the
  table of the limbs' columns decodes as the limbs' word (**`decodeMsgsC_val`**), and `violC_val`,
  `oodSepC_val`.
* `laneOIC_steps_le`, `foldsNC_steps_le`, `limbColC_steps_le`: a lane within `|cs| + 3·Lw + 4`,
  its `k` folds within `2^k` times that and four; **`decodeLanesC_steps_le`**: at a `WhirLevelOk`
  level, at most `2^28` columns, the pruning within `whirPruneMax`
  (`whirPrune_compiled`, `whirPrunePrice_le`) and at most `c.listHi ≤ whirListMax` messages
  (`pruneUpTo_length_le_listHi`).
* **`violC_level_le`**, **`oodSepC_level_le`**: a level's test on the lanes of a commitment of the
  history folded `k` times, `m + k ≤ 6`, within `whirListPrice N Lw`.
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Compile
open LeanVM.Extraction Recursion.Doom
open Recursion.Counted

@[expose] public section

/-! ## Values -/

theorem lanesOf_length_le (i : ℕ) (row : List K) : (lanesOf i row).length ≤ row.length := by
  unfold lanesOf
  split
  · simp
  · exact extRow_length_le row
where
  extRow_length_le : ∀ row : List K, (Verifier.extRow row).length ≤ row.length
    | c0 :: c1 :: c2 :: rest => by
      have := extRow_length_le rest
      simp only [Verifier.extRow, List.length_cons]; omega
    | [_, _] => by simp [Verifier.extRow]
    | [_] => by simp [Verifier.extRow]
    | [] => by simp [Verifier.extRow]

theorem laneOIC_val (i : ℕ) (cs : List (ℕ × ℕ × Word)) (j v : ℕ) :
    (laneOIC i cs j v).val = laneOI i cs j v := rfl

theorem laneOIC_fun (i : ℕ) (cs : List (ℕ × ℕ × Word)) :
    (fun j v ↦ (laneOIC i cs j v).val) = laneOI i cs := rfl

theorem foldsNC_val : ∀ (s : List E) (O : ℕ → ℕ → Counted E) (j v : ℕ),
    (foldsNC s O j v).val = foldsN s (fun j v ↦ (O j v).val) j v
  | [], _, _, _ => rfl
  | c :: s, O, j, v => by
    rw [foldsNC, foldsNC_val s]
    rfl

theorem foldsNC_laneOIC (lf : List E) (i : ℕ) (cs : List (ℕ × ℕ × Word)) :
    (fun j v ↦ (foldsNC lf (laneOIC i cs) j v).val) = foldsN lf (laneOI i cs) := by
  funext j v
  rw [foldsNC_val]
  rfl

theorem limbColC_val (n m : ℕ) (F : ℕ → ℕ → Counted E) (v : ℕ) :
    (limbColC n m F v).val = limbWord m (natOracle (n := n)
      (fun u (x : Fin n) ↦ Whir.Sound.rowsOf m (fun j v ↦ (F j v).val) u x)) v := by
  unfold limbColC limbWord
  rw [bind_val, range_val, bind_val, map_val, priced_val]
  congr 1
  refine List.map_congr_left fun j hj ↦ ?_
  have hj' : j / 3 < 2 ^ m := by have := List.mem_range.mp hj; omega
  unfold limbC limbLane natOracle Whir.Sound.rowsOf
  rw [bind_val, step_val, ite_val]
  split
  · dsimp only
    rw [bitsToNat_natBits hj']
  · rfl

theorem lanePoints_congr {n : ℕ} {W W' : ℕ → List K} (h : ∀ v < n, W v = W' v) (u : ℕ) :
    lanePoints n W u = lanePoints n W' u := by
  unfold lanePoints
  congr 1
  funext v
  unfold laneSymbol
  rw [h v v.isLt]

theorem laneEncodedAt_congr {κ R A : ℕ} {W W' : ℕ → List K} (h : ∀ v < 2 ^ (κ + R), W v = W' v)
    (u : ℕ) : laneEncodedAt κ R A W u = laneEncodedAt κ R A W' u := by
  unfold laneEncodedAt laneListAt gsLaneAt
  rw [lanePoints_congr h u]

theorem pruneStep_congr {A : ℕ} {sym sym' : ℕ → K} (L : List (Array K × Array K))
    {st : List (List (Array K) × List ℕ)} (h : ∀ s ∈ st, ∀ v ∈ s.2, sym v = sym' v) :
    pruneStep A sym L st = pruneStep A sym' L st := by
  unfold pruneStep
  refine List.flatMap_congr fun s hs ↦ List.filterMap_congr fun ce _ ↦ ?_
  have : s.2.filter (fun v ↦ decide (ce.2.getD v 0 = sym v)) =
      s.2.filter (fun v ↦ decide (ce.2.getD v 0 = sym' v)) :=
    List.filter_congr fun v hv ↦ by rw [h s hs v hv]
  simp only [this]

theorem pruneStep_cols {A n : ℕ} {sym : ℕ → K} (L : List (Array K × Array K))
    {st : List (List (Array K) × List ℕ)} (h : ∀ s ∈ st, ∀ v ∈ s.2, v < n) :
    ∀ s ∈ pruneStep A sym L st, ∀ v ∈ s.2, v < n := by
  intro s' hs' v hv
  unfold pruneStep at hs'
  obtain ⟨s, hs, hs'⟩ := List.mem_flatMap.mp hs'
  obtain ⟨ce, -, hce⟩ := List.mem_filterMap.mp hs'
  dsimp only at hce
  split at hce
  · cases hce
    exact h s hs v (List.mem_filter.mp hv).1
  · cases hce

theorem foldl_congr_inv {α β : Type} (f g : α → β → α) (P : α → Prop)
    (h : ∀ a b, P a → f a b = g a b ∧ P (f a b)) :
    ∀ (l : List β) (a : α), P a → l.foldl f a = l.foldl g a
  | [], _, _ => rfl
  | b :: l, a, ha => by
    rw [List.foldl_cons, List.foldl_cons, ← (h a b ha).1]
    exact foldl_congr_inv f g P h l _ (h a b ha).2

/-- **The pruning reads a word on the code's columns only.** -/
theorem pruneUpTo_congr {κ R A : ℕ} {W W' : ℕ → List K} (h : ∀ v < 2 ^ (κ + R), W v = W' v)
    (U : ℕ) : pruneUpTo κ R A W U = pruneUpTo κ R A W' U := by
  unfold pruneUpTo
  refine foldl_congr_inv _ _ (fun st ↦ ∀ s ∈ st, ∀ v ∈ s.2, v < 2 ^ (κ + R))
    (fun st u hP ↦ ?_) _ _ ?_
  · by_cases he : st.isEmpty = true
    · rw [ite_eq_left he, ite_eq_left he]
      exact ⟨rfl, fun s hs ↦ by simp at hs⟩
    · rw [ite_eq_right he, ite_eq_right he, laneEncodedAt_congr h u]
      refine ⟨pruneStep_congr _ fun s hs v hv ↦ ?_, pruneStep_cols _ hP⟩
      unfold laneSymbol
      rw [h v (hP s hs v hv)]
  · intro s hs v hv
    simp only [List.mem_singleton] at hs
    subst hs
    exact List.mem_range.mp hv

theorem getD_map_range {α : Type} (f : ℕ → α) {n v : ℕ} (hv : v < n) (d : α) :
    ((List.range n).map f).getD v d = f v := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_range hv]

theorem decodeLanesC_val_aux (c : Params.Cert) (m : ℕ) (F : ℕ → ℕ → Counted E) :
    (decodeLanesC c m F).val = ((Extraction.pruneUpTo c.κ c.R (certThr c)
      (fun v ↦ ((List.range (2 ^ (c.κ + c.R))).map fun v ↦
        (limbColC (2 ^ (c.κ + c.R)) m F v).val).getD v [])
      (3 * 2 ^ m)).map fun s ↦ s.1) := by
  unfold decodeLanesC
  rw [bind_val, range_val, bind_val, map_val, bind_val, priced_val, priced_val]

/-- **The interleaved list decoder at a level, counted**, computes `decodeMsgs`: its lanes read as
messages. -/
theorem decodeLanesC_msgs (c : Params.Cert) (m : ℕ) (F : ℕ → ℕ → Counted E) :
    (decodeLanesC c m F).val.map (msgOfLanes m c.κ) = decodeMsgs c.κ c.R (certThr c) m (natOracle
      (fun u (x : Fin (2 ^ (c.κ + c.R))) ↦ Whir.Sound.rowsOf m (fun j v ↦ (F j v).val) u x)) := by
  rw [decodeLanesC_val_aux, List.map_map]
  unfold decodeMsgs
  rw [pruneUpTo_congr (W' := limbWord m _) fun v hv ↦ by rw [getD_map_range _ hv, limbColC_val]]
  rfl

theorem listedOC_val (i : ℕ) (cs : List (ℕ × ℕ × Word)) (n : ℕ) :
    (listedOC i cs n).val = listedO i cs n := by
  ext v
  simp only [listedOC, listedO, listedColC, bind_val, priced_val, filter_val, List.mem_toFinset,
    List.mem_filter, List.mem_finRange, true_and, Finset.mem_filter, Finset.mem_univ]
  exact decide_eq_true_iff

theorem closeMsgC_val (c : Params.Cert) (Λ : Finset (Fin (2 ^ (c.κ + c.R)))) (m : ℕ)
    (F : ℕ → ℕ → Counted E) (cs : List (Array K)) :
    (closeMsgC c Λ m F cs).val = closeB (certThr c) Λ
      (fun u (x : Fin (2 ^ (c.κ + c.R))) ↦ Whir.Sound.rowsOf m (fun j v ↦ (F j v).val) u x)
      (fun u ↦ enc c.κ c.R (msgOfLanes m c.κ cs u)) :=
  closeBC_val _ _ (fun _ _ ↦ rfl) fun _ x ↦ encC_val _ _ (fun _ ↦ rfl) x

theorem wClaimSumC_val {m κ : ℕ} {Φ : List E → Counted E} {Φ' : List E → E}
    (hΦ : ∀ p, (Φ p).val = Φ' p) {g : (Fin m → Bool) → (Fin κ → Bool) → Counted E}
    {g' : (Fin m → Bool) → (Fin κ → Bool) → E} (hg : ∀ u x, (g u x).val = g' u x) :
    (wClaimSumC Φ g).val = claimSum Φ' g' := by
  simp only [wClaimSumC, sumCube_val, bind_val, priced_val, hΦ, hg, claimSum]

theorem violC_val (c : Params.Cert) (Λ : Finset (Fin (2 ^ (c.κ + c.R)))) (m : ℕ)
    (F : ℕ → ℕ → Counted E) {Φ : List E → Counted E} {Φ' : List E → E}
    (hΦ : ∀ p, (Φ p).val = Φ' p) (σ : E) :
    (Steps.violC c Λ m F Φ σ).val =
      Doom.violC c Λ (Whir.Sound.rowsOf m (fun j v ↦ (F j v).val)) Φ' σ := by
  unfold Steps.violC Doom.violC violB
  rw [bind_val, all_val, ← decodeLanesC_msgs, List.all_map]
  congr 1
  funext cs
  rw [Function.comp_apply, orC_val, notC_val, bind_val, step_val, closeMsgC_val,
    wClaimSumC_val hΦ (g' := msgOfLanes m c.κ cs) (fun _ _ ↦ rfl)]

theorem oodSepC_val (c : Params.Cert) (Λ : Finset (Fin (2 ^ (c.κ + c.R)))) (m : ℕ)
    (F : ℕ → ℕ → Counted E) (z : List E) :
    (Steps.oodSepC c Λ m F z).val =
      Doom.oodSepC c Λ (Whir.Sound.rowsOf m (fun j v ↦ (F j v).val)) z := by
  unfold Steps.oodSepC Doom.oodSepC
  rw [bind_val, all_val]
  dsimp only
  rw [← decodeLanesC_msgs, List.all_map]
  congr 1
  funext cs
  rw [Function.comp_apply, all_val, List.all_map]
  congr 1
  funext cs'
  rw [Function.comp_apply, orC_val, orC_val, orC_val, notC_val, notC_val, closeMsgC_val,
    closeMsgC_val, msgEqC_val (fun _ _ ↦ rfl) (fun _ _ ↦ rfl), bind_val, bind_val, step_val,
    oodValC_val z (fun _ _ ↦ rfl), oodValC_val z (fun _ _ ↦ rfl)]
  rfl

theorem decodeLanesC_steps (c : Params.Cert) (m : ℕ) (F : ℕ → ℕ → Counted E) :
    (decodeLanesC c m F).steps = 2 ^ (c.κ + c.R) + 1 +
      ((Counted.map (limbColC (2 ^ (c.κ + c.R)) m F) (List.range (2 ^ (c.κ + c.R)))).steps +
        (whirPrunePrice c (3 * 2 ^ m) + ((Extraction.pruneUpTo c.κ c.R (certThr c)
          (fun v ↦ ((List.range (2 ^ (c.κ + c.R))).map fun v ↦
            (limbColC (2 ^ (c.κ + c.R)) m F v).val).getD v []) (3 * 2 ^ m)).length + 1))) := by
  unfold decodeLanesC
  rw [bind_steps, range_steps, range_val, bind_steps, map_val, bind_steps, priced_steps,
    priced_val, priced_steps]
/-! ## Steps -/

theorem laneOIC_steps_le (i : ℕ) (cs : List (ℕ × ℕ × Word)) {Lw : ℕ}
    (hLw : ∀ v, (wordOf cs i v).length ≤ Lw) (j v : ℕ) :
    (laneOIC i cs j v).steps ≤ cs.length + 3 * Lw + 4 := by
  have h1 := hLw v
  unfold wordOf at h1
  have h2 := lanesOf_length_le i ((cs[i]?.map fun c ↦ c.2.2).getD (fun _ ↦ []) v)
  simp only [laneOIC, bind_steps, priced_steps, priced_val, step_steps, step_val]
  omega

theorem foldsNC_steps_le : ∀ (s : List E) (O : ℕ → ℕ → Counted E) (B : ℕ),
    (∀ j v, (O j v).steps ≤ B) → ∀ j v, (foldsNC s O j v).steps ≤ 2 ^ s.length * (B + 4)
  | [], O, B, h, j, v => by
    rw [foldsNC, List.length_nil, pow_zero, Nat.one_mul]
    have := h j v
    omega
  | c :: s, O, B, h, j, v => by
    rw [foldsNC]
    refine (foldsNC_steps_le s _ (2 * B + 4) (fun j v ↦ ?_) j v).trans ?_
    · have := h (2 * j) v
      have := h (2 * j + 1) v
      rw [bind_steps, bind_steps, priced_steps]
      omega
    · rw [List.length_cons, pow_succ]
      have : 2 * B + 4 + 4 = 2 * (B + 4) := by omega
      rw [this, Nat.mul_assoc, Nat.mul_comm 2]

theorem limbC_steps_le (n : ℕ) (F : ℕ → ℕ → Counted E) {B : ℕ} (hF : ∀ j v, (F j v).steps ≤ B)
    (v j : ℕ) : (limbC n F v j).steps ≤ B + 2 := by
  unfold limbC
  rw [bind_steps, step_steps, ite_steps]
  split
  · have := hF (j / 3) v; omega
  · rw [step_steps]; omega

theorem limbColC_steps_le (n m : ℕ) (F : ℕ → ℕ → Counted E) {B : ℕ}
    (hF : ∀ j v, (F j v).steps ≤ B) (v : ℕ) :
    (limbColC n m F v).steps ≤ 3 * 2 ^ m * (B + 5) + 3 := by
  have hm := map_steps_le (limbC n F v) (B + 2) (List.range (3 * 2 ^ m))
    fun j _ ↦ limbC_steps_le n F hF v j
  rw [List.length_range] at hm
  have hl : (Counted.map (limbC n F v) (List.range (3 * 2 ^ m))).val.length = 3 * 2 ^ m := by
    rw [map_val, List.length_map, List.length_range]
  unfold limbColC
  rw [bind_steps, range_steps, range_val, bind_steps, priced_steps, hl]
  have : 3 * 2 ^ m * (B + 5) = 3 * 2 ^ m * (B + 2 + 1) + 2 * (3 * 2 ^ m) := by ring
  omega

/-- **The decoded list at a level** has at most `c.listHi` messages. -/
theorem decodeLanesC_length_le {c : Params.Cert} (hok : c.OK) (m : ℕ) (F : ℕ → ℕ → Counted E) :
    (decodeLanesC c m F).val.length ≤ c.listHi := by
  rw [decodeLanesC_val_aux, List.length_map]
  exact pruneUpTo_length_le_listHi hok _ (by positivity)

/-- **The interleaved list decoder at a `WhirLevelOk` level**, on an oracle of at most `B` steps
an entry: at most `2^28` columns, each of `3·2^m` limbs, the pruning, the messages. -/
theorem decodeLanesC_steps_le {c : Params.Cert} (hc : WhirLevelOk c) {m : ℕ} (hm : m ≤ 6)
    (F : ℕ → ℕ → Counted E) {B : ℕ} (hF : ∀ j v, (F j v).steps ≤ B) :
    (decodeLanesC c m F).steps ≤
      2 ^ 28 * (3 * 2 ^ m * (B + 5) + 4) + 2 ^ 28 + whirPruneMax + whirListMax + 3 := by
  have hn : 2 ^ (c.κ + c.R) ≤ 2 ^ 28 := Nat.pow_le_pow_right (by norm_num) hc.2.2.2.2.1
  have hU : 3 * 2 ^ m ≤ 192 := by
    have : 2 ^ m ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hm
    omega
  have hP := whirPrunePrice_le hc hU
  have hL := pruneUpTo_length_le_listHi hc.1 (fun v ↦ ((List.range (2 ^ (c.κ + c.R))).map fun v ↦
    (limbColC (2 ^ (c.κ + c.R)) m F v).val).getD v []) (U := 3 * 2 ^ m) (by positivity)
  have hLM := hc.2.2.2.2.2.2.1
  have hmap := map_steps_le (limbColC (2 ^ (c.κ + c.R)) m F) (3 * 2 ^ m * (B + 5) + 3)
    (List.range (2 ^ (c.κ + c.R))) fun v _ ↦ limbColC_steps_le _ m F hF v
  rw [List.length_range] at hmap
  rw [decodeLanesC_steps]
  have : 2 ^ (c.κ + c.R) * (3 * 2 ^ m * (B + 5) + 3 + 1) ≤
      2 ^ 28 * (3 * 2 ^ m * (B + 5) + 4) := Nat.mul_le_mul_right _ hn
  omega

/-- The lanes of a commitment folded `k` times, on `m` row bits, `m + k ≤ 6`: the table's entries
within `192·(N + 3·Lw + 13)` per column. -/
theorem fold_lanes_le {m k N Lw : ℕ} (hmk : m + k ≤ 6) :
    3 * 2 ^ m * (2 ^ k * (N + 3 * Lw + 4 + 4) + 5) ≤ 192 * (N + 3 * Lw + 13) := by
  have h1 : 2 ^ m * 2 ^ k ≤ 2 ^ 6 := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) hmk
  have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have : 3 * 2 ^ m * (2 ^ k * (N + 3 * Lw + 4 + 4) + 5) ≤
      3 * (2 ^ m * 2 ^ k) * (N + 3 * Lw + 13) := by
    have : 2 ^ k * (N + 3 * Lw + 4 + 4) + 5 ≤ 2 ^ k * (N + 3 * Lw + 13) := by nlinarith
    calc _ ≤ 3 * 2 ^ m * (2 ^ k * (N + 3 * Lw + 13)) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  calc _ ≤ 3 * (2 ^ m * 2 ^ k) * (N + 3 * Lw + 13) := this
    _ ≤ 3 * 2 ^ 6 * (N + 3 * Lw + 13) := by gcongr
    _ = _ := by norm_num

theorem decodeLanesC_level_le {c : Params.Cert} (hc : WhirLevelOk c) {m : ℕ} (lf : List E)
    (hmk : m + lf.length ≤ 6) (i : ℕ) (cs : List (ℕ × ℕ × Word)) {N Lw : ℕ}
    (hN : cs.length ≤ N) (hLw : ∀ v, (wordOf cs i v).length ≤ Lw) :
    (decodeLanesC c m (foldsNC lf (laneOIC i cs))).steps ≤ whirDecodePrice N Lw := by
  have hF := foldsNC_steps_le lf (laneOIC i cs) (N + 3 * Lw + 4) (fun j v ↦
    (laneOIC_steps_le i cs hLw j v).trans (by omega))
  have h := decodeLanesC_steps_le hc (m := m) (by omega) _ hF
  have := fold_lanes_le (N := N) (Lw := Lw) hmk
  have : 2 ^ 28 * (3 * 2 ^ m * (2 ^ lf.length * (N + 3 * Lw + 4 + 4) + 5) + 4) ≤
      2 ^ 28 * (192 * (N + 3 * Lw + 13) + 8) := Nat.mul_le_mul_left _ (by omega)
  unfold whirDecodePrice
  omega

theorem listedOC_steps_le (i : ℕ) (cs : List (ℕ × ℕ × Word)) {n N Lw : ℕ} (hn : n ≤ 2 ^ 28)
    (hN : cs.length ≤ N) (hLw : ∀ v, (wordOf cs i v).length ≤ Lw) :
    (listedOC i cs n).steps ≤ listedPrice N Lw := by
  have hf := filter_steps_le (listedColC i cs ((cs[i]?.map fun c ↦ c.2.1).getD 0) (n := n))
    (N + 2 + (Lw + 1)) (List.finRange n) fun v _ ↦ by
    have := hLw v.val
    simp only [listedColC, bind_steps, priced_steps, priced_val]
    omega
  have hl := length_filter_val_le (listedColC i cs ((cs[i]?.map fun c ↦ c.2.1).getD 0) (n := n))
    (List.finRange n)
  rw [List.length_finRange] at hf hl
  have := Nat.mul_le_mul_right (N + 2 + (Lw + 1) + 1) hn
  simp only [listedOC, bind_steps, priced_steps, priced_val]
  unfold listedPrice
  omega

theorem closeMsgC_level_le {c : Params.Cert} (hc : WhirLevelOk c)
    (Λ : Finset (Fin (2 ^ (c.κ + c.R))))
    {m : ℕ} (hm : m ≤ 6) {F : ℕ → ℕ → Counted E} {B : ℕ} (hF : ∀ j v, (F j v).steps ≤ B)
    (cs : List (Array K)) : (closeMsgC c Λ m F cs).steps ≤ closePrice 28 6 28 (13 + B) := by
  have hκR := hc.2.2.2.2.1
  refine (closeBC_steps_le (c := 28) (κ := c.κ) (pow_le_pow_two hκR) _ Λ (B := 13 + B)
    (fun u x ↦ ?_) (fun u x ↦ ?_) hm).trans (closePrice_mono (by omega) (le_refl _))
  · have := hF (bitsToNat u) x.val
    have : m ≤ 6 := hm
    simp only [oracleC, bind_steps, priced_steps, priced_val]
    omega
  · exact encC_steps_le (fun w ↦ le_of_eq (msgC_steps m c.κ cs u w)) x

theorem foldsNC_level_le {lf : List E} (hk : lf.length ≤ 6) (i : ℕ) (cs : List (ℕ × ℕ × Word))
    {N Lw : ℕ} (hN : cs.length ≤ N) (hLw : ∀ v, (wordOf cs i v).length ≤ Lw) (j v : ℕ) :
    (foldsNC lf (laneOIC i cs) j v).steps ≤ 192 * (N + 3 * Lw + 13) := by
  have := foldsNC_steps_le lf (laneOIC i cs) (N + 3 * Lw + 4) (fun j v ↦
    (laneOIC_steps_le i cs hLw j v).trans (by omega)) j v
  have h1 : 2 ^ lf.length ≤ 64 := (pow_le_pow_two hk).trans (by norm_num)
  have : 2 ^ lf.length * (N + 3 * Lw + 4 + 4) ≤ 64 * (N + 3 * Lw + 13) :=
    Nat.mul_le_mul h1 (by omega)
  omega

theorem wClaimPrice_mono {m m' κ κ' W W' G G' : ℕ} (hm : m ≤ m') (hκ : κ ≤ κ') (hW : W ≤ W')
    (hG : G ≤ G') : wClaimPrice m κ W G ≤ wClaimPrice m' κ' W' G' := by
  unfold wClaimPrice
  have : 2 ^ κ * (m + κ + 1 + W + G + 2 + 1) ≤ 2 ^ κ' * (m' + κ' + 1 + W' + G' + 2 + 1) :=
    Nat.mul_le_mul (pow_le_pow_two hκ) (by omega)
  have : 2 ^ m * (2 ^ κ * (m + κ + 1 + W + G + 2 + 1) + 1 + 1) ≤
      2 ^ m' * (2 ^ κ' * (m' + κ' + 1 + W' + G' + 2 + 1) + 1 + 1) :=
    Nat.mul_le_mul (pow_le_pow_two hm) (by omega)
  omega

/-- **A weight's sum against a message**, the weight within `W` steps at every point of the
cubes and the message within `G` at every entry. -/
theorem wClaimSumC_steps_le {m κ W G : ℕ} {Φ : List E → Counted E}
    (hΦ : ∀ p, p.length = m + κ → (Φ p).steps ≤ W)
    {g : (Fin m → Bool) → (Fin κ → Bool) → Counted E} (hg : ∀ u x, (g u x).steps ≤ G) :
    (wClaimSumC Φ g).steps ≤ wClaimPrice m κ W G := by
  refine (sumCube_steps_le (B := 2 ^ κ * (m + κ + 1 + W + G + 2 + 1) + 1) fun u ↦
    (sumCube_steps_le (B := m + κ + 1 + W + G + 2) fun x ↦ ?_)).trans (le_refl _)
  have h1 := hΦ (bitsL u ++ bitsL x) (by simp [bitsL])
  have := hg u x
  simp only [bind_steps, priced_steps, priced_val]
  omega

/-- **`Viol` at a level** on the lanes of a commitment folded `|lf|` times, `m + |lf| ≤ 6`, the
weight within `W` steps at every point of `m + κ` coordinates: within `whirTestPrice N Lw W`. -/
theorem violC_level_le {c : Params.Cert} (hc : WhirLevelOk c) (Λ : Finset (Fin (2 ^ (c.κ + c.R))))
    {m : ℕ} (lf : List E) (hmk : m + lf.length ≤ 6) (i : ℕ) (cs : List (ℕ × ℕ × Word))
    {N Lw : ℕ} (hN : cs.length ≤ N) (hLw : ∀ v, (wordOf cs i v).length ≤ Lw)
    {Φ : List E → Counted E} {W : ℕ} (hΦ : ∀ p, p.length = m + c.κ → (Φ p).steps ≤ W) (σ : E) :
    (Steps.violC c Λ m (foldsNC lf (laneOIC i cs)) Φ σ).steps ≤ whirTestPrice N Lw W := by
  have hd := decodeLanesC_level_le hc lf hmk i cs hN hLw
  have hL := (decodeLanesC_length_le hc.1 m (foldsNC lf (laneOIC i cs))).trans
    hc.2.2.2.2.2.2.1
  have hκ : c.κ ≤ 28 := by have := hc.2.2.2.2.1; omega
  have hw : ∀ cs', (wClaimSumC Φ fun u x ↦ msgC m c.κ cs' u x).steps ≤
      wClaimPrice 6 28 W (msgPrice 6 28) := fun cs' ↦
    (wClaimSumC_steps_le hΦ (G := msgPrice m c.κ) fun u x ↦
      le_of_eq (msgC_steps m c.κ cs' u x)).trans
      (wClaimPrice_mono (by omega) hκ (le_refl _)
        ((msgPrice_mono (by omega : m ≤ 6)).trans (msgPrice_mono_κ hκ)))
  have ha := all_steps_le (fun cs' ↦ orC (notC (closeMsgC c Λ m (foldsNC lf (laneOIC i cs)) cs'))
    (do
      let v ← wClaimSumC Φ (fun u x ↦ msgC m c.κ cs' u x)
      step (decide (v ≠ σ))))
    (whirClosePrice N Lw + wClaimPrice 6 28 W (msgPrice 6 28) + 3)
    (decodeLanesC c m (foldsNC lf (laneOIC i cs))).val fun cs' _ ↦ by
      have := closeMsgC_level_le hc Λ (m := m) (by omega)
        (foldsNC_level_le (lf := lf) (by omega) i cs hN hLw) cs'
      have := orC_steps_le (notC (closeMsgC c Λ m (foldsNC lf (laneOIC i cs)) cs')) (do
        let v ← wClaimSumC Φ (fun u x ↦ msgC m c.κ cs' u x)
        step (decide (v ≠ σ)))
      have := notC_steps_le (closeMsgC c Λ m (foldsNC lf (laneOIC i cs)) cs')
      have := hw cs'
      simp only [bind_steps, step_steps] at *
      unfold whirClosePrice
      omega
  simp only [Steps.violC, bind_steps]
  have : (decodeLanesC c m (foldsNC lf (laneOIC i cs))).val.length *
      (whirClosePrice N Lw + wClaimPrice 6 28 W (msgPrice 6 28) + 3 + 1) ≤
      whirListMax * (whirListMax * (2 * whirClosePrice N Lw + msgEqPrice 6 28 +
        2 * oodPrice 6 28 + 12) + whirClosePrice N Lw + wClaimPrice 6 28 W (msgPrice 6 28) +
          12) := by
    refine Nat.mul_le_mul hL ?_
    omega
  unfold whirTestPrice
  omega

/-- **`OodSep` at a level** on the lanes of a commitment, `m ≤ 6`: within
`whirTestPrice N Lw`. -/
theorem oodSepC_level_le {c : Params.Cert} (hc : WhirLevelOk c)
    (Λ : Finset (Fin (2 ^ (c.κ + c.R)))) {m : ℕ} (hm : m ≤ 6) (i : ℕ) (cs : List (ℕ × ℕ × Word))
    {N Lw : ℕ} (hN : cs.length ≤ N) (hLw : ∀ v, (wordOf cs i v).length ≤ Lw) (z : List E)
    (W : ℕ) : (Steps.oodSepC c Λ m (laneOIC i cs) z).steps ≤ whirTestPrice N Lw W := by
  have hd := decodeLanesC_level_le hc [] (by simpa using hm) i cs hN hLw
  simp only [foldsNC] at hd
  have hκ : c.κ ≤ 28 := by have := hc.2.2.2.2.1; omega
  have hL := (decodeLanesC_length_le hc.1 m (laneOIC i cs)).trans hc.2.2.2.2.2.2.1
  set L := (decodeLanesC c m (laneOIC i cs)).val with hLdef
  have hF : ∀ j v, (laneOIC i cs j v).steps ≤ 192 * (N + 3 * Lw + 13) := fun j v ↦
    (laneOIC_steps_le i cs hLw j v).trans (by omega)
  have hcl := fun cs' ↦ closeMsgC_level_le hc Λ hm hF cs'
  have hmsg : ∀ cs' u x, (msgC m c.κ cs' u x).steps ≤ msgPrice 6 c.κ := fun cs' u x ↦
    (le_of_eq (msgC_steps m c.κ cs' u x)).trans (msgPrice_mono hm)
  have hpair : ∀ cs' cs'', (orC (orC (orC (notC (closeMsgC c Λ m (laneOIC i cs) cs'))
      (notC (closeMsgC c Λ m (laneOIC i cs) cs'')))
      (msgEqC (fun u x ↦ msgC m c.κ cs' u x) (fun u x ↦ msgC m c.κ cs'' u x))) (do
      let a ← oodValC z (fun u x ↦ msgC m c.κ cs' u x)
      let b ← oodValC z (fun u x ↦ msgC m c.κ cs'' u x)
      step (decide (a ≠ b)))).steps ≤
      2 * whirClosePrice N Lw + msgEqPrice 6 28 + 2 * oodPrice 6 28 + 10 := fun cs' cs'' ↦ by
    have h1 := hcl cs'
    have h2 := hcl cs''
    have h3 := (msgEqC_steps_le hm (g := fun u x ↦ msgC m c.κ cs' u x)
      (g₂ := fun u x ↦ msgC m c.κ cs'' u x) (hmsg cs') (hmsg cs'')).trans (msgEqPrice_mono hκ)
    have h4 := (oodValC_steps_le hm z (g := fun u x ↦ msgC m c.κ cs' u x) (hmsg cs')).trans
      (oodPrice_mono hκ)
    have h5 := (oodValC_steps_le hm z (g := fun u x ↦ msgC m c.κ cs'' u x) (hmsg cs'')).trans
      (oodPrice_mono hκ)
    refine ((orC_steps_le _ _).trans (Nat.add_le_add_right (Nat.add_le_add ((orC_steps_le _ _).trans
      (Nat.add_le_add_right (Nat.add_le_add ((orC_steps_le _ _).trans (Nat.add_le_add_right
        (Nat.add_le_add (notC_steps_le _) (notC_steps_le _)) 1)) h3) 1)) (le_refl _)) 1)).trans ?_
    simp only [bind_steps, step_steps]
    unfold whirClosePrice at *
    omega
  have ha := all_steps_le (fun cs' ↦ Counted.all L fun cs'' ↦ orC (orC (orC
      (notC (closeMsgC c Λ m (laneOIC i cs) cs')) (notC (closeMsgC c Λ m (laneOIC i cs) cs'')))
      (msgEqC (fun u x ↦ msgC m c.κ cs' u x) (fun u x ↦ msgC m c.κ cs'' u x))) (do
      let a ← oodValC z (fun u x ↦ msgC m c.κ cs' u x)
      let b ← oodValC z (fun u x ↦ msgC m c.κ cs'' u x)
      step (decide (a ≠ b))))
    (L.length * (2 * whirClosePrice N Lw + msgEqPrice 6 28 + 2 * oodPrice 6 28 + 10 + 1) + 1) L
    fun cs' _ ↦ all_steps_le _ _ L fun cs'' _ ↦ hpair cs' cs''
  simp only [Steps.oodSepC, bind_steps]
  rw [← hLdef]
  have : L.length * (L.length * (2 * whirClosePrice N Lw + msgEqPrice 6 28 + 2 * oodPrice 6 28 +
      10 + 1) + 1 + 1) ≤ whirListMax * (whirListMax * (2 * whirClosePrice N Lw +
        msgEqPrice 6 28 + 2 * oodPrice 6 28 + 12) + whirClosePrice N Lw + 12) := by
    have : L.length * (2 * whirClosePrice N Lw + msgEqPrice 6 28 + 2 * oodPrice 6 28 + 10 + 1) + 1
        + 1 ≤ whirListMax * (2 * whirClosePrice N Lw + msgEqPrice 6 28 + 2 * oodPrice 6 28 + 12) +
          whirClosePrice N Lw + 12 := by
      have := Nat.mul_le_mul_right (2 * whirClosePrice N Lw + msgEqPrice 6 28 + 2 * oodPrice 6 28 +
        10 + 1) hL
      have : whirListMax * (2 * whirClosePrice N Lw + msgEqPrice 6 28 + 2 * oodPrice 6 28 + 10 + 1)
          ≤ whirListMax * (2 * whirClosePrice N Lw + msgEqPrice 6 28 + 2 * oodPrice 6 28 + 12) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    exact Nat.mul_le_mul hL this
  have : whirListMax * (whirListMax * (2 * whirClosePrice N Lw + msgEqPrice 6 28 +
      2 * oodPrice 6 28 + 12) + whirClosePrice N Lw + 12) ≤ whirListMax * (whirListMax *
        (2 * whirClosePrice N Lw + msgEqPrice 6 28 + 2 * oodPrice 6 28 + 12) +
          whirClosePrice N Lw + wClaimPrice 6 28 W (msgPrice 6 28) + 12) :=
    Nat.mul_le_mul_left _ (by omega)
  unfold whirTestPrice
  omega

end
end Recursion.Steps
