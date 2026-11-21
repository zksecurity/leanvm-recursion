/-
  Recursion.ErasureCost.BackwardCost

  The price of the backward pass, compiled.
-/

module

public import Recursion.ErasureCost.Backward
public import Recursion.ErasureCost.IndexCost
import all LeanVM.Protocol.Extraction.Fast.Lookup

/-!
# The price of the backward pass

* the lanes of a column (`lanesOfC_cost`) and of a level's columns (`laneTableC_cost`), a fold
  (`halveLanesC_cost`) and the folds of a column (`foldLanesMC_cost`);
* **`agreeingMC_cost`**, **`levelMC_cost`**, **`joinMC_cost`**: a level's agreeing columns, a level,
  the lanes joined;
* **`backwardMC_cost`**: the levels from the last to the first, within `backwardPrice`, on levels
  and commitments that fit (`Fits`);
* **`backwardTopC_cost`**: with the committed words inverted through the list's index first.
-/

namespace Recursion.ErasureCost

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Cost.Bounds.PMFFT LeanVM.Cost.Library
open LeanVM.Cost.Extractor LeanVM.Parameters LeanVM.Extraction LeanVM.Extraction.Fast
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Verifier

public section

attribute [local instance] lexOrd

variable (P : MachineProgram)

/-! ## A column's lanes -/

theorem length_extRow_le : ∀ l : List K, (extRow l).length ≤ l.length
  | [] => le_rfl
  | [_] => by simp [extRow]
  | [_, _] => by simp [extRow]
  | _ :: _ :: _ :: l => by
    simp only [extRow, List.length_cons]
    have := length_extRow_le l
    omega

theorem length_lanesOf_le (i : ℕ) (row : List K) : (lanesOf i row).length ≤ row.length := by
  unfold lanesOf
  split
  · simp
  · exact length_extRow_le row

theorem extRowC_cost (hP : Includes P extRowC.costDeps) :
    ∀ l : List K, machineCost P extRowC.costIdx [encodeValue l] ≤ 8 * l.length + 21
  | [] => by rw [extRowC.costEq_nil P hP]; omega
  | [_] => by rw [extRowC.costEq_cons P hP]; simp
  | [_, _] => by rw [extRowC.costEq_cons P hP]; simp
  | _ :: _ :: _ :: l => by
    rw [extRowC.costEq_cons P hP]
    have := extRowC_cost hP l
    dsimp only
    simp only [List.length_cons]
    omega

/-- **A column's lanes** (`lanesOf`), level `i < 2^64`: `31` a word and `27`. -/
theorem lanesOfC_cost (hP : Includes P lanesOfC.costDeps) {i : ℕ} (hi : i < 2 ^ 64) (row : List K) :
    machineCost P lanesOfC.costIdx [encodeValue i, encodeValue row] ≤ 31 * row.length + 27 := by
  rw [lanesOfC.costEq P hP, limbs_of_lt hi]
  have h1 := reverseAux_cost P (by includes) row []
  have h2 := map_cost P (by includes) _ (.closure lanesOfC.lam0.costIdx [])
    (fun a ↦ RunsApp.of_spec (lanesOfC.lam0.costSpec P (by includes) a)) 7 row.reverse
    (fun a _ ↦ by rw [appCost_fn, List.nil_append, lanesOfC.lam0.costEq P (by includes),
      List.length_nil])
  have h3 := extRowC_cost P (by includes) row
  rw [List.length_reverse] at h2
  split_ifs <;> omega

/-- **The lanes of a level's `n` columns** (`laneTable`), `n < 2^64`, a word of height `h < 64`
with leaves of at most `w` words: within `laneTablePrice n w`. -/
theorem laneTableC_cost (hP : Includes P laneTableC.costDeps) {i : ℕ} (hi : i < 2 ^ 64) (h n : ℕ)
    (hn : n < 2 ^ 64)
    (hh : h < 64) (lv : Array (List K)) (w : ℕ) (hw : ∀ v, (lv.getD v []).length ≤ w) :
    machineCost P laneTableC.costIdx [encodeValue i, encodeValue h, encodeValue n, encodeValue lv] ≤
      laneTablePrice n w := by
  rw [laneTableC.costEq P hP]
  have hof := ofFnFrom_cost P (by includes) (n := n) hn _
    (.closure laneTableC.lam0.costIdx [encodeValue i, encodeValue h, encodeValue n,
      encodeValue lv])
    (fun v ↦ RunsApp.of_spec (laneTableC.lam0.costSpec P (by includes) i h n lv v)) (32 * w + 42)
    (fun v ↦ by
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [laneTableC.lam0.costEq P (by includes)]
      have hv := v.isLt
      have h1 := lanesOfC_cost P (by includes) hi (lv.getD (v.val % 2 ^ h) [])
      have h2 := length_lanesOf_le i (lv.getD (v.val % 2 ^ h) [])
      have h3 := hw (v.val % 2 ^ h)
      rw [limbs_shift hh, limbs_of_lt (by omega : h < 2 ^ 64), limbs_of_lt (by omega : v.val < 2 ^ 64),
        limbs_two_pow hh]
      simp only [max_self, Nat.mul_one]
      omega) 0 (Nat.zero_le _)
  rw [ofFnFrom_length]
  simp only [Nat.sub_zero] at hof
  unfold laneTablePrice
  have e : (32 * w + 42 + 16) * n + n = (32 * w + 59) * n := by ring
  omega

/-! ## The folds -/

theorem size_halveLanes (c : E) (a : Array E) : (halveLanes c a).size = (a.size + 1) / 2 :=
  Array.size_ofFn

/-- **One fold** (`halveLanes`) of at most `2^62` lanes: `408` a lane it outputs and `19`. -/
theorem halveLanesC_cost (hP : Includes P halveLanesC.costDeps) (c : E) (a : Array E)
    (ha : a.size < 2 ^ 62) :
    machineCost P halveLanesC.costIdx [encodeValue c, encodeValue a] ≤
      408 * ((a.size + 1) / 2) + 19 := by
  rw [halveLanesC.costEq P hP]
  have hof := ofFnFrom_cost P (by includes) (n := (a.size + 1) / 2) (by omega) _
    (.closure halveLanesC.lam0.costIdx [encodeValue c, encodeValue a])
    (fun j ↦ RunsApp.of_spec (halveLanesC.lam0.costSpec P (by includes) c a j)) 391
    (fun j ↦ by
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [halveLanesC.lam0.costEq P (by includes)]
      have hj := j.isLt
      rw [limbs_of_lt (by omega : 2 * j.val < 2 ^ 64), limbs_of_lt (by omega : j.val < 2 ^ 64),
        limbs_of_lt (by omega : 2 * j.val + 1 < 2 ^ 64)]
      simp only [max_self]
      omega) 0 (Nat.zero_le _)
  rw [ofFnFrom_length, limbs_of_lt (by omega : a.size + 1 < 2 ^ 64),
    limbs_of_lt (by omega : a.size < 2 ^ 64)]
  simp only [max_self, Nat.sub_zero] at hof ⊢
  omega

theorem foldLanes_loop_cost (hP : Includes P foldLanesMC.costDeps) :
    ∀ (lf : List E) (a : Array E), a.size < 2 ^ 62 →
      machineCost P listFoldl.costIdx [.closure foldLanesMC.lam0.costIdx [], encodeValue a,
        encodeValue lf] ≤ 408 * (a.size + lf.length) + 33 * lf.length + 3
  | [], a, _ => by
    rw [listFoldl.costEq_nil P (by includes) (fun a c ↦ halveLanes c a) _
      (fun a c ↦ RunsApp.of_spec (foldLanesMC.lam0.costSpec P (by includes) a c))]
    omega
  | c :: lf, a, ha => by
    rw [listFoldl.costEq_cons P (by includes) (fun a c ↦ halveLanes c a) _
      (fun a c ↦ RunsApp.of_spec (foldLanesMC.lam0.costSpec P (by includes) a c))]
    have h1 := halveLanesC_cost P (by includes) c a ha
    have h2 := foldLanes_loop_cost hP lf (halveLanes c a) (by rw [size_halveLanes]; omega)
    rw [size_halveLanes] at h2
    simp only [appCost_fn, List.nil_append, List.length_nil, Nat.add_zero, List.length_cons]
    rw [foldLanesMC.lam0.costEq P (by includes)]
    omega

/-- **The folds of a column's lanes** (`foldLanesM`), at most `2^62` lanes: within
`foldLanesPrice a.size lf.length`. -/
theorem foldLanesMC_cost (hP : Includes P foldLanesMC.costDeps) (lf : List E) (a : Array E)
    (ha : a.size < 2 ^ 62) :
    machineCost P foldLanesMC.costIdx [encodeValue lf, encodeValue a] ≤
      foldLanesPrice a.size lf.length := by
  rw [foldLanesMC.costEq P hP]
  have := foldLanes_loop_cost P hP lf a ha
  unfold foldLanesPrice
  omega

/-! ## A level -/

theorem mem_agreeingM {κ R : ℕ} {c : ℕ × ℕ × Array (List K)} {lanes : Array (Array E)}
    {lf : List E} {G : Array E} {v : ℕ} (hv : v ∈ agreeingM κ R c lanes lf G) :
    v < 2 ^ (κ + R) := by
  obtain ⟨a, ha, hav⟩ := List.mem_filterMap.1 hv
  have ha := List.mem_range.1 ha
  have hva : a = v := by
    dsimp only at hav
    split_ifs at hav
    all_goals simp_all
  omega

theorem pairwise_agreeingM (κ R : ℕ) (c : ℕ × ℕ × Array (List K)) (lanes : Array (Array E))
    (lf : List E) (G : Array E) : (agreeingM κ R c lanes lf G).Pairwise (· < ·) := by
  unfold agreeingM
  refine (List.pairwise_lt_range (n := 2 ^ (κ + R))).filterMap _ fun a a' h b hb b' hb' ↦ ?_
  dsimp only at hb hb'
  split_ifs at hb hb'
  all_goals simp_all

theorem length_agreeingM_le (κ R : ℕ) (c : ℕ × ℕ × Array (List K)) (lanes : Array (Array E))
    (lf : List E) (G : Array E) : (agreeingM κ R c lanes lf G).length ≤ 2 ^ (κ + R) := by
  unfold agreeingM
  exact (List.length_filterMap_le _ _).trans (by rw [List.length_range])

/-- **A level's agreeing columns** (`agreeingM`), `κ + R ≤ 40`, a commitment of height below `64`
and width `w < 2^40` whose leaves have at most `w` words, lanes of at most `w` entries, a message
of `g < 2^40` coefficients: within `agreePrice κ R lf.length w g`. -/
theorem agreeingMC_cost (hP : Includes P agreeingMC.costDeps) {κ R : ℕ} (hκR : κ + R ≤ 40)
    (c : ℕ × ℕ × Array (List K)) (hc1 : c.1 < 64) (hc2 : c.2.1 < 2 ^ 40)
    (hrows : ∀ v, (c.2.2.getD v []).length ≤ c.2.1) (lanes : Array (Array E))
    (hl : ∀ v, (lanes.getD v #[]).size ≤ c.2.1) (lf : List E) (G : Array E) :
    machineCost P agreeingMC.costIdx [encodeValue κ, encodeValue R, encodeValue c,
      encodeValue lanes, encodeValue lf, encodeValue G] ≤
      agreePrice κ R lf.length c.2.1 G.size := by
  rw [agreeingMC.costEq P hP]
  have hn : 2 ^ (κ + R) ≤ 2 ^ 40 := Nat.pow_le_pow_right (by norm_num) hκR
  have m0 := map_cost P (by includes) _ (.closure agreeingMC.lam0.costIdx [])
    (fun x ↦ RunsApp.of_spec (agreeingMC.lam0.costSpec P (by includes) x)) 2 G.toList
    (fun x _ ↦ by rw [appCost_fn, List.nil_append, agreeingMC.lam0.costEq P (by includes),
      List.length_nil])
  have m1 := map_cost P (by includes) _ (.closure agreeingMC.lam1.costIdx [])
    (fun x ↦ RunsApp.of_spec (agreeingMC.lam1.costSpec P (by includes) x)) 2 G.toList
    (fun x _ ↦ by rw [appCost_fn, List.nil_append, agreeingMC.lam1.costEq P (by includes),
      List.length_nil])
  have m2 := map_cost P (by includes) _ (.closure agreeingMC.lam2.costIdx [])
    (fun x ↦ RunsApp.of_spec (agreeingMC.lam2.costSpec P (by includes) x)) 2 G.toList
    (fun x _ ↦ by rw [appCost_fn, List.nil_append, agreeingMC.lam2.costEq P (by includes),
      List.length_nil])
  have f0 := novelFwd_cost P (by includes) κ R (by omega) (G.map (·.limb 0))
  have f1 := novelFwd_cost P (by includes) κ R (by omega) (G.map (·.limb 1))
  have f2 := novelFwd_cost P (by includes) κ R (by omega) (G.map (·.limb 2))
  have hr := rangeLoop_cost P (by includes) (2 ^ (κ + R)) [] (by omega)
  have hfm := filterMap_cost P (by includes) _
    (.closure agreeingMC.lam3.costIdx [encodeValue c, encodeValue lanes, encodeValue lf,
      encodeValue (novelFwd κ R (G.map (·.limb 0))), encodeValue (novelFwd κ R (G.map (·.limb 2))),
      encodeValue (novelFwd κ R (G.map (·.limb 1))), encodeValue (2 ^ c.1)])
    (fun v ↦ RunsApp.of_spec (agreeingMC.lam3.costSpec P (by includes) c lanes lf _ _ _ _ v))
    (foldLanesPrice c.2.1 lf.length + 8 * c.2.1 + 98) (List.range (2 ^ (κ + R)))
    (fun v hv ↦ by
      have hv := List.mem_range.1 hv
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [agreeingMC.lam3.costEq P (by includes)]
      have hrow := hrows (v % 2 ^ c.1)
      have h1 := length_cost P (by includes) (c.2.2.getD (v % 2 ^ c.1) []) (by omega)
      have h2 := foldLanesMC_cost P (by includes) lf (lanes.getD v #[])
        (by have := hl v; omega)
      have h3 : foldLanesPrice (lanes.getD v #[]).size lf.length ≤
          foldLanesPrice c.2.1 lf.length := by
        unfold foldLanesPrice; have := hl v; omega
      rw [limbs_of_lt (by omega : v < 2 ^ 64), limbs_two_pow hc1,
        limbs_of_lt (by omega : (c.2.2.getD (v % 2 ^ c.1) []).length < 2 ^ 64),
        limbs_of_lt (by omega : c.2.1 < 2 ^ 64)]
      simp only [max_self, Nat.mul_one]
      split_ifs <;> omega)
  rw [List.length_range] at hfm
  simp only [List.length_map, Array.length_toList] at m0 m1 m2 ⊢
  rw [limbs_shift hc1, limbs_of_lt (by omega : c.1 < 2 ^ 64), limbs_of_lt (by omega : κ + R < 2 ^ 64),
    limbs_of_lt (by omega : κ < 2 ^ 64), limbs_of_lt (by omega : R < 2 ^ 64), limbs_shift (by omega)]
  simp only [max_self]
  unfold agreePrice
  have e : (foldLanesPrice c.2.1 lf.length + 8 * c.2.1 + 98 + 16) * 2 ^ (κ + R) + 15 * 2 ^ (κ + R) =
      (foldLanesPrice c.2.1 lf.length + 8 * c.2.1 + 129) * 2 ^ (κ + R) := by ring
  omega

theorem size_laneTable_getD_le (i h n : ℕ) (lv : Array (List K)) (w : ℕ)
    (hw : ∀ v, (lv.getD v []).length ≤ w) (v : ℕ) :
    ((laneTable i h n lv).getD v #[]).size ≤ w := by
  unfold laneTable
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  split
  · simp only [Option.getD_some, List.size_toArray]
    exact (length_lanesOf_le _ _).trans (hw _)
  · simp

/-- **A level** (`levelM`), `κ + R ≤ 40`, `ℓ < 64` fold challenges, a commitment of height below
`64` and width `w < 2^40` whose leaves have at most `w` words, a message of `g < 2^40`
coefficients: within `levelPrice κ R ℓ w g`. -/
theorem levelMC_cost (hP : Includes P levelMC.costDeps) {i : ℕ} (hi : i < 2 ^ 64) {κ R ℓ : ℕ}
    (hκR : κ + R ≤ 40)
    (hℓ : ℓ < 64) (c : ℕ × ℕ × Array (List K)) (hc1 : c.1 < 64) (hc2 : c.2.1 < 2 ^ 40)
    (hrows : ∀ v, (c.2.2.getD v []).length ≤ c.2.1) (lf : List E) (hlf : lf.length = ℓ)
    (G : Array E) :
    machineCost P levelMC.costIdx [encodeValue i, encodeValue κ, encodeValue R, encodeValue ℓ,
      encodeValue c, encodeValue lf, encodeValue G] ≤ levelPrice κ R ℓ c.2.1 G.size := by
  rw [levelMC.costEq P hP]
  have hn : 2 ^ (κ + R) ≤ 2 ^ 40 := Nat.pow_le_pow_right (by norm_num) hκR
  have hN : 2 ^ κ ≤ 2 ^ (κ + R) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have c1 := laneTableC_cost P (by includes) hi c.1 (2 ^ (κ + R)) (by omega) hc1 c.2.2 c.2.1 hrows
  have c2 := agreeingMC_cost P (by includes) hκR c hc1 hc2 hrows
    (laneTable i c.1 (2 ^ (κ + R)) c.2.2) (size_laneTable_getD_le i c.1 _ c.2.2 c.2.1 hrows) lf G
  rw [hlf] at c2
  have hS := length_agreeingM_le κ R c (laneTable i c.1 (2 ^ (κ + R)) c.2.2) lf G
  have c3 := length_cost P (by includes) (agreeingM κ R c (laneTable i c.1 (2 ^ (κ + R)) c.2.2) lf G)
    (by omega)
  rw [limbs_shift (by omega), limbs_of_lt (by omega : κ + R < 2 ^ 64), limbs_shift (by omega),
    limbs_of_lt (by omega : κ < 2 ^ 64), limbs_of_lt (by omega : R < 2 ^ 64),
    limbs_two_pow (by omega),
    limbs_of_lt (by omega : (agreeingM κ R c (laneTable i c.1 (2 ^ (κ + R)) c.2.2) lf G).length <
      2 ^ 64)]
  simp only [max_self]
  unfold levelPrice
  split_ifs with h
  · have c4 := take_cost P (by includes) (2 ^ κ)
      (agreeingM κ R c (laneTable i c.1 (2 ^ (κ + R)) c.2.2) lf G) (by omega)
    have c5 := levelDecodeMC_cost P (by includes) hκR hℓ
      ((agreeingM κ R c (laneTable i c.1 (2 ^ (κ + R)) c.2.2) lf G).take (2 ^ κ))
      (by rw [List.length_take]; omega)
      (fun v hv ↦ mem_agreeingM (List.mem_of_mem_take hv)) _
      (.closure levelMC.lam0.costIdx [encodeValue (laneTable i c.1 (2 ^ (κ + R)) c.2.2)])
      (fun u v ↦ RunsApp.of_spec (levelMC.lam0.costSpec P (by includes) _ u v)) 15
      (fun u v ↦ by
        simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons,
          List.length_nil]
        rw [levelMC.lam0.costEq P (by includes)])
    omega
  · omega

theorem size_joinM (κ ℓ : ℕ) (LA : Array (Array E)) : (joinM κ ℓ LA).size = 2 ^ κ :=
  Array.size_ofFn

/-- **The lanes joined** (`joinM`), `κ, ℓ < 64`: within `joinPrice κ`. -/
theorem joinMC_cost (hP : Includes P joinMC.costDeps) {κ ℓ : ℕ} (hκ : κ < 64) (hℓ : ℓ < 64)
    (LA : Array (Array E)) :
    machineCost P joinMC.costIdx [encodeValue κ, encodeValue ℓ, encodeValue LA] ≤ joinPrice κ := by
  rw [joinMC.costEq P hP]
  have hN : 2 ^ κ < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hκ
  have hof := ofFnFrom_cost P (by includes) (n := 2 ^ κ) hN _
    (.closure joinMC.lam0.costIdx [encodeValue κ, encodeValue ℓ, encodeValue LA])
    (fun p ↦ RunsApp.of_spec (joinMC.lam0.costSpec P (by includes) κ ℓ LA p)) 25
    (fun p ↦ by
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [joinMC.lam0.costEq P (by includes)]
      have := p.isLt
      rw [limbs_shift hℓ, limbs_of_lt (by omega : ℓ < 2 ^ 64), limbs_of_lt (by omega : p.val < 2 ^ 64),
        limbs_two_pow hℓ]
      simp only [max_self, Nat.mul_one]
      omega) 0 (Nat.zero_le _)
  rw [ofFnFrom_length, limbs_shift hκ, limbs_of_lt (by omega : κ < 2 ^ 64)]
  simp only [max_self, Nat.sub_zero] at hof ⊢
  unfold joinPrice
  omega

/-! ## The levels -/

/-- **A commitment the price of a level assumes**: a word of height below `64` and width below
`2^40` whose leaves have at most that many words. -/
def CommitFits (c : ℕ × ℕ × Array (List K)) : Prop :=
  c.1 < 64 ∧ c.2.1 < 2 ^ 40 ∧ ∀ v, (c.2.2.getD v []).length ≤ c.2.1

/-- **A level the price assumes**, after `pre` fold variables of a stack of `2^μ` rows: its folds
within the stack, its code with `κ + R ≤ 40`, fewer than `64` lane bits and as many fold
challenges. -/
def LevelFits (μ pre : ℕ) (level : Whir.Level) (lf : List E) : Prop :=
  pre + level.fold ≤ μ ∧ μ - (pre + level.fold) + level.logInvRate ≤ 40 ∧ level.fold < 64 ∧
    lf.length = level.fold

/-- **The levels the price of the backward pass assumes**: every level fits, and the lane bits of
every level after the first are fewer than `64`. -/
def Fits (μ : ℕ) : ℕ → List Whir.Level → List (List E) → Prop
  | pre, [level], [lf] => LevelFits μ pre level lf
  | pre, level :: next :: rest, lf :: lfs =>
    LevelFits μ pre level lf ∧ next.fold < 64 ∧ Fits μ (pre + level.fold) (next :: rest) lfs
  | _, _, _ => True

theorem commitFits_headD {cs : List (ℕ × ℕ × Array (List K))} (hcs : ∀ c ∈ cs, CommitFits c) :
    CommitFits (cs.headD (0, 0, #[])) := by
  cases cs with
  | nil => exact ⟨by norm_num, by norm_num, fun v ↦ by simp⟩
  | cons c cs => exact hcs c List.mem_cons_self

theorem headD_map_width (cs : List (ℕ × ℕ × Array (List K))) :
    (cs.map (·.2.1)).headD 0 = (cs.headD (0, 0, #[])).2.1 := by
  cases cs <;> rfl

/-- **The backward pass** (`backwardM`), `μ ≤ 64`, on levels and commitments that fit: within
`backwardPrice μ pre` of the levels' folds and rate exponents, the commitments' widths and the
residual's length. -/
theorem backwardMC_cost (hP : Includes P backwardMC.costDeps) (μ : ℕ) (hμ : μ ≤ 64) :
    ∀ (levels : List Whir.Level) (i pre : ℕ) (lfs : List (List E))
      (cs : List (ℕ × ℕ × Array (List K))) (res : List E), i + levels.length ≤ 64 →
      Fits μ pre levels lfs → (∀ c ∈ cs, CommitFits c) →
      machineCost P backwardMC.costIdx [encodeValue μ, encodeValue i, encodeValue pre,
        encodeValue levels, encodeValue lfs, encodeValue cs, encodeValue res] ≤
        backwardPrice μ pre (levels.map fun l ↦ (l.fold, l.logInvRate)) (cs.map (·.2.1))
          res.length
  | [], i, pre, lfs, cs, res, _, _, _ => by
    rw [backwardMC.costEq P hP]
    simp [backwardPrice]
  | [level], i, pre, [], cs, res, _, _, _ => by
    rw [backwardMC.costEq P hP]
    simp [backwardPrice]
  | [level], i, pre, [lf], cs, res, hi, hF, hcs => by
    rw [backwardMC.costEq P hP]
    obtain ⟨h1, h2, h3, h4⟩ := hF
    obtain ⟨hc1, hc2, hc3⟩ := commitFits_headD hcs
    have := levelMC_cost P (by includes) (i := i) (by omega) h2 h3 _ hc1 hc2 hc3 lf h4 res.toArray
    rw [List.size_toArray] at this
    simp only [List.map_cons, List.map_nil, backwardPrice, headD_map_width]
    rw [limbs_of_lt (by omega : pre + level.fold < 2 ^ 64), limbs_of_lt (by omega : pre < 2 ^ 64),
      limbs_of_lt (by omega : level.fold < 2 ^ 64), limbs_of_lt (by omega : μ < 2 ^ 64)]
    simp only [max_self]
    cases cs <;> simp only [List.headD_nil, List.headD_cons] at * <;> omega
  | [level], i, pre, lf :: lf' :: lfs, cs, res, _, _, _ => by
    rw [backwardMC.costEq P hP]
    simp [backwardPrice]
  | level :: next :: rest, i, pre, [], cs, res, _, _, _ => by
    rw [backwardMC.costEq P hP]
    simp [backwardPrice]
  | level :: next :: rest, i, pre, lf :: lfs, cs, res, hi, hF, hcs => by
    rw [backwardMC.costEq P hP]
    obtain ⟨⟨h1, h2, h3, h4⟩, hnext, hF'⟩ := hF
    obtain ⟨hc1, hc2, hc3⟩ := commitFits_headD hcs
    have hi' : i + 1 < 2 ^ 64 := by simp only [List.length_cons] at hi; omega
    have ih := backwardMC_cost hP μ hμ (next :: rest) (i + 1) (pre + level.fold) lfs cs.tail res
      (by simp only [List.length_cons] at hi ⊢; omega) hF'
      (fun c hc ↦ hcs c (List.mem_of_mem_tail hc))
    have hj := joinMC_cost P (by includes) (κ := μ - (pre + level.fold)) (by omega) hnext
    have hb := bind_cost P (by includes) _
      (.closure backwardMC.lam0.costIdx [encodeValue lf, encodeValue next, encodeValue level,
        encodeValue μ, encodeValue i, encodeValue pre, encodeValue cs])
      (fun LA ↦ RunsApp.of_spec (backwardMC.lam0.costSpec P (by includes) lf next level μ i pre cs
        LA))
      (joinPrice (μ - (pre + level.fold)) +
        levelPrice (μ - (pre + level.fold)) level.logInvRate level.fold
          (cs.headD (0, 0, #[])).2.1 (2 ^ (μ - (pre + level.fold))) + 42)
      (fun LA ↦ by
        simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons,
          List.length_nil]
        rw [backwardMC.lam0.costEq P (by includes)]
        have hl := levelMC_cost P (by includes) (i := i) (by omega) h2 h3 _ hc1 hc2 hc3 lf h4
          (joinM (μ - (pre + level.fold)) next.fold LA)
        rw [size_joinM] at hl
        have hj' := hj LA
        rw [limbs_of_lt (by omega : pre + level.fold < 2 ^ 64),
          limbs_of_lt (by omega : pre < 2 ^ 64), limbs_of_lt (by omega : level.fold < 2 ^ 64),
          limbs_of_lt (by omega : μ < 2 ^ 64)]
        simp only [max_self]
        cases cs <;> simp only [List.headD_nil, List.headD_cons] at * <;> omega)
      (backwardM μ (i + 1) (pre + level.fold) (next :: rest) lfs cs.tail res)
    simp only [List.map_cons, backwardPrice, headD_map_width]
    simp only [List.map_cons] at ih
    rw [List.map_tail] at ih
    rw [limbs_of_lt hi', limbs_of_lt (by omega : i < 2 ^ 64),
      limbs_of_lt (by omega : pre + level.fold < 2 ^ 64), limbs_of_lt (by omega : pre < 2 ^ 64),
      limbs_of_lt (by omega : level.fold < 2 ^ 64)]
    simp only [max_self]
    cases cs <;> simp only [List.headD_nil, List.headD_cons, List.tail_nil, List.tail_cons] at * <;>
      omega

/-! ## From the roots -/

theorem length_markedLeaves_getD_le (pre : Digest → ℕ → Option Bytes) (w : ℕ) :
    ∀ (h : ℕ) (d : Digest) (v : ℕ), ((markedLeaves pre w h d).getD v []).length ≤ w
  | 0, d, v => by
    simp only [markedLeaves, Array.getD_eq_getD_getElem?]
    rcases v with _ | v
    · cases pre d (8 * w) <;> simp [bytesWords, bytesLanes_length]
    · simp
  | h + 1, d, v => by
    rw [markedLeaves]
    split
    · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append]
      split
      · rw [← Array.getD_eq_getD_getElem?]; exact length_markedLeaves_getD_le pre w h _ _
      · rw [← Array.getD_eq_getD_getElem?]; exact length_markedLeaves_getD_le pre w h _ _
    · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
      split <;> simp

theorem commitFits_leavesOfRoots (idx : SortedMap (List UInt64 × ℕ) Hits)
    {roots : List (Digest × ℕ × ℕ)} (hr : ∀ r ∈ roots, r.2.1 < 64 ∧ r.2.2 < 2 ^ 40) :
    ∀ c ∈ leavesOfRoots idx roots, CommitFits c := by
  intro c hc
  obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hc
  exact ⟨(hr r hr').1, (hr r hr').2, length_markedLeaves_getD_le _ _ _ _⟩

/-- **The committed words' inversions** through the list's index (`leavesOfRoots`), `N + 2 ≤ 2^D`
listed inputs, roots of height below `64` and width below `2^40`: within
`inversionsPrice (lookupPrice D W)` of their heights and widths. -/
theorem leavesOfRootsC_cost (hP : Includes P leavesOfRootsC.costDeps) (L : List Bytes) (D W : ℕ)
    (hW : ∀ x, x ≤ 2 * 2 ^ D → limbCount x ≤ W) (hN : L.length + 2 ≤ 2 ^ D)
    (roots : List (Digest × ℕ × ℕ)) (hr : ∀ r ∈ roots, r.2.1 < 64 ∧ r.2.2 < 2 ^ 40) :
    machineCost P leavesOfRootsC.costIdx [encodeValue (listedIndexOf L), encodeValue roots] ≤
      inversionsPrice (lookupPrice D W) (roots.map fun r ↦ (r.2.1, r.2.2)) := by
  rw [leavesOfRootsC.costEq P hP]
  have := map_cost_sum P (by includes) _ (.closure leavesOfRootsC.lam0.costIdx
      [encodeValue (listedIndexOf L)])
    (fun r ↦ RunsApp.of_spec (leavesOfRootsC.lam0.costSpec P (by includes) _ r))
    (fun r ↦ markedLeavesPrice (lookupPrice D W) r.2.2 r.2.1 + 23) roots
    (fun r hr' ↦ by
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [leavesOfRootsC.lam0.costEq P (by includes)]
      have := markedLeavesInC_cost P (by includes) (TreeProgram.listedEvaluationsOf L)
        (fun p hp ↦ by have := (mem_listedEvaluationsOf hp).2; omega) D W hW
        (by have := length_listedEvaluationsOf_le L; omega) r.2.2 r.2.1
        (by have := (hr r hr').2; omega) (hr r hr').1 r.1
      rw [show listedIndexOf L = preimageIndex (TreeProgram.listedEvaluationsOf L) from rfl]
      omega)
  unfold inversionsPrice
  simp only [List.map_map]
  have e : (roots.map fun r ↦ markedLeavesPrice (lookupPrice D W) r.2.2 r.2.1 + 23 + 13).sum =
      (roots.map ((fun x ↦ markedLeavesPrice (lookupPrice D W) x.2 x.1 + 36) ∘
        fun r ↦ (r.2.1, r.2.2))).sum := by
    congr 1
  omega

/-- **The backward pass from the roots** (`backwardTop`) through the list's index, `μ ≤ 64`, at
most `64` levels that fit, roots of height below `64` and width below `2^40`: within
`backwardTopPrice`. -/
theorem backwardTopC_cost (hP : Includes P backwardTopC.costDeps) (μ : ℕ) (hμ : μ ≤ 64)
    (L : List Bytes) (D W : ℕ) (hW : ∀ x, x ≤ 2 * 2 ^ D → limbCount x ≤ W)
    (hN : L.length + 2 ≤ 2 ^ D) (roots : List (Digest × ℕ × ℕ))
    (hr : ∀ r ∈ roots, r.2.1 < 64 ∧ r.2.2 < 2 ^ 40) (levels : List Whir.Level)
    (hlev : levels.length ≤ 64) (lfs : List (List E)) (hF : Fits μ 0 levels lfs) (res : List E) :
    machineCost P backwardTopC.costIdx [encodeValue μ, encodeValue (listedIndexOf L),
      encodeValue roots, encodeValue levels, encodeValue lfs, encodeValue res] ≤
      backwardTopPrice μ (lookupPrice D W) (levels.map fun l ↦ (l.fold, l.logInvRate))
        (roots.map fun r ↦ (r.2.1, r.2.2)) res.length := by
  rw [backwardTopC.costEq P hP]
  have h1 := leavesOfRootsC_cost P (by includes) L D W hW hN roots hr
  have h2 := backwardMC_cost P (by includes) μ hμ levels 0 0 lfs (leavesOfRoots (listedIndexOf L) roots)
    res (by omega) hF (commitFits_leavesOfRoots _ hr)
  have hw : (leavesOfRoots (listedIndexOf L) roots).map (·.2.1) =
      (roots.map fun r ↦ (r.2.1, r.2.2)).map (·.2) := by
    simp [leavesOfRoots, List.map_map, Function.comp_def]
  rw [hw] at h2
  unfold backwardTopPrice
  omega

end

end Recursion.ErasureCost
