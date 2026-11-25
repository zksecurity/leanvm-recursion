/-
  Recursion.Split.ProbTrial

  The private trial: a group followed on the tables from a new forward `U` query hits with
  probability at most `δ + eCouple g M`, at the adversary's queries and at the referee's calls.
-/

module

public import Recursion.Split.ProbEngine

/-!
# The private trial

Fix a split log `ℓ` of at most `n` entries, a new forward `U` query at `x` and a record `κ` with
`ShapeOk`. Over the completions of `ℓ`, the group of `κ` followed on the tables from the state
`V (U x)` hits (`HitT`) on at most `δ + eCouple g M` of them (`sum_ext_hitT_le`), with
`g = groupStates` and `M = n + w + 2g + 2`. The proof averages over the completions one answer
at a time; there is no coupling with an ideal tape, only the three costs of the paper's Lemma 4
at each state.

* **The view** (`viewOf`). The test reads the tables only at the batch `keys h` of the record's
  boundary `h`, at most `w` half queries (`GroupTest.card_keys`). The completions split by the
  answers there; within one part, doom along the group is the doom of any one of its tables
  (`GroupTest.reads`, `termF_congr`). A part is the set of completions of the log extended by the
  view, of at most `n + w` entries.
* **The alias** (`sum_ext_alias_le`). The answer `U x` lies in the known domain of `V` after the
  view with probability at most `(n + w) / (2^1600 - n)`: the `V` features are a function of `V`
  alone, and `U x` is a fresh answer of `U`.
* **A `U` draw** (`sum_ext_udraw_le`) costs the alias of its answer with the known domain of `V`;
  **a `V` draw** (`sum_ext_vdraw_le`) costs the difference between an average over fresh answers
  and over all states (`avg_fresh_le`) and the tail: the next squeeze's input, a function of the
  capacity, lies in the known domain of `U` with probability at most `|L| 2^-576`.
* **The group** (`sum_grpF_le`, `sum_grp1F_le`). From a state whose squeeze input is new, the
  group on the tables with `r` more squeezes is on average at most `esc` plus `r` costs `epsC M`:
  at a squeeze, a `U` draw and a `V` draw, then the challenge of a uniform state is uniform
  (`avg_esc_sample`). `grpF` is truncated, so the bound holds without its fuel running out.
* **The first state** (`sum_termF_first_le`). The state `V (U x)` is a `V` draw; the proof of
  work on its challenge passes with probability at most `2^-min(b, 64)` (`sum_powOk_div_le`), and
  the test's sparsity at the view's tables bounds `2^-min(b,64) esc` by `δ` (`rho_le`).

The trial theorems (`trialAt_adversary_le`, `trialAt_referee_le`) run the step engine with the
trial as the bad step at one position: the adversary's `s`-th query, or the `U` query of the
referee's `c`-th call after the adversary's log. They take the record as a function of the log
before the query and the address (`rec`), of the shape the decoder gives (`ShapeOk`), and the test
of any verifier program.
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom LeanVM.Protocol.EndToEnd.Sound
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/- The enumerations of `Digest` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## Costs -/

/-- The cost of averaging over the fresh answers after `a` entries: `a / (2^1600 - a)`. -/
noncomputable def aDisc (a : ℕ) : ℝ≥0∞ := a / (2 ^ 1600 - a)

/-- The cost of a capacity tail against `a` known inputs: `a / 2^576`. -/
noncomputable def aTail (a : ℕ) : ℝ≥0∞ := a / 2 ^ 576

/-- The cost of one state of a group on tables of at most `M` entries. -/
noncomputable def epsC (M : ℕ) : ℝ≥0∞ := 2 * M / (2 ^ 1600 - M) + M / 2 ^ 576

theorem aDisc_mono {a b : ℕ} (h : a ≤ b) : aDisc a ≤ aDisc b := by
  have h' : (a : ℝ≥0∞) ≤ b := by exact_mod_cast h
  exact ENNReal.div_le_div h' (tsub_le_tsub_left h' _)

theorem aTail_mono {a b : ℕ} (h : a ≤ b) : aTail a ≤ aTail b :=
  ENNReal.div_le_div_right (by exact_mod_cast h) _

theorem epsC_eq (M : ℕ) : epsC M = aDisc M + aDisc M + aTail M := by
  simp only [epsC, aDisc, aTail]
  rw [two_mul, ENNReal.add_div]

theorem eCouple_eq (g M : ℕ) : eCouple g M = g * epsC M := rfl

/-! ## Bounds and congruence of group values -/

section Groups

variable (F : KeccakState → KeccakState)

theorem grpF_le_one (D : List Ev → Prop) :
    ∀ (p : VerifierProgram Bool) (r : ℕ) (d : KeccakState) (h : List Ev), grpF D F p r d h ≤ 1
  | .sample _, r + 1, _, _ => by simp only [grpF]; exact grpF_le_one D _ _ _ _
  | .sample _, 0, _, _ => by simp only [grpF]; exact zero_le_one
  | .query i ps _, _, _, h => by
    simp only [grpF]
    split
    · exact grpF_le_one D _ _ _ _
    · exact zero_le_one
  | .ret _, _, _, h => by simp only [grpF]; exact esc_le_one D h _
  | .fail, _, _, h => by simp only [grpF]; exact esc_le_one D h _
  | .read _, _, _, h => by simp only [grpF]; exact esc_le_one D h _
  | .grind _ _, _, _, h => by simp only [grpF]; exact esc_le_one D h _
  | .commit _ _ _, _, _, h => by simp only [grpF]; exact esc_le_one D h _

theorem grp1F_le_one (D : List Ev → Prop) :
    ∀ (p : VerifierProgram Bool) (r : ℕ) (u : KeccakState) (h : List Ev), grp1F D F p r u h ≤ 1
  | .sample _, _, _, _ => by simp only [grp1F]; exact grpF_le_one F D _ _ _ _
  | .query i ps _, _, _, h => by
    simp only [grp1F]
    split
    · exact grp1F_le_one D _ _ _ _
    · exact zero_le_one
  | .ret _, _, _, h => by simp only [grp1F]; exact esc_le_one D h _
  | .fail, _, _, h => by simp only [grp1F]; exact esc_le_one D h _
  | .read _, _, _, h => by simp only [grp1F]; exact esc_le_one D h _
  | .grind _ _, _, _, h => by simp only [grp1F]; exact esc_le_one D h _
  | .commit _ _ _, _, _, h => by simp only [grp1F]; exact esc_le_one D h _

theorem powF_le_one (pw : Option (ℕ × E)) (u : KeccakState) : powF pw u ≤ 1 := by
  cases pw with
  | none => exact le_rfl
  | some bn => exact ind_le_one _

theorem termF_le_one (D : List Ev → Prop) (g : ℕ) (κ : Rom.Shape × KeccakState) :
    termF D F g κ ≤ 1 := by
  obtain ⟨s, u⟩ := κ
  cases s with
  | none => exact zero_le_one
  | st h p pw =>
    simp only [termF]
    calc ind (D h) * (powF pw u * grpF D F p (g - 1) u h) ≤ 1 * (1 * 1) := by
          gcongr
          · exact ind_le_one _
          · exact powF_le_one pw u
          · exact grpF_le_one F D _ _ _ _
      _ = 1 := by rw [one_mul, one_mul]
  | sq h p =>
    simp only [termF]
    calc ind (D h) * grp1F D F p (g - 1) u h ≤ 1 * 1 := by
          gcongr
          · exact ind_le_one _
          · exact grp1F_le_one F D _ _ _ _
      _ = 1 := one_mul 1

/-- Two doom predicates agree along the group from `h₀`. -/
def Agree (D D' : List Ev → Prop) (h₀ : List Ev) : Prop :=
  ∀ h, h₀ <+: h → NoBnd h₀ h → (D h ↔ D' h)

theorem agree_step {h₀ h : List Ev} (hp : h₀ <+: h) (hn : NoBnd h₀ h) {e : Ev}
    (he : ¬ Boundary (h ++ [e])) : h₀ <+: h ++ [e] ∧ NoBnd h₀ (h ++ [e]) :=
  ⟨hp.trans (List.prefix_append _ _),
    noBnd_trans hn (noBnd_append_single he) (List.prefix_append _ _)⟩

theorem esc_congr {D D' : List Ev → Prop} {h₀ : List Ev} (hA : Agree D D' h₀) :
    ∀ (h : List Ev) (p : VerifierProgram Bool), h₀ <+: h → NoBnd h₀ h → esc D h p = esc D' h p
  | h, .sample k, hp, hn => by
    rw [esc_sample, esc_sample]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    obtain ⟨hp', hn'⟩ := agree_step hp hn (not_boundary_append_sample h c)
    exact esc_congr hA _ _ hp' hn'
  | h, .query i ps k, hp, hn => by
    rw [esc_query, esc_query]
    split
    · obtain ⟨hp', hn'⟩ := agree_step hp hn (not_boundary_append_query h _)
      exact esc_congr hA _ _ hp' hn'
    · rfl
  | h, .ret true, hp, hn => by simp only [esc]; rw [propext (hA h hp hn)]
  | h, .ret false, _, _ => by simp only [esc]
  | h, .fail, _, _ => by simp only [esc]
  | h, .read _, hp, hn => by simp only [esc]; rw [propext (hA h hp hn)]
  | h, .grind _ _, hp, hn => by simp only [esc]; rw [propext (hA h hp hn)]
  | h, .commit _ _ _, hp, hn => by simp only [esc]; rw [propext (hA h hp hn)]

theorem grpF_congr {D D' : List Ev → Prop} {h₀ : List Ev} (hA : Agree D D' h₀) :
    ∀ (p : VerifierProgram Bool) (r : ℕ) (d : KeccakState) (h : List Ev), h₀ <+: h →
      NoBnd h₀ h → grpF D F p r d h = grpF D' F p r d h
  | .sample k, r + 1, d, h, hp, hn => by
    simp only [grpF]
    obtain ⟨hp', hn'⟩ := agree_step hp hn (not_boundary_append_sample h _)
    exact grpF_congr hA _ _ _ _ hp' hn'
  | .sample _, 0, _, _, _, _ => by simp only [grpF]
  | .query i ps k, r, d, h, hp, hn => by
    simp only [grpF]
    split
    · obtain ⟨hp', hn'⟩ := agree_step hp hn (not_boundary_append_query h _)
      exact grpF_congr hA _ _ _ _ hp' hn'
    · rfl
  | .ret _, _, _, h, hp, hn => by simp only [grpF]; exact esc_congr hA h _ hp hn
  | .fail, _, _, h, hp, hn => by simp only [grpF]; exact esc_congr hA h _ hp hn
  | .read _, _, _, h, hp, hn => by simp only [grpF]; exact esc_congr hA h _ hp hn
  | .grind _ _, _, _, h, hp, hn => by simp only [grpF]; exact esc_congr hA h _ hp hn
  | .commit _ _ _, _, _, h, hp, hn => by simp only [grpF]; exact esc_congr hA h _ hp hn

theorem grp1F_congr {D D' : List Ev → Prop} {h₀ : List Ev} (hA : Agree D D' h₀) :
    ∀ (p : VerifierProgram Bool) (r : ℕ) (u : KeccakState) (h : List Ev), h₀ <+: h →
      NoBnd h₀ h → grp1F D F p r u h = grp1F D' F p r u h
  | .sample _, _, _, h, hp, hn => by
    simp only [grp1F]
    obtain ⟨hp', hn'⟩ := agree_step hp hn (not_boundary_append_sample h _)
    exact grpF_congr F hA _ _ _ _ hp' hn'
  | .query i ps k, r, u, h, hp, hn => by
    simp only [grp1F]
    split
    · obtain ⟨hp', hn'⟩ := agree_step hp hn (not_boundary_append_query h _)
      exact grp1F_congr hA _ _ _ _ hp' hn'
    · rfl
  | .ret _, _, _, h, hp, hn => by simp only [grp1F]; exact esc_congr hA h _ hp hn
  | .fail, _, _, h, hp, hn => by simp only [grp1F]; exact esc_congr hA h _ hp hn
  | .read _, _, _, h, hp, hn => by simp only [grp1F]; exact esc_congr hA h _ hp hn
  | .grind _ _, _, _, h, hp, hn => by simp only [grp1F]; exact esc_congr hA h _ hp hn
  | .commit _ _ _, _, _, h, hp, hn => by simp only [grp1F]; exact esc_congr hA h _ hp hn

/-- The boundary history of a record. -/
def shapeHistory : Rom.Shape → List Ev
  | .none => []
  | .st h _ _ => h
  | .sq h _ => h

theorem termF_congr {D D' : List Ev → Prop} (g : ℕ) (κ : Rom.Shape) (u : KeccakState)
    (hA : Agree D D' (shapeHistory κ)) : termF D F g (κ, u) = termF D' F g (κ, u) := by
  cases κ with
  | none => rfl
  | st h p pw =>
    simp only [termF, shapeHistory] at hA ⊢
    rw [grpF_congr F hA p _ u h (List.prefix_refl h) (noBnd_refl h),
      show D h ↔ D' h from hA h (List.prefix_refl h) (noBnd_refl h)]
  | sq h p =>
    simp only [termF, shapeHistory] at hA ⊢
    rw [grp1F_congr F hA p _ u h (List.prefix_refl h) (noBnd_refl h),
      show D h ↔ D' h from hA h (List.prefix_refl h) (noBnd_refl h)]

end Groups

/-! ## Averages over a uniform state -/

theorem avg_const (c : ℝ≥0∞) : (∑ _u : KeccakState, c) / 2 ^ 1600 = c := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_kstate_ennreal, mul_comm,
    ENNReal.mul_div_cancel_right (pow_ne_zero _ two_ne_zero)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]

/-- The group with its first squeeze answered by `u`, from a fresh state: `esc` after `u`'s
challenge. -/
noncomputable def esc1 (D : List Ev → Prop) (u : KeccakState) :
    List Ev → VerifierProgram Bool → ℝ≥0∞
  | h, .sample k => esc D (h ++ [Ev.sample (challengeOf u)]) (k (challengeOf u))
  | h, .query i ps k => match answer h i ps with
    | some rows => esc1 D u (h ++ [Ev.query rows]) (k rows)
    | none => 0
  | h, .ret a => esc D h (.ret a)
  | h, .fail => esc D h .fail
  | h, .read k => esc D h (.read k)
  | h, .grind b k => esc D h (.grind b k)
  | h, .commit ht w k => esc D h (.commit ht w k)

theorem avg_esc1_le (D : List Ev → Prop) :
    ∀ (h : List Ev) (p : VerifierProgram Bool),
      (∑ u : KeccakState, esc1 D u h p) / 2 ^ 1600 ≤ esc D h p
  | h, .sample k => by
    simp only [esc1]
    rw [← card_kstate_ennreal, avg_esc_sample D h k]
  | h, .query i ps k => by
    rcases hans : answer h i ps with _ | rows
    · simp only [esc1, esc_query, hans, Finset.sum_const_zero, ENNReal.zero_div, le_refl]
    · simp only [esc1, esc_query, hans]
      exact avg_esc1_le D _ _
  | h, .ret _ => by simp only [esc1]; rw [avg_const]
  | h, .fail => by simp only [esc1]; rw [avg_const]
  | h, .read _ => by simp only [esc1]; rw [avg_const]
  | h, .grind _ _ => by simp only [esc1]; rw [avg_const]
  | h, .commit _ _ _ => by simp only [esc1]; rw [avg_const]

theorem avg_powF_le (pw : Option (ℕ × E)) :
    (∑ u : KeccakState, powF pw u) / 2 ^ 1600 ≤ 2⁻¹ ^ min ((pw.map Prod.fst).getD 0) 64 := by
  cases pw with
  | none =>
    simp only [powF, Option.map_none, Option.getD_none, Nat.zero_min, pow_zero]
    rw [avg_const]
  | some bn =>
    obtain ⟨b, nonce⟩ := bn
    simp only [powF, Option.map_some, Option.getD_some]
    rw [← card_kstate_ennreal]
    exact sum_powOk_div_le b

/-- The squeeze input of a uniform state lies in a list with probability at most `2^-576` per
entry. -/
theorem avg_sqIn_mem_le (l : List KeccakState) :
    (∑ u : KeccakState, ind (sqIn u ∈ l)) / 2 ^ 1600 ≤ aTail l.length := by
  refine (sum_ind_mem_le sqIn l (2 ^ 576)⁻¹ fun t ↦ ?_).trans_eq (by rw [aTail, div_eq_mul_inv])
  calc (∑ u : KeccakState, ind (sqIn u = t)) / 2 ^ 1600
      ≤ (∑ u : KeccakState, ind (capOf u = capOf t)) / 2 ^ 1600 := by
        gcongr with u
        refine ind_mono fun h ↦ ?_
        rw [← h, sqIn, capOf_duplexOf]
    _ ≤ (2 ^ 576)⁻¹ := sum_capOf_div_le' _

/-! ## Domains of logs -/

theorem uDom_append_log (a b : SplitLog) : uDom (a ++ b) = uDom a ++ uDom b := by
  simp only [uDom, uEdges, List.filterMap_append, List.map_append]

theorem vDom_append_log (a b : SplitLog) : vDom (a ++ b) = vDom a ++ vDom b := by
  simp only [vDom, vEdges, List.filterMap_append, List.map_append]

theorem vDom_append_u (L : SplitLog) (t m : KeccakState) :
    vDom (L ++ [(.fwd .u t, m)]) = vDom L := by
  rw [vDom_append_log]
  simp only [vDom, vEdges, List.filterMap_cons, vEdge, List.filterMap_nil, List.map_nil,
    List.append_nil]

theorem uDom_append_v (L : SplitLog) (m u : KeccakState) :
    uDom (L ++ [(.fwd .v m, u)]) = uDom L := by
  rw [uDom_append_log]
  simp only [uDom, uEdges, List.filterMap_cons, uEdge, List.filterMap_nil, List.map_nil,
    List.append_nil]

theorem length_uDom_le (L : SplitLog) : (uDom L).length ≤ L.length := by
  have := length_uEdges_add_vEdges_le L
  simp only [uDom, List.length_map]
  omega

theorem length_vDom_le (L : SplitLog) : (vDom L).length ≤ L.length := by
  have := length_uEdges_add_vEdges_le L
  simp only [vDom, List.length_map]
  omega

theorem length_append_one (L : SplitLog) (e : HalfQuery × KeccakState) :
    (L ++ [e]).length = L.length + 1 := by
  rw [List.length_append, List.length_singleton]

theorem sum_ext_le_card (L : SplitLog) (G : Tables → ℝ≥0∞) (hG : ∀ T, G T ≤ 1) :
    ∑ T ∈ ext L, G T ≤ 1 * (ext L).card := by
  rw [one_mul, card_eq_sum_ones]
  exact Finset.sum_le_sum fun T _ ↦ hG T

/-! ## One draw of each half -/

/-- **A `V` draw**: a new forward `V` query at `m`, its answer the next state `u`. -/
theorem sum_ext_vdraw_le (L : SplitLog) (m : KeccakState) (hm : m ∉ vDom L)
    (G : KeccakState → Tables → ℝ≥0∞) (hG : ∀ u T, G u T ≤ 1) (ψ : KeccakState → ℝ≥0∞)
    (hψ : ∀ u, sqIn u ∉ uDom L → ∑ T ∈ ext (L ++ [(.fwd .v m, u)]), G u T ≤
      ψ u * (ext (L ++ [(.fwd .v m, u)])).card) :
    ∑ T ∈ ext L, G (T.2 m) T ≤
      ((∑ u, ψ u) / 2 ^ 1600 + aTail L.length + aDisc L.length) * (ext L).card := by
  let φ : KeccakState → ℝ≥0∞ := fun u ↦ min 1 (ind (sqIn u ∈ uDom L) + ψ u)
  have hq : IsNew L (.fwd .v m) := hm
  refine (sum_ext_le_of_fresh hq (fun T ↦ G (T.2 m) T) φ fun u _ ↦ ?_).trans ?_
  · have heq : ∑ T ∈ ext (L ++ [(.fwd .v m, u)]), G (T.2 m) T =
        ∑ T ∈ ext (L ++ [(.fwd .v m, u)]), G u T :=
      Finset.sum_congr rfl fun T hT ↦ by
        rw [show T.2 m = u from (mem_ext_append.mp hT).2]
    rw [heq]
    have h1 := sum_ext_le_card (L ++ [(.fwd .v m, u)]) (G u) (hG u)
    by_cases ht : sqIn u ∈ uDom L
    · have : φ u = 1 := by
        simp only [φ, ind_of ht]
        exact min_eq_left le_self_add
      rw [this]
      exact h1
    · have : φ u = min 1 (ψ u) := by simp only [φ, ind_of_not ht, zero_add]
      rw [this]
      rcases le_total 1 (ψ u) with h | h
      · rw [min_eq_left h]; exact h1
      · rw [min_eq_right h]; exact hψ u ht
  · gcongr
    refine (avg_fresh_le L _ φ fun u ↦ min_le_left _ _).trans ?_
    rw [aDisc]
    gcongr
    calc (∑ u, φ u) / 2 ^ 1600 ≤ (∑ u, (ind (sqIn u ∈ uDom L) + ψ u)) / 2 ^ 1600 := by
          gcongr with u
          exact min_le_right _ _
      _ = (∑ u, ind (sqIn u ∈ uDom L)) / 2 ^ 1600 + (∑ u, ψ u) / 2 ^ 1600 := by
          rw [Finset.sum_add_distrib, ENNReal.add_div]
      _ ≤ aTail L.length + (∑ u, ψ u) / 2 ^ 1600 := by
          gcongr
          exact (avg_sqIn_mem_le _).trans (aTail_mono (length_uDom_le L))
      _ = (∑ u, ψ u) / 2 ^ 1600 + aTail L.length := add_comm _ _

/-- **A `U` draw**: a new forward `U` query at `t`; its answer aliases the known domain of `V`
with probability at most `aDisc |L|`. -/
theorem sum_ext_udraw_le (L : SplitLog) (t : KeccakState) (ht : t ∉ uDom L)
    (G : Tables → ℝ≥0∞) (hG : ∀ T, G T ≤ 1) (c : ℝ≥0∞)
    (hc : ∀ m, m ∉ vDom L → ∑ T ∈ ext (L ++ [(.fwd .u t, m)]), G T ≤
      c * (ext (L ++ [(.fwd .u t, m)])).card) :
    ∑ T ∈ ext L, G T ≤ (aDisc L.length + c) * (ext L).card := by
  have hq : IsNew L (.fwd .u t) := ht
  refine (sum_ext_le_of_fresh hq G (fun m ↦ ind (m ∈ vDom L) + c) fun m _ ↦ ?_).trans ?_
  · by_cases hm : m ∈ vDom L
    · rw [ind_of hm]
      exact (sum_ext_le_card _ G hG).trans (by gcongr; exact le_self_add)
    · rw [ind_of_not hm, zero_add]
      exact hc m hm
  · gcongr
    rw [Finset.sum_add_distrib, ENNReal.add_div]
    gcongr
    · exact (avg_fresh_mem_le L _ _).trans (by
        rw [aDisc]; gcongr; exact_mod_cast length_vDom_le L)
    · exact avg_fresh_const L _ c

/-! ## The group on the tables -/

/-- **The group from a state with a new squeeze input**: on average at most `esc` plus `r` costs
for `r` more squeezes. -/
theorem sum_grpF_le (D : List Ev → Prop) (M : ℕ) :
    ∀ (p : VerifierProgram Bool) (r : ℕ) (d : KeccakState) (h : List Ev) (L : SplitLog),
      sqIn d ∉ uDom L → L.length + 2 * r ≤ M →
      ∑ T ∈ ext L, grpF D T.perm p r d h ≤ (esc D h p + r * epsC M) * (ext L).card
  | .sample _, 0, _, _, L, _, _ => by
    simp only [grpF, Finset.sum_const_zero]
    exact zero_le
  | .sample k, r + 1, d, h, L, hd, hL => by
    have key := sum_ext_udraw_le L (sqIn d) hd (fun T ↦ grpF D T.perm (.sample k) (r + 1) d h)
      (fun T ↦ grpF_le_one _ D _ _ _ _)
      (esc D h (.sample k) + r * epsC M + aTail (L.length + 1) + aDisc (L.length + 1))
      (fun m hm ↦ ?_)
    · refine key.trans ?_
      gcongr ?_ * _
      have h1 : aDisc L.length ≤ aDisc M := aDisc_mono (by omega)
      have h2 : aTail (L.length + 1) ≤ aTail M := aTail_mono (by omega)
      have h3 : aDisc (L.length + 1) ≤ aDisc M := aDisc_mono (by omega)
      calc aDisc L.length + (esc D h (.sample k) + r * epsC M + aTail (L.length + 1) +
            aDisc (L.length + 1))
          ≤ aDisc M + (esc D h (.sample k) + r * epsC M + aTail M + aDisc M) := by gcongr
        _ = esc D h (.sample k) + (r * epsC M + (aDisc M + aDisc M + aTail M)) := by ring
        _ = esc D h (.sample k) + ((r + 1 : ℕ) : ℝ≥0∞) * epsC M := by
          rw [← epsC_eq, Nat.cast_succ, add_mul, one_mul]
    · set L1 := L ++ [(.fwd .u (sqIn d), m)]
      have hm1 : m ∉ vDom L1 := by rwa [vDom_append_u]
      have heq : ∑ T ∈ ext L1, grpF D T.perm (.sample k) (r + 1) d h =
          ∑ T ∈ ext L1, grpF D T.perm (k (challengeOf (T.2 m))) r (T.2 m)
            (h ++ [Ev.sample (challengeOf (T.2 m))]) := by
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        have hU : T.1 (sqIn d) = m := (mem_ext_append.mp hT).2
        have hP : T.perm (sqIn d) = T.2 m := by rw [Tables.perm, hU]
        simp only [grpF]
        rw [hP]
      rw [heq]
      refine (sum_ext_vdraw_le L1 m hm1 (fun d' T ↦ grpF D T.perm (k (challengeOf d')) r d'
          (h ++ [Ev.sample (challengeOf d')])) (fun _ _ ↦ grpF_le_one _ D _ _ _ _)
        (fun d' ↦ esc D (h ++ [Ev.sample (challengeOf d')]) (k (challengeOf d')) + r * epsC M)
        fun d' hd' ↦ ?_).trans ?_
      · have hd'' : sqIn d' ∉ uDom (L1 ++ [((.fwd .v m, d') : HalfQuery × KeccakState)]) := by
          rwa [uDom_append_v]
        have hlen : (L1 ++ [((.fwd .v m, d') : HalfQuery × KeccakState)]).length + 2 * r ≤ M := by
          rw [length_append_one, length_append_one]
          omega
        have hIH := sum_grpF_le D M (k (challengeOf d')) r d' (h ++ [Ev.sample (challengeOf d')])
          (L1 ++ [((.fwd .v m, d') : HalfQuery × KeccakState)]) hd'' hlen
        exact hIH
      · rw [length_append_one]
        gcongr
        rw [Finset.sum_add_distrib, ENNReal.add_div, avg_const]
        gcongr
        rw [← card_kstate_ennreal, avg_esc_sample D h k]
  | .query i ps k, r, d, h, L, hd, hL => by
    rcases hans : answer h i ps with _ | rows
    · simp only [grpF, esc_query, hans, Finset.sum_const_zero]
      exact zero_le
    · simp only [grpF, esc_query, hans]
      exact sum_grpF_le D M _ r d _ L hd hL
  | .ret a, r, d, h, L, _, _ => by
    simp only [grpF]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    gcongr
    exact le_self_add
  | .fail, r, d, h, L, _, _ => by
    simp only [grpF]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    gcongr
    exact le_self_add
  | .read _, r, d, h, L, _, _ => by
    simp only [grpF]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    gcongr
    exact le_self_add
  | .grind _ _, r, d, h, L, _, _ => by
    simp only [grpF]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    gcongr
    exact le_self_add
  | .commit _ _ _, r, d, h, L, _, _ => by
    simp only [grpF]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    gcongr
    exact le_self_add

/-- The group with its first squeeze answered by `u`, from a state with a new squeeze input. -/
theorem sum_grp1F_le (D : List Ev → Prop) (M : ℕ) :
    ∀ (p : VerifierProgram Bool) (r : ℕ) (u : KeccakState) (h : List Ev) (L : SplitLog),
      sqIn u ∉ uDom L → L.length + 2 * r ≤ M →
      ∑ T ∈ ext L, grp1F D T.perm p r u h ≤ (esc1 D u h p + r * epsC M) * (ext L).card
  | .sample k, r, u, h, L, hu, hL => by
    simp only [grp1F, esc1]
    exact sum_grpF_le D M _ r u _ L hu hL
  | .query i ps k, r, u, h, L, hu, hL => by
    rcases hans : answer h i ps with _ | rows
    · simp only [grp1F, esc1, hans, Finset.sum_const_zero]
      exact zero_le
    · simp only [grp1F, esc1, hans]
      exact sum_grp1F_le D M _ r u _ L hu hL
  | .ret a, r, u, h, L, _, _ => by
    simp only [grp1F, esc1]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    gcongr
    exact le_self_add
  | .fail, r, u, h, L, _, _ => by
    simp only [grp1F, esc1]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    gcongr
    exact le_self_add
  | .read _, r, u, h, L, _, _ => by
    simp only [grp1F, esc1]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    gcongr
    exact le_self_add
  | .grind _ _, r, u, h, L, _, _ => by
    simp only [grp1F, esc1]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    gcongr
    exact le_self_add
  | .commit _ _ _, r, u, h, L, _, _ => by
    simp only [grp1F, esc1]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    gcongr
    exact le_self_add

/-! ## The first state -/

/-- The ideal value of a record: doom at its boundary times the escape probability after the
proof of work's discount. -/
noncomputable def rho (D : List Ev → Prop) : Rom.Shape → ℝ≥0∞
  | .none => 0
  | .st h p pw => ind (D h) * (2⁻¹ ^ min ((pw.map Prod.fst).getD 0) 64 * esc D h p)
  | .sq h p => ind (D h) * esc D h p

/-- **The first state `V m`**, a `V` draw, starts the group of the record. -/
theorem sum_termF_first_le (D : List Ev → Prop) (M : ℕ) (κ : Rom.Shape) (L : SplitLog)
    (m : KeccakState) (hm : m ∉ vDom L) (hL : L.length + 1 + 2 * (groupStates - 1) ≤ M) :
    ∑ T ∈ ext L, termF D T.perm groupStates (κ, T.2 m) ≤
      (rho D κ + (groupStates - 1 : ℕ) * epsC M + aTail L.length + aDisc L.length) *
        (ext L).card := by
  set x : ℝ≥0∞ := ((groupStates - 1 : ℕ) : ℝ≥0∞) * epsC M
  have hsize : ∀ u, (L ++ [((.fwd .v m, u) : HalfQuery × KeccakState)]).length + 2 * (groupStates - 1) ≤ M := fun u ↦ by
    rw [length_append_one]; omega
  have hdom : ∀ u, sqIn u ∉ uDom L →
      sqIn u ∉ uDom (L ++ [((.fwd .v m, u) : HalfQuery × KeccakState)]) := fun u hu ↦ by
    rwa [uDom_append_v]
  cases κ with
  | none =>
    simp only [termF, Finset.sum_const_zero]
    exact zero_le
  | st h p pw =>
    let ψ : KeccakState → ℝ≥0∞ := fun u ↦ ind (D h) * (powF pw u * (esc D h p + x))
    refine (sum_ext_vdraw_le L m hm (fun u T ↦ termF D T.perm groupStates (.st h p pw, u))
      (fun u T ↦ termF_le_one _ D _ _) ψ fun u hu ↦ ?_).trans ?_
    · simp only [termF, ψ]
      rw [← Finset.mul_sum, ← Finset.mul_sum, mul_assoc, mul_assoc]
      gcongr
      exact sum_grpF_le D M p _ u h _ (hdom u hu) (hsize u)
    · gcongr
      have hb : (∑ u, ψ u) / 2 ^ 1600 =
          ind (D h) * ((∑ u, powF pw u) / 2 ^ 1600 * (esc D h p + x)) := by
        simp only [ψ]
        rw [← Finset.mul_sum, ← Finset.sum_mul, div_eq_mul_inv, div_eq_mul_inv]
        ring
      rw [hb, rho]
      calc ind (D h) * ((∑ u, powF pw u) / 2 ^ 1600 * (esc D h p + x))
          ≤ ind (D h) * (2⁻¹ ^ min ((pw.map Prod.fst).getD 0) 64 * (esc D h p + x)) := by
            gcongr
            exact avg_powF_le pw
        _ = ind (D h) * (2⁻¹ ^ min ((pw.map Prod.fst).getD 0) 64 * esc D h p) +
              ind (D h) * 2⁻¹ ^ min ((pw.map Prod.fst).getD 0) 64 * x := by ring
        _ ≤ ind (D h) * (2⁻¹ ^ min ((pw.map Prod.fst).getD 0) 64 * esc D h p) + 1 * 1 * x := by
            gcongr
            · exact ind_le_one _
            · exact pow_le_one₀ (by norm_num) (ENNReal.inv_le_one.mpr (by norm_num))
        _ = _ := by rw [one_mul, one_mul]
  | sq h p =>
    let ψ : KeccakState → ℝ≥0∞ := fun u ↦ ind (D h) * (esc1 D u h p + x)
    refine (sum_ext_vdraw_le L m hm (fun u T ↦ termF D T.perm groupStates (.sq h p, u))
      (fun u T ↦ termF_le_one _ D _ _) ψ fun u hu ↦ ?_).trans ?_
    · simp only [termF, ψ]
      rw [← Finset.mul_sum, mul_assoc]
      gcongr
      exact sum_grp1F_le D M p _ u h _ (hdom u hu) (hsize u)
    · gcongr
      have hb : (∑ u, ψ u) / 2 ^ 1600 =
          ind (D h) * ((∑ u, esc1 D u h p) / 2 ^ 1600 + (∑ _u : KeccakState, x) / 2 ^ 1600) := by
        simp only [ψ]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, div_eq_mul_inv, div_eq_mul_inv,
          div_eq_mul_inv]
        ring
      rw [hb, avg_const, rho]
      calc ind (D h) * ((∑ u, esc1 D u h p) / 2 ^ 1600 + x) ≤ ind (D h) * (esc D h p + x) := by
            gcongr
            exact avg_esc1_le D h p
        _ = ind (D h) * esc D h p + ind (D h) * x := mul_add _ _ _
        _ ≤ ind (D h) * esc D h p + 1 * x := by gcongr; exact ind_le_one _
        _ = _ := by rw [one_mul]

/-- **The trial on a fixed doom**: the state `V (U x)`, away from the alias of `U x` with the
known domain of `V`. -/
theorem sum_termF_trial_le (D : List Ev → Prop) (M : ℕ) (κ : Rom.Shape) (L : SplitLog)
    (x : KeccakState) (hL : L.length + 2 + 2 * (groupStates - 1) ≤ M) :
    ∑ T ∈ ext L, ind (T.1 x ∉ vDom L) * termF D T.perm groupStates (κ, T.perm x) ≤
      (rho D κ + (groupStates - 1 : ℕ) * epsC M + aTail (L.length + 1) +
        aDisc (L.length + 1)) * (ext L).card := by
  rw [sum_ext_eq_sum L (.fwd .u x), card_ext_eq_sum L (.fwd .u x), Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hmem : ∀ T ∈ ext (L ++ [(.fwd .u x, m)]), T.1 x = m := fun T hT ↦
    (mem_ext_append.mp hT).2
  by_cases hm : m ∈ vDom L
  · rw [Finset.sum_eq_zero fun T hT ↦ by rw [hmem T hT, ind_of_not (not_not.mpr hm), zero_mul]]
    exact zero_le
  · have heq : ∑ T ∈ ext (L ++ [(.fwd .u x, m)]),
        ind (T.1 x ∉ vDom L) * termF D T.perm groupStates (κ, T.perm x) =
        ∑ T ∈ ext (L ++ [(.fwd .u x, m)]), termF D T.perm groupStates (κ, T.2 m) :=
      Finset.sum_congr rfl fun T hT ↦ by
        rw [hmem T hT, ind_of hm, one_mul, Tables.perm, hmem T hT]
    rw [heq]
    have := sum_termF_first_le D M κ (L ++ [(.fwd .u x, m)]) m (by rwa [vDom_append_u])
      (by rw [length_append_one]; omega)
    rwa [length_append_one] at this

/-! ## The view -/

/-- The answers of the tables at a batch of half queries. -/
noncomputable def viewOf (K : Finset HalfQuery) (T : Tables) : SplitLog :=
  K.toList.map fun q ↦ (q, T.ans q)

theorem mem_ext_view {ℓ : SplitLog} (K : Finset HalfQuery) (T0 T : Tables) :
    T ∈ ext (ℓ ++ viewOf K T0) ↔ T ∈ ext ℓ ∧ viewOf K T = viewOf K T0 := by
  rw [ext_append_append, Finset.mem_filter]
  refine and_congr Iff.rfl ?_
  simp only [viewOf, List.forall_mem_map, List.map_inj_left, Prod.mk.injEq, true_and]

theorem ans_eq_of_view {K : Finset HalfQuery} {T T0 : Tables} (h : viewOf K T = viewOf K T0) :
    ∀ q ∈ K, T.ans q = T0.ans q := by
  intro q hq
  have := List.map_inj_left.mp h q (Finset.mem_toList.mpr hq)
  exact (Prod.mk.inj this).2

theorem vEdge_ans_congr (q : HalfQuery) {T T' : Tables} (h : T.2 = T'.2) :
    vEdge (q, T.ans q) = vEdge (q, T'.ans q) := by
  rcases q with ⟨_ | _, x⟩ | ⟨_ | _, y⟩ <;> simp only [vEdge, Tables.ans, h]

theorem vDom_viewOf_congr (K : Finset HalfQuery) {T T' : Tables} (h : T.2 = T'.2) :
    vDom (viewOf K T) = vDom (viewOf K T') := by
  simp only [vDom, vEdges, viewOf, List.filterMap_map]
  congr 1
  exact List.filterMap_congr fun q _ ↦ vEdge_ans_congr q h

theorem length_viewOf (K : Finset HalfQuery) (T : Tables) : (viewOf K T).length = K.card := by
  simp only [viewOf, List.length_map, Finset.length_toList]

/-- A fresh answer of `U` at `x` lies in a list with probability at most its length over
`2^1600 - |ℓ|`, among the completions of the `U` half. -/
theorem sum_extU_le (ℓ : SplitLog) (x : KeccakState) (hx : x ∉ uDom ℓ) (l : List KeccakState)
    (hB : (extP (vEdges ℓ)).Nonempty) :
    ∑ U ∈ extP (uEdges ℓ), ind (U x ∈ l) ≤
      l.length / (2 ^ 1600 - ℓ.length) * (extP (uEdges ℓ)).card := by
  have hq : IsNew ℓ (.fwd .u x) := hx
  have hT : ∑ T ∈ ext ℓ, ind (T.ans (.fwd .u x) ∈ l) ≤
      l.length / (2 ^ 1600 - ℓ.length) * (ext ℓ).card := by
    refine (sum_ext_le_of_fresh hq (fun T ↦ ind (T.ans (.fwd .u x) ∈ l)) (fun y ↦ ind (y ∈ l))
      fun y _ ↦ le_of_eq ?_).trans (by gcongr ?_ * _; exact avg_fresh_mem_le ℓ _ l)
    rw [Finset.sum_congr rfl fun T hT ↦ by rw [(mem_ext_append.mp hT).2], Finset.sum_const,
      nsmul_eq_mul, mul_comm]
  have hsplit : ∑ T ∈ ext ℓ, ind (T.ans (.fwd .u x) ∈ l) =
      ((extP (vEdges ℓ)).card : ℝ≥0∞) * ∑ U ∈ extP (uEdges ℓ), ind (U x ∈ l) := by
    rw [ext, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    simp only [Tables.ans]
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsplit, ext, Finset.card_product, Nat.cast_mul] at hT
  have hB0 : ((extP (vEdges ℓ)).card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hB).ne'
  rw [show (l.length : ℝ≥0∞) / (2 ^ 1600 - ℓ.length) *
      (((extP (uEdges ℓ)).card : ℝ≥0∞) * (extP (vEdges ℓ)).card) =
      (extP (vEdges ℓ)).card * ((l.length : ℝ≥0∞) / (2 ^ 1600 - ℓ.length) *
        (extP (uEdges ℓ)).card) by ring] at hT
  exact (ENNReal.mul_le_mul_iff_right hB0 (ENNReal.natCast_ne_top _)).mp hT

/-- **The alias**: `U x` lies in the known domain of `V` after the view. -/
theorem sum_ext_alias_le (ℓ : SplitLog) (x : KeccakState) (hx : x ∉ uDom ℓ)
    (K : Finset HalfQuery) :
    ∑ T ∈ ext ℓ, ind (T.1 x ∈ vDom (ℓ ++ viewOf K T)) ≤
      ((ℓ.length + K.card : ℕ) : ℝ≥0∞) / (2 ^ 1600 - ℓ.length) * (ext ℓ).card := by
  let S : Equiv.Perm KeccakState → List KeccakState := fun V ↦
    vDom (ℓ ++ viewOf K (Equiv.refl _, V))
  have hS : ∀ T : Tables, vDom (ℓ ++ viewOf K T) = S T.2 := fun T ↦ by
    simp only [S, vDom_append_log]
    rw [vDom_viewOf_congr K (T := T) (T' := (Equiv.refl _, T.2)) rfl]
  have hSlen : ∀ V, (S V).length ≤ ℓ.length + K.card := fun V ↦ by
    simp only [S, vDom_append_log, List.length_append]
    have h1 := length_vDom_le ℓ
    have h2 := length_vDom_le (viewOf K (Equiv.refl _, V))
    rw [length_viewOf] at h2
    omega
  rcases (extP (vEdges ℓ)).eq_empty_or_nonempty with hB | hB
  · rw [ext, hB, Finset.product_empty, Finset.sum_empty]
    exact zero_le
  simp only [hS]
  rw [ext, Finset.sum_product, Finset.sum_comm, Finset.card_product, Nat.cast_mul]
  calc ∑ V ∈ extP (vEdges ℓ), ∑ U ∈ extP (uEdges ℓ), ind ((U, V).1 x ∈ S (U, V).2)
      ≤ ∑ _V ∈ extP (vEdges ℓ), ((ℓ.length + K.card : ℕ) : ℝ≥0∞) / (2 ^ 1600 - ℓ.length) *
          (extP (uEdges ℓ)).card := by
        refine Finset.sum_le_sum fun V _ ↦ (sum_extU_le ℓ x hx (S V) hB).trans ?_
        gcongr
        exact_mod_cast hSlen V
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-! ## The trial -/

theorem ind_one_le (t : ℝ≥0∞) : ind (1 ≤ t) ≤ t := by
  by_cases h : 1 ≤ t
  · rw [ind_of h]; exact h
  · rw [ind_of_not h]; exact zero_le

/-- The sparsity of the test bounds the ideal value of a well-formed record. -/
theorem rho_le {P : VerifierProgram Bool} {w : ℕ} {δ : ℝ≥0∞} (G : GroupTest P w δ) (T0 : Tables)
    (κ : Rom.Shape) (hκ : ShapeOk P κ) : rho (G.D T0) κ ≤ δ := by
  cases κ with
  | none => exact zero_le
  | st h p pw =>
    obtain ⟨hr, hb, ha, hg⟩ := hκ
    simp only [rho]
    by_cases hD : G.D T0 h
    · rw [ind_of hD, one_mul, ← hg]
      exact G.sparse T0 hr hb ha hD
    · rw [ind_of_not hD, zero_mul]; exact zero_le
  | sq h p =>
    obtain ⟨hr, hb, ha, hg⟩ := hκ
    simp only [rho]
    by_cases hD : G.D T0 h
    · have := G.sparse T0 hr hb ha hD
      rw [hg, Nat.zero_min, pow_zero, one_mul] at this
      rw [ind_of hD, one_mul]
      exact this
    · rw [ind_of_not hD, zero_mul]; exact zero_le

theorem shapeOk_hist {P : VerifierProgram Bool} {κ : Rom.Shape} (hκ : ShapeOk P κ)
    (hne : κ ≠ .none) : P.Reachable (shapeHistory κ) ∧ Boundary (shapeHistory κ) := by
  cases κ with
  | none => exact absurd rfl hne
  | st h p pw => exact ⟨hκ.1, hκ.2.1⟩
  | sq h p => exact ⟨hκ.1, hκ.2.1⟩

/-- **The private trial.** Over the completions of a log of at most `n` entries, the group of a
well-formed record, followed on the tables from the state `V (U x)` of a new forward `U` query,
hits on at most `δ + eCouple g M` of them. -/
theorem sum_ext_hitT_le {P : VerifierProgram Bool} {w : ℕ} {δ : ℝ≥0∞} (G : GroupTest P w δ)
    (n : ℕ) (ℓ : SplitLog) (hℓ : ℓ.length ≤ n) (x : KeccakState) (hx : IsNew ℓ (.fwd .u x))
    (κ : Rom.Shape) (hκ : ShapeOk P κ) :
    ∑ T ∈ ext ℓ, ind (HitT G T κ x) ≤
      (δ + eCouple groupStates (n + w + 2 * groupStates + 2)) * (ext ℓ).card := by
  set M := n + w + 2 * groupStates + 2
  have hg1 : 1 ≤ groupStates := Nat.succ_pos _
  have hHit : ∀ T, ind (HitT G T κ x) ≤ termF (G.D T) T.perm groupStates (κ, T.perm x) :=
    fun T ↦ ind_one_le _
  by_cases hne : κ = .none
  · subst hne
    calc ∑ T ∈ ext ℓ, ind (HitT G T .none x) ≤ ∑ _T ∈ ext ℓ, (0 : ℝ≥0∞) :=
          Finset.sum_le_sum fun T _ ↦ hHit T
      _ = 0 := Finset.sum_const_zero
      _ ≤ _ := zero_le
  obtain ⟨hr, hb⟩ := shapeOk_hist hκ hne
  set K := G.keys (shapeHistory κ)
  have hK : K.card ≤ w := G.card_keys _ hr hb
  have hagree : ∀ T T0 : Tables, viewOf K T = viewOf K T0 →
      Agree (G.D T) (G.D T0) (shapeHistory κ) := fun T T0 hv h' hp hn ↦
    G.reads _ hr hb T T0 (ans_eq_of_view hv) h' hp hn
  -- the alias
  have part1 : ∑ T ∈ ext ℓ, ind (T.1 x ∈ vDom (ℓ ++ viewOf K T)) ≤ aDisc M * (ext ℓ).card := by
    refine (sum_ext_alias_le ℓ x hx K).trans ?_
    gcongr
    rw [aDisc]
    exact ENNReal.div_le_div (by exact_mod_cast (by omega : ℓ.length + K.card ≤ M))
      (tsub_le_tsub_left (by exact_mod_cast (by omega : ℓ.length ≤ M)) _)
  -- the parts of the view
  have part2 : ∑ T ∈ ext ℓ, ind (T.1 x ∉ vDom (ℓ ++ viewOf K T)) *
      termF (G.D T) T.perm groupStates (κ, T.perm x) ≤
        (δ + (groupStates - 1 : ℕ) * epsC M + aTail M + aDisc M) * (ext ℓ).card := by
    have hmaps : ∀ T ∈ ext ℓ, viewOf K T ∈ (ext ℓ).image (viewOf K) := fun T hT ↦
      Finset.mem_image_of_mem _ hT
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.card_eq_sum_card_fiberwise hmaps,
      Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun vl hvl ↦ ?_
    obtain ⟨T0, -, rfl⟩ := Finset.mem_image.mp hvl
    have hfib : (ext ℓ).filter (fun T ↦ viewOf K T = viewOf K T0) = ext (ℓ ++ viewOf K T0) := by
      ext T
      rw [Finset.mem_filter, mem_ext_view]
    rw [hfib]
    have hLlen : (ℓ ++ viewOf K T0).length = ℓ.length + K.card := by
      rw [List.length_append, length_viewOf]
    have heq : ∑ T ∈ ext (ℓ ++ viewOf K T0), ind (T.1 x ∉ vDom (ℓ ++ viewOf K T)) *
        termF (G.D T) T.perm groupStates (κ, T.perm x) =
        ∑ T ∈ ext (ℓ ++ viewOf K T0), ind (T.1 x ∉ vDom (ℓ ++ viewOf K T0)) *
          termF (G.D T0) T.perm groupStates (κ, T.perm x) :=
      Finset.sum_congr rfl fun T hT ↦ by
        have hv := ((mem_ext_view K T0 T).mp hT).2
        rw [hv, termF_congr _ _ κ _ (hagree T T0 hv)]
    rw [heq]
    refine (sum_termF_trial_le (G.D T0) M κ _ x (by omega)).trans ?_
    gcongr
    · exact rho_le G T0 κ hκ
    · exact aTail_mono (by omega)
    · exact aDisc_mono (by omega)
  have hgc : ((groupStates : ℕ) : ℝ≥0∞) = ((groupStates - 1 : ℕ) : ℝ≥0∞) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel hg1).symm
  calc ∑ T ∈ ext ℓ, ind (HitT G T κ x)
      ≤ ∑ T ∈ ext ℓ, (ind (T.1 x ∈ vDom (ℓ ++ viewOf K T)) +
          ind (T.1 x ∉ vDom (ℓ ++ viewOf K T)) *
            termF (G.D T) T.perm groupStates (κ, T.perm x)) := by
        refine Finset.sum_le_sum fun T _ ↦ (hHit T).trans ?_
        by_cases ha : T.1 x ∈ vDom (ℓ ++ viewOf K T)
        · rw [ind_of ha, ind_of_not (not_not.mpr ha), zero_mul, add_zero]
          exact termF_le_one _ _ _ _
        · rw [ind_of_not ha, ind_of ha, zero_add, one_mul]
    _ = ∑ T ∈ ext ℓ, ind (T.1 x ∈ vDom (ℓ ++ viewOf K T)) +
          ∑ T ∈ ext ℓ, ind (T.1 x ∉ vDom (ℓ ++ viewOf K T)) *
            termF (G.D T) T.perm groupStates (κ, T.perm x) := Finset.sum_add_distrib
    _ ≤ aDisc M * (ext ℓ).card +
          (δ + (groupStates - 1 : ℕ) * epsC M + aTail M + aDisc M) * (ext ℓ).card :=
        add_le_add part1 part2
    _ = (δ + eCouple groupStates M) * (ext ℓ).card := by
        rw [eCouple_eq, hgc, epsC_eq]
        ring

/-! ## Trials at the adversary's queries and at the referee's calls -/

/-- **A trial step** at position `j₀`: a new forward `U` query at `x` whose record, read off the
log before it, hits. -/
def trialStep {P : VerifierProgram Bool} {w : ℕ} {δ : ℝ≥0∞} (G : GroupTest P w δ)
    (rec : SplitLog → KeccakState → Rom.Shape) (j₀ : ℕ) (ℓ : SplitLog)
    (e : HalfQuery × KeccakState) (T : Tables) : Prop :=
  ℓ.length = j₀ ∧ ∃ x, e.1 = .fwd .u x ∧ IsNew ℓ (.fwd .u x) ∧ HitT G T (rec ℓ x) x

theorem sum_ext_trialStep_le {P : VerifierProgram Bool} {w : ℕ} {δ : ℝ≥0∞} (G : GroupTest P w δ)
    (rec : SplitLog → KeccakState → Rom.Shape) (hrec : ∀ ℓ x, ShapeOk P (rec ℓ x))
    (j₀ n : ℕ) (ℓ : SplitLog) (q : HalfQuery) (hℓ : ℓ.length ≤ n) :
    ∑ T ∈ ext ℓ, ind (trialStep G rec j₀ ℓ (q, T.ans q) T) ≤
      (if ℓ.length = j₀ then δ + eCouple groupStates (n + w + 2 * groupStates + 2) else 0) *
        (ext ℓ).card := by
  by_cases hj : ℓ.length = j₀
  swap
  · rw [Finset.sum_eq_zero fun T _ ↦ ind_of_not fun h ↦ hj h.1]
    exact zero_le
  simp only [hj, ↓reduceIte]
  rcases q with ⟨_ | _, x⟩ | ⟨_ | _, y⟩
  · by_cases hx : IsNew ℓ (.fwd .u x)
    · refine le_trans (Finset.sum_le_sum fun T _ ↦ ind_mono fun h ↦ ?_)
        (sum_ext_hitT_le G n ℓ hℓ x hx (rec ℓ x) (hrec ℓ x))
      obtain ⟨-, x', hx', -, hhit⟩ := h
      cases hx'
      exact hhit
    · rw [Finset.sum_eq_zero fun T _ ↦ ind_of_not fun h ↦ ?_]
      · exact zero_le
      · obtain ⟨-, x', hx', hnew, -⟩ := h
        cases hx'
        exact hx hnew
  all_goals
    rw [Finset.sum_eq_zero fun T _ ↦ ind_of_not fun h ↦ ?_]
    · exact zero_le
    · obtain ⟨-, x', hx', -⟩ := h
      cases hx'

theorem stepEv_of_trialAt {P : VerifierProgram Bool} {w : ℕ} {δ : ℝ≥0∞} {G : GroupTest P w δ}
    {T : Tables} {rec : SplitLog → KeccakState → Rom.Shape} {ℓ : SplitLog} {s start : ℕ}
    (hs : start ≤ s) (h : TrialAt G T rec ℓ s) : StepEv (trialStep G rec s) T start ℓ := by
  obtain ⟨x, a, he, hnew, hhit⟩ := h
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp he
  exact ⟨s, (.fwd .u x, a), hs, he, by rw [List.length_take, min_eq_left hlt.le], x, rfl, hnew,
    hhit⟩

theorem sum_range_ite_le (a j₀ Q : ℕ) (c : ℝ≥0∞) :
    ∑ i ∈ Finset.range Q, (if a + i = j₀ then c else 0) ≤ c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  calc (((Finset.range Q).filter fun i ↦ a + i = j₀).card : ℝ≥0∞) * c ≤ 1 * c := by
        gcongr
        exact_mod_cast Finset.card_le_one.mpr fun i hi i' hi' ↦ by
          rw [Finset.mem_filter] at hi hi'
          omega
    _ = c := one_mul c

/-- **A trial at the adversary's `s`-th half query** has probability at most `δ + eCouple g M`,
for records `rec c` read off the log before the query, every `M = n + w + 2g + 2` with `Q ≤ n`. -/
theorem trialAt_adversary_le (A : SplitAdversary) (Q : ℕ)
    (hA : Common.QueryCostAtMost A halfCost Q) (n : ℕ) (hn : Q ≤ n)
    {P : VerifierProgram Bool} {w : ℕ} {δ : ℝ≥0∞} (G : GroupTest P w δ)
    (rec : ℕ → SplitLog → KeccakState → Rom.Shape) (hrec : ∀ c ℓ x, ShapeOk P (rec c ℓ x))
    (s : ℕ) :
    Pr{let r ← splitExperiment A}[TrialAt G r.1 (rec s) r.2.2 s] ≤
      δ + eCouple groupStates (n + w + 2 * groupStates + 2) := by
  set c := δ + eCouple groupStates (n + w + 2 * groupStates + 2)
  have heng := sum_ext_prEvent_le Q (trialStep G (rec s) s)
    (fun j ↦ if j = s then c else 0) (fun _ _ _ ↦ False) 0
    (fun ℓ q hℓ ↦ sum_ext_trialStep_le G (rec s) (hrec s) s n ℓ q (by omega))
    (fun _ _ _ ↦ by rw [Finset.sum_eq_zero fun T _ ↦ ind_of_not not_false, zero_mul])
    A Q hA [] (by simp)
  refine prEvent_splitExperiment_le A _ c (le_trans (Finset.sum_le_sum fun T _ ↦
    prEvent_mono _ _ _ fun z h ↦ Or.inl (stepEv_of_trialAt (Nat.zero_le _) h)) (heng.trans ?_))
  rw [add_zero]
  gcongr
  exact sum_range_ite_le _ _ _ _

/-- **A trial at the `U` query of the referee's `c`-th call** has probability at most
`δ + eCouple g M`, for a referee of at most `m` calls, records `rec |ℓA|` read off the log before
the query and `M = Q + 2m + w + 2g + 2`. -/
theorem trialAt_referee_le (A : SplitAdversary) (Q : ℕ)
    (hA : Common.QueryCostAtMost A halfCost Q)
    (ref : PublicInput × Proof → SplitLog → OracleComp PSpec Unit) (m : ℕ)
    (hR : ∀ z ℓA, IsTotalQueryBound (ref z ℓA) m)
    {P : VerifierProgram Bool} {w : ℕ} {δ : ℝ≥0∞} (G : GroupTest P w δ)
    (rec : ℕ → SplitLog → KeccakState → Rom.Shape) (hrec : ∀ c ℓ x, ShapeOk P (rec c ℓ x))
    (c : ℕ) :
    Pr{let r ← splitExperiment A}[TrialAt G r.1 (rec r.2.2.length)
        (mainLog r.1 (ref r.2.1 r.2.2) r.2.2) (r.2.2.length + 2 * c)] ≤
      δ + eCouple groupStates (Q + 2 * m + w + 2 * groupStates + 2) := by
  set n := Q + 2 * m
  set b := δ + eCouple groupStates (n + w + 2 * groupStates + 2)
  have hTerm : ∀ (z : PublicInput × Proof) (ℓA : SplitLog), ℓA.length ≤ Q →
      ∑ T ∈ ext ℓA, ind (TrialAt G T (rec ℓA.length) (mainLog T (ref z ℓA) ℓA)
        (ℓA.length + 2 * c)) ≤ b * (ext ℓA).card := by
    intro z ℓA hℓA
    have h := sum_ext_prEvent_le n (trialStep G (rec ℓA.length) (ℓA.length + 2 * c))
      (fun j ↦ if j = ℓA.length + 2 * c then b else 0) (fun _ _ _ ↦ False) 0
      (fun ℓ q hℓ ↦ sum_ext_trialStep_le G _ (hrec _) _ n ℓ q hℓ.le)
      (fun _ _ _ ↦ by rw [Finset.sum_eq_zero fun T _ ↦ ind_of_not not_false, zero_mul])
      (refereeR (ref z ℓA)) (2 * m) (queryCost_simulateQ_halfP _ _ (hR _ _)) ℓA
      (by omega)
    simp only [or_false, add_zero] at h
    calc ∑ T ∈ ext ℓA, ind (TrialAt G T (rec ℓA.length) (mainLog T (ref z ℓA) ℓA)
          (ℓA.length + 2 * c))
        ≤ ∑ T ∈ ext ℓA, Pr{let z' ← (simulateQ (loggedSplit T)
            (refereeR (ref z ℓA))).run ℓA}[
              StepEv (trialStep G (rec ℓA.length) (ℓA.length + 2 * c)) T ℓA.length z'.2] := by
          refine Finset.sum_le_sum fun T _ ↦ ?_
          rw [prEvent_run_refereeR]
          exact ind_mono (stepEv_of_trialAt (Nat.le_add_right _ _))
      _ ≤ _ := h.trans (by gcongr; exact sum_range_ite_le _ _ _ _)
  have heng := sum_ext_prEvent_le Q (fun _ _ _ ↦ False) (fun _ ↦ 0)
    (fun T z ℓA ↦ TrialAt G T (rec ℓA.length) (mainLog T (ref z ℓA) ℓA)
      (ℓA.length + 2 * c)) b
    (fun _ _ _ ↦ by rw [Finset.sum_eq_zero fun T _ ↦ ind_of_not not_false, zero_mul])
    hTerm A Q hA [] (by simp)
  refine prEvent_splitExperiment_le A _ b (le_trans (Finset.sum_le_sum fun T _ ↦
    prEvent_mono _ _ _ fun z h ↦ Or.inr h) (heng.trans ?_))
  rw [Finset.sum_const_zero, zero_add]

end
end Recursion.Split
