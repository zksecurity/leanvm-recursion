/-
  Recursion.Split.ProbTrial

  The private trial: at a forward completion `V m` of a forward `U` query, the group followed on
  the pair hits with probability at most `δ + eCouple g M`; and the alias at the `U` query.
-/

module

public import Recursion.Split.ProbEngine

/-!
# The private trial

Fix a split log `ℓ` of at most `n` entries in which a new forward `U` query at `x` was answered by
`m`, a new forward `V` query at `m`, and a record `κ` with `ShapeOk` whose view leaves `m` outside
the known domain of `V`. Over the completions of `ℓ`, the group of `κ` followed on the pair from
the state `V m` hits (`HitT`) on at most `δ + eCouple g M` of them (`sum_ext_trialC_le`), with
`g = groupStates` and `M = n + w + 2g + 2`. The proof averages over the completions one answer
at a time; there is no coupling with an ideal tape, only the three costs of the paper's Lemma 4
at each state.

* **The view** (`viewOf`). The test reads the pair only at the batch `keys h` of the record's
  boundary `h`, at most `w` half queries (`GroupTest.card_keys`). The completions split by the
  answers there; within one part, doom along the group is the doom of any one of its pairs
  (`GroupTest.reads`, `termF_congr`). A part is the set of completions of the log extended by the
  view, of at most `n + w` entries.
* **The alias** (`sum_ext_alias_le`). At the forward `U` query, its answer `U x` lies in the known
  domain of `V` after the view with probability at most `(n + w) / (2^1600 - n)`: the `V` features
  are a function of `V` alone, and `U x` is a fresh answer of `U`.
* **A `U` draw** (`sum_ext_udraw_le`) costs the alias of its answer with the known domain of `V`;
  **a `V` draw** (`sum_ext_vdraw_le`) costs the difference between an average over fresh answers
  and over all states (`avg_fresh_le`) and the tail: the next squeeze's input, a function of the
  capacity, lies in the known domain of `U` with probability at most `|L| 2^-576`.
* **The group** (`sum_grpF_le`, `sum_grp1F_le`). From a state whose squeeze input is new, the
  group on the pair with `r` more squeezes is on average at most `esc` plus `r` costs `epsC M`:
  at a squeeze, a `U` draw and a `V` draw, then the challenge of a uniform state is uniform
  (`avg_esc_sample`). `grpF` is truncated, so the bound holds without its fuel running out.
* **The first state** (`sum_termF_first_le`). The state `V m` is a `V` draw; the proof of
  work on its challenge passes with probability at most `2^-min(b, 64)` (`sum_powOk_div_le`), and
  the test's sparsity at the view's pair bounds `2^-min(b,64) esc` by `δ` (`rho_le`).

**The trials at forward completions.** An alias step (`AliasStep`, `sum_ext_aliasStep_le`) is a
new forward `U` query at `x` whose answer lies in the known domain of `V` after the view of its
record. A trial (`TrialC`, `sum_ext_trialC_le`) is a new forward `V` query at the answer `m` of the
first forward `U` query at `x`, whose record leaves `m` outside the view's domain of `V`, and whose
group hits: there `V m` is a fresh `V` draw (`sum_termF_first_le`). A trial is a forward completion
(`FwdCompletes`), which closes an open forward `U` edge (`openU`); a half query opens at most one,
so the trials cost `κ` per half query from the potential `κ · openU` (`trialPotential_step`), with
`2κ` a trial's bound. The records are functions of the log before the query and the address
(`rec`), of the shape the decoder gives (`ShapeOk`), and the test is of any verifier program.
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

/-- The cost of a capacity tail against `a` known inputs: `a / 2^576`. -/
noncomputable def aTail (a : ℕ) : ℝ≥0∞ := a / 2 ^ 576

/-- The cost of one state of a group on a pair with at most `M` known entries. -/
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

theorem sum_ext_le_card (L : SplitLog) (G : PermutationPair → ℝ≥0∞) (hG : ∀ T, G T ≤ 1) :
    ∑ T ∈ ext L, G T ≤ 1 * (ext L).card := by
  rw [one_mul, card_eq_sum_ones]
  exact Finset.sum_le_sum fun T _ ↦ hG T

/-! ## One draw of each half -/

/-- **A `V` draw**: a new forward `V` query at `m`, its answer the next state `u`. -/
theorem sum_ext_vdraw_le (L : SplitLog) (m : KeccakState) (hm : m ∉ vDom L)
    (G : KeccakState → PermutationPair → ℝ≥0∞) (hG : ∀ u T, G u T ≤ 1) (ψ : KeccakState → ℝ≥0∞)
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
    (G : PermutationPair → ℝ≥0∞) (hG : ∀ T, G T ≤ 1) (c : ℝ≥0∞)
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

/-! ## The group on the pair -/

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
        have hP : T.perm (sqIn d) = T.2 m := by rw [PermutationPair.perm, hU]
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

/-! ## The view -/

/-- The answers of the pair at a batch of half queries. -/
noncomputable def viewOf (K : Finset HalfQuery) (T : PermutationPair) : SplitLog :=
  K.toList.map fun q ↦ (q, T.ans q)

theorem mem_ext_view {ℓ : SplitLog} (K : Finset HalfQuery) (T0 T : PermutationPair) :
    T ∈ ext (ℓ ++ viewOf K T0) ↔ T ∈ ext ℓ ∧ viewOf K T = viewOf K T0 := by
  rw [ext_append_append, Finset.mem_filter]
  refine and_congr Iff.rfl ?_
  simp only [viewOf, List.forall_mem_map, List.map_inj_left, Prod.mk.injEq, true_and]

theorem ans_eq_of_view {K : Finset HalfQuery} {T T0 : PermutationPair}
    (h : viewOf K T = viewOf K T0) :
    ∀ q ∈ K, T.ans q = T0.ans q := by
  intro q hq
  have := List.map_inj_left.mp h q (Finset.mem_toList.mpr hq)
  exact (Prod.mk.inj this).2

theorem vEdge_ans_congr (q : HalfQuery) {T T' : PermutationPair} (h : T.2 = T'.2) :
    vEdge (q, T.ans q) = vEdge (q, T'.ans q) := by
  rcases q with ⟨_ | _, x⟩ | ⟨_ | _, y⟩ <;> simp only [vEdge, PermutationPair.ans, h]

theorem vDom_viewOf_congr (K : Finset HalfQuery) {T T' : PermutationPair} (h : T.2 = T'.2) :
    vDom (viewOf K T) = vDom (viewOf K T') := by
  simp only [vDom, vEdges, viewOf, List.filterMap_map]
  congr 1
  exact List.filterMap_congr fun q _ ↦ vEdge_ans_congr q h

theorem length_viewOf (K : Finset HalfQuery) (T : PermutationPair) :
    (viewOf K T).length = K.card := by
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
    simp only [PermutationPair.ans]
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
  have hS : ∀ T : PermutationPair, vDom (ℓ ++ viewOf K T) = S T.2 := fun T ↦ by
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
theorem rho_le {P : VerifierProgram Bool} {w : ℕ} {δ : ℝ≥0∞} (G : GroupTest P w δ)
    (T0 : PermutationPair)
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

/-! ## The record's keys -/

variable {P : VerifierProgram Bool} {w : ℕ} {δ : ℝ≥0∞}

/-- **The half queries a record's group reads**: the test's keys at the record's boundary, none
for no record. -/
noncomputable def recKeys (G : GroupTest P w δ) : Rom.Shape → Finset HalfQuery
  | .none => ∅
  | .st h p pw => G.keys (shapeHistory (.st h p pw))
  | .sq h p => G.keys (shapeHistory (.sq h p))

theorem card_recKeys_le (G : GroupTest P w δ) {κ : Rom.Shape} (hκ : ShapeOk P κ) :
    (recKeys G κ).card ≤ w := by
  cases κ with
  | none => simp [recKeys]
  | st h p pw => exact G.card_keys _ (shapeOk_hist hκ (by simp)).1 (shapeOk_hist hκ (by simp)).2
  | sq h p => exact G.card_keys _ (shapeOk_hist hκ (by simp)).1 (shapeOk_hist hκ (by simp)).2

theorem recKeys_of_ne (G : GroupTest P w δ) {κ : Rom.Shape} (h : κ ≠ .none) :
    recKeys G κ = G.keys (shapeHistory κ) := by
  cases κ with
  | none => exact absurd rfl h
  | st h p pw => rfl
  | sq h p => rfl

/-! ## The alias at a forward `U` query -/

/-- **An alias step**: a new forward `U` query at `x` whose answer lies in the known domain of `V`
after the view of its record's keys, the record read off the log before the query. -/
def AliasStep (G : GroupTest P w δ) (rec : SplitLog → KeccakState → Rom.Shape) (ℓ : SplitLog)
    (e : HalfQuery × KeccakState) (T : PermutationPair) : Prop :=
  ∃ x, e.1 = .fwd .u x ∧ IsNew ℓ (.fwd .u x) ∧ T.1 x ∈ vDom (ℓ ++ viewOf (recKeys G (rec ℓ x)) T)

/-- **An alias step** is raised on at most `aDisc (n + w)` of the completions of a log of at most
`n` entries. -/
theorem sum_ext_aliasStep_le (G : GroupTest P w δ) (rec : SplitLog → KeccakState → Rom.Shape)
    (hrec : ∀ ℓ x, ShapeOk P (rec ℓ x)) (n : ℕ) (ℓ : SplitLog) (hℓ : ℓ.length ≤ n)
    (q : HalfQuery) :
    ∑ T ∈ ext ℓ, ind (AliasStep G rec ℓ (q, T.ans q) T) ≤ aDisc (n + w) * (ext ℓ).card := by
  rcases q with ⟨_ | _, x⟩ | ⟨_ | _, y⟩
  · by_cases hx : IsNew ℓ (.fwd .u x)
    · refine le_trans (Finset.sum_le_sum fun T _ ↦ ind_mono fun h ↦ ?_)
        ((sum_ext_alias_le ℓ x hx (recKeys G (rec ℓ x))).trans ?_)
      · obtain ⟨x', hx', -, ha⟩ := h
        cases hx'
        exact ha
      · gcongr
        rw [aDisc]
        have hK := card_recKeys_le G (hrec ℓ x)
        exact ENNReal.div_le_div (by exact_mod_cast (by omega : ℓ.length + _ ≤ n + w))
          (tsub_le_tsub_left (by exact_mod_cast (by omega : ℓ.length ≤ n + w)) _)
    · rw [Finset.sum_eq_zero fun T _ ↦ ind_of_not fun h ↦ ?_]
      · exact zero_le
      · obtain ⟨x', hx', hnew, -⟩ := h
        cases hx'
        exact hx hnew
  all_goals
    rw [Finset.sum_eq_zero fun T _ ↦ ind_of_not fun h ↦ ?_]
    · exact zero_le
    · obtain ⟨x', hx', -⟩ := h
      cases hx'

/-! ## The trial at a forward completion -/

/-- **A trial at a forward completion**: a new forward `V` query at `m`, where `m` is the answer of
the first forward `U` query at some `x`, at position `i`, whose record `rec (ℓ.take i) x` keeps `m`
out of the known domain of `V` in the view of its keys, and whose group, from the state `V (U x)`,
hits. -/
def TrialC (G : GroupTest P w δ) (rec : SplitLog → KeccakState → Rom.Shape) (ℓ : SplitLog)
    (e : HalfQuery × KeccakState) (T : PermutationPair) : Prop :=
  ∃ m, e.1 = .fwd .v m ∧ IsNew ℓ (.fwd .v m) ∧ ∃ i x, ℓ[i]? = some (.fwd .u x, m) ∧
    IsNew (ℓ.take i) (.fwd .u x) ∧
    m ∉ vDom (viewOf (recKeys G (rec (ℓ.take i) x)) T) ∧ HitT G T (rec (ℓ.take i) x) x

/-- The answers of the forward `U` queries of a log. -/
def fwdUOuts (ℓ : SplitLog) : List KeccakState :=
  ℓ.filterMap fun e ↦ match e with
    | (.fwd .u _, m) => some m
    | _ => none

/-- **A forward completion**: a new forward `V` query at the answer of a forward `U` query. -/
def FwdCompletes (ℓ : SplitLog) (q : HalfQuery) : Prop :=
  ∃ m, q = .fwd .v m ∧ m ∉ vDom ℓ ∧ m ∈ fwdUOuts ℓ

theorem fwdCompletes_of_trialC {G : GroupTest P w δ} {rec : SplitLog → KeccakState → Rom.Shape}
    {ℓ : SplitLog} {e : HalfQuery × KeccakState} {T : PermutationPair} (h : TrialC G rec ℓ e T) :
    FwdCompletes ℓ e.1 := by
  obtain ⟨m, hm, hnew, i, x, hi, -⟩ := h
  refine ⟨m, hm, hnew, ?_⟩
  simp only [fwdUOuts, List.mem_filterMap]
  exact ⟨_, List.mem_of_getElem? hi, rfl⟩

/-- Two first forward `U` queries with one answer in a log that a pair completes are the same
query. -/
theorem first_fwdU_unique {ℓ : SplitLog} {T : PermutationPair} (hT : T ∈ ext ℓ) {i i' : ℕ}
    {x x' m : KeccakState} (hi : ℓ[i]? = some (.fwd .u x, m)) (hn : IsNew (ℓ.take i) (.fwd .u x))
    (hi' : ℓ[i']? = some (.fwd .u x', m)) (hn' : IsNew (ℓ.take i') (.fwd .u x')) :
    i = i' ∧ x = x' := by
  have h1 := (mem_ext.mp hT) _ (List.mem_of_getElem? hi)
  have h2 := (mem_ext.mp hT) _ (List.mem_of_getElem? hi')
  simp only [PermutationPair.ans] at h1 h2
  have hx : x = x' := T.1.injective (h1.trans h2.symm)
  subst hx
  refine ⟨?_, rfl⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · apply hn'
    rw [← List.take_append_drop (i + 1) (ℓ.take i'), uDom_append_log]
    refine List.mem_append_left _ ?_
    rw [List.take_take, Nat.min_eq_left (by omega)]
    have : (ℓ.take (i + 1)) = ℓ.take i ++ [(.fwd .u x, m)] := by
      rw [List.take_add_one, hi]
      rfl
    rw [this, uDom_append_log]
    simp [uDom, uEdges, uEdge]
  · apply hn
    rw [← List.take_append_drop (i' + 1) (ℓ.take i), uDom_append_log]
    refine List.mem_append_left _ ?_
    rw [List.take_take, Nat.min_eq_left (by omega)]
    have : (ℓ.take (i' + 1)) = ℓ.take i' ++ [(.fwd .u x, m)] := by
      rw [List.take_add_one, hi']
      rfl
    rw [this, uDom_append_log]
    simp [uDom, uEdges, uEdge]

/-- **The trial at a forward completion** is a hit on at most `δ + eCouple g M` of the completions
of a log of at most `n` entries, `M = n + w + 2g + 2`. -/
theorem sum_ext_trialC_le (G : GroupTest P w δ) (rec : SplitLog → KeccakState → Rom.Shape)
    (hrec : ∀ ℓ x, ShapeOk P (rec ℓ x)) (n : ℕ) (ℓ : SplitLog) (hℓ : ℓ.length ≤ n)
    (q : HalfQuery) :
    ∑ T ∈ ext ℓ, ind (TrialC G rec ℓ (q, T.ans q) T) ≤
      (δ + eCouple groupStates (n + w + 2 * groupStates + 2)) * (ext ℓ).card := by
  classical
  set M := n + w + 2 * groupStates + 2
  set b := δ + eCouple groupStates M
  have hg1 : 1 ≤ groupStates := Nat.succ_pos _
  -- the first forward `U` query answered by `m`, if any
  by_cases hex : ∃ m, q = .fwd .v m ∧ IsNew ℓ (.fwd .v m) ∧ ∃ i x, ℓ[i]? = some (.fwd .u x, m) ∧
      IsNew (ℓ.take i) (.fwd .u x)
  swap
  · rw [Finset.sum_eq_zero fun T _ ↦ ind_of_not fun h ↦ ?_]
    · exact zero_le
    · obtain ⟨m, hm, hnew, i, x, hi, hn, -⟩ := h
      exact hex ⟨m, hm, hnew, i, x, hi, hn⟩
  obtain ⟨m, rfl, hnew, i, x, hi, hn⟩ := hex
  set κ := rec (ℓ.take i) x
  set K := recKeys G κ
  have hκ := hrec (ℓ.take i) x
  have hK : K.card ≤ w := card_recKeys_le G hκ
  have hm : m ∉ vDom ℓ := hnew
  -- on a completion, the trial is the one at `x`
  have hred : ∀ T ∈ ext ℓ, ind (TrialC G rec ℓ (.fwd .v m, T.ans (.fwd .v m)) T) ≤
      ind (m ∉ vDom (viewOf K T)) * termF (G.D T) T.perm groupStates (κ, T.2 m) := by
    intro T hT
    by_cases ht : TrialC G rec ℓ (.fwd .v m, T.ans (.fwd .v m)) T
    · rw [ind_of ht]
      obtain ⟨m', hm', -, i', x', hi', hn', hv, hhit⟩ := ht
      simp only [HalfQuery.fwd.injEq, true_and] at hm'
      subst hm'
      obtain ⟨hii, hxx⟩ := first_fwdU_unique hT hi' hn' hi hn
      rw [hii, hxx] at hv hhit
      rw [ind_of hv, one_mul]
      have hux : T.1 x = m := by
        have := (mem_ext.mp hT) _ (List.mem_of_getElem? hi)
        simpa [PermutationPair.ans] using this
      have : T.perm x = T.2 m := by rw [PermutationPair.perm, hux]
      rw [← this]
      exact hhit
    · rw [ind_of_not ht]
      exact zero_le
  by_cases hne : κ = .none
  · rw [Finset.sum_eq_zero fun T hT ↦ le_antisymm ((hred T hT).trans (by
      rw [hne]; simp [termF])) zero_le]
    exact zero_le
  obtain ⟨hr, hb⟩ := shapeOk_hist hκ hne
  have hK' : K = G.keys (shapeHistory κ) := recKeys_of_ne G hne
  have hagree : ∀ T T0 : PermutationPair, viewOf K T = viewOf K T0 →
      Agree (G.D T) (G.D T0) (shapeHistory κ) := fun T T0 hv h' hp hnb ↦
    G.reads _ hr hb T T0 (by rw [← hK']; exact ans_eq_of_view hv) h' hp hnb
  have hmaps : ∀ T ∈ ext ℓ, viewOf K T ∈ (ext ℓ).image (viewOf K) := fun T hT ↦
    Finset.mem_image_of_mem _ hT
  calc ∑ T ∈ ext ℓ, ind (TrialC G rec ℓ (.fwd .v m, T.ans (.fwd .v m)) T)
      ≤ ∑ T ∈ ext ℓ, ind (m ∉ vDom (viewOf K T)) *
          termF (G.D T) T.perm groupStates (κ, T.2 m) := Finset.sum_le_sum hred
    _ = ∑ vl ∈ (ext ℓ).image (viewOf K), ∑ T ∈ (ext ℓ).filter (fun T ↦ viewOf K T = vl),
          ind (m ∉ vDom (viewOf K T)) * termF (G.D T) T.perm groupStates (κ, T.2 m) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ vl ∈ (ext ℓ).image (viewOf K),
          b * ((ext ℓ).filter (fun T ↦ viewOf K T = vl)).card := by
        refine Finset.sum_le_sum fun vl hvl ↦ ?_
        obtain ⟨T0, -, rfl⟩ := Finset.mem_image.mp hvl
        have hfib : (ext ℓ).filter (fun T ↦ viewOf K T = viewOf K T0) =
            ext (ℓ ++ viewOf K T0) := by
          ext T
          rw [Finset.mem_filter, mem_ext_view]
        rw [hfib]
        by_cases hv0 : m ∈ vDom (viewOf K T0)
        · rw [Finset.sum_eq_zero fun T hT ↦ by
            rw [((mem_ext_view K T0 T).mp hT).2, ind_of_not (not_not.mpr hv0), zero_mul]]
          exact zero_le
        have heq : ∑ T ∈ ext (ℓ ++ viewOf K T0), ind (m ∉ vDom (viewOf K T)) *
            termF (G.D T) T.perm groupStates (κ, T.2 m) =
            ∑ T ∈ ext (ℓ ++ viewOf K T0), termF (G.D T0) T.perm groupStates (κ, T.2 m) :=
          Finset.sum_congr rfl fun T hT ↦ by
            have hv := ((mem_ext_view K T0 T).mp hT).2
            rw [hv, ind_of hv0, one_mul, termF_congr _ _ κ _ (hagree T T0 hv)]
        rw [heq]
        have hLlen : (ℓ ++ viewOf K T0).length = ℓ.length + K.card := by
          rw [List.length_append, length_viewOf]
        have hmL : m ∉ vDom (ℓ ++ viewOf K T0) := by
          rw [vDom_append_log, List.mem_append, not_or]
          exact ⟨hm, hv0⟩
        refine (sum_termF_first_le (G.D T0) M κ _ m hmL (by omega)).trans ?_
        gcongr
        have hgc : ((groupStates : ℕ) : ℝ≥0∞) = ((groupStates - 1 : ℕ) : ℝ≥0∞) + 1 := by
          exact_mod_cast (Nat.sub_add_cancel hg1).symm
        calc rho (G.D T0) κ + (groupStates - 1 : ℕ) * epsC M + aTail (ℓ ++ viewOf K T0).length +
              aDisc (ℓ ++ viewOf K T0).length
            ≤ δ + (groupStates - 1 : ℕ) * epsC M + aTail M + aDisc M := by
              gcongr
              · exact rho_le G T0 κ hκ
              · exact aTail_mono (by omega)
              · exact aDisc_mono (by omega)
          _ ≤ δ + eCouple groupStates M := by
              rw [add_assoc, add_assoc, eCouple_eq, hgc, epsC_eq]
              gcongr
              calc ((groupStates - 1 : ℕ) : ℝ≥0∞) * (aDisc M + aDisc M + aTail M) +
                    (aTail M + aDisc M)
                  ≤ ((groupStates - 1 : ℕ) : ℝ≥0∞) * (aDisc M + aDisc M + aTail M) +
                    (aDisc M + aDisc M + aTail M) := by
                    exact add_le_add le_rfl (by
                      rw [add_comm (aDisc M + aDisc M) (aTail M)]
                      exact add_le_add le_rfl le_add_self)
                _ = _ := by ring
    _ = b * (ext ℓ).card := by
        rw [← Finset.mul_sum, ← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise hmaps]

/-! ## The open forward edges -/

/-- **The open forward `U` edges** of a log: the answers of its forward `U` queries outside the
known domain of `V`. A forward completion closes one; a half query opens at most one. -/
noncomputable def openU (ℓ : SplitLog) : ℕ :=
  ((fwdUOuts ℓ).toFinset.filter (· ∉ vDom ℓ)).card

theorem fwdUOuts_append (ℓ : SplitLog) (e : HalfQuery × KeccakState) :
    fwdUOuts (ℓ ++ [e]) = fwdUOuts ℓ ++ fwdUOuts [e] := List.filterMap_append

theorem openU_append_le (ℓ : SplitLog) (e : HalfQuery × KeccakState) :
    openU (ℓ ++ [e]) ≤ openU ℓ + 1 := by
  unfold openU
  have hsub : (fwdUOuts (ℓ ++ [e])).toFinset.filter (· ∉ vDom (ℓ ++ [e])) ⊆
      (fwdUOuts ℓ).toFinset.filter (· ∉ vDom ℓ) ∪ (fwdUOuts [e]).toFinset := by
    intro z hz
    rw [Finset.mem_filter, List.mem_toFinset, fwdUOuts_append, List.mem_append,
      vDom_append_log] at hz
    rw [Finset.mem_union, Finset.mem_filter, List.mem_toFinset, List.mem_toFinset]
    rcases hz.1 with h | h
    · exact .inl ⟨h, fun h' ↦ hz.2 (List.mem_append_left _ h')⟩
    · exact .inr h
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  gcongr
  have : (fwdUOuts [e]).length ≤ 1 := by
    obtain ⟨q, a⟩ := e
    rcases q with ⟨_ | _, _⟩ | ⟨_ | _, _⟩ <;> simp [fwdUOuts]
  exact (List.toFinset_card_le _).trans this

theorem openU_append_completes {ℓ : SplitLog} {q : HalfQuery} (hq : FwdCompletes ℓ q)
    (a : KeccakState) : openU (ℓ ++ [(q, a)]) + 1 ≤ openU ℓ := by
  obtain ⟨m, rfl, hm, hmu⟩ := hq
  unfold openU
  have hf : fwdUOuts (ℓ ++ [(.fwd .v m, a)]) = fwdUOuts ℓ := by
    rw [fwdUOuts_append]
    simp [fwdUOuts]
  have hv : vDom (ℓ ++ [(.fwd .v m, a)]) = vDom ℓ ++ [m] := by
    rw [vDom_append_log]
    simp [vDom, vEdges, vEdge]
  rw [hf, hv]
  have h1 : (fwdUOuts ℓ).toFinset.filter (· ∉ vDom ℓ ++ [m]) ⊆
      (fwdUOuts ℓ).toFinset.filter (· ∉ vDom ℓ) := by
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, fun h ↦ hz.2 (List.mem_append_left _ h)⟩
  have h2 : m ∈ (fwdUOuts ℓ).toFinset.filter (· ∉ vDom ℓ) := by
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨hmu, hm⟩
  have h3 : m ∉ (fwdUOuts ℓ).toFinset.filter (· ∉ vDom ℓ ++ [m]) := by
    rw [Finset.mem_filter]
    exact fun h ↦ h.2 (List.mem_append_right _ (List.mem_singleton_self _))
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset h1).2 ⟨m, h2, h3⟩)

/-- **The trial's potential**: a forward completion costs twice `κ`, paid from the open forward
edges at `κ` each, which a half query raises by at most one. -/
theorem trialPotential_step (κ : ℝ≥0∞) (ℓ : SplitLog) (q : HalfQuery) (y : KeccakState) :
    ind (FwdCompletes ℓ q) * (2 * κ) + (openU (ℓ ++ [(q, y)]) : ℝ≥0∞) * κ ≤
      (openU ℓ : ℝ≥0∞) * κ + κ := by
  by_cases hq : FwdCompletes ℓ q
  · rw [ind_of hq, one_mul]
    have h := openU_append_completes hq y
    have h' : ((openU (ℓ ++ [(q, y)]) + 2 : ℕ) : ℝ≥0∞) ≤ (openU ℓ + 1 : ℕ) := by
      exact_mod_cast (by omega : openU (ℓ ++ [(q, y)]) + 2 ≤ openU ℓ + 1)
    calc 2 * κ + (openU (ℓ ++ [(q, y)]) : ℝ≥0∞) * κ
        = ((openU (ℓ ++ [(q, y)]) + 2 : ℕ) : ℝ≥0∞) * κ := by push_cast; ring
      _ ≤ ((openU ℓ + 1 : ℕ) : ℝ≥0∞) * κ := by gcongr
      _ = _ := by push_cast; ring
  · rw [ind_of_not hq, zero_mul, zero_add]
    have h' : ((openU (ℓ ++ [(q, y)]) : ℕ) : ℝ≥0∞) ≤ (openU ℓ + 1 : ℕ) := by
      exact_mod_cast openU_append_le ℓ (q, y)
    calc (openU (ℓ ++ [(q, y)]) : ℝ≥0∞) * κ ≤ ((openU ℓ + 1 : ℕ) : ℝ≥0∞) * κ := by gcongr
      _ = _ := by push_cast; ring


/-! ## The trials on the main log -/

/-- **The steps of a trial**: an alias at a forward `U` query, or a trial at a forward completion,
for the test `G` and records read off the log before the query by `rec`. -/
def TrialSteps (G : GroupTest P w δ) (rec : SplitLog → KeccakState → Rom.Shape) (ℓ : SplitLog)
    (e : HalfQuery × KeccakState) (T : PermutationPair) : Prop :=
  AliasStep G rec ℓ e T ∨ TrialC G rec ℓ e T

/-- **One step of a trial**: an alias on at most `aDisc (n + w)` of the completions of a log of at
most `n` entries, a trial on at most `b = δ + eCouple g M` of them and only at a forward
completion. -/
theorem sum_ext_trialSteps_le (G : GroupTest P w δ) (rec : SplitLog → KeccakState → Rom.Shape)
    (hrec : ∀ ℓ x, ShapeOk P (rec ℓ x)) (n : ℕ) (ℓ : SplitLog) (hℓ : ℓ.length ≤ n)
    (q : HalfQuery) :
    ∑ T ∈ ext ℓ, ind (TrialSteps G rec ℓ (q, T.ans q) T) ≤
      (aDisc (n + w) + ind (FwdCompletes ℓ q) *
        (δ + eCouple groupStates (n + w + 2 * groupStates + 2))) * (ext ℓ).card := by
  have hT : ∑ T ∈ ext ℓ, ind (TrialC G rec ℓ (q, T.ans q) T) ≤
      ind (FwdCompletes ℓ q) * (δ + eCouple groupStates (n + w + 2 * groupStates + 2)) *
        (ext ℓ).card := by
    by_cases hq : FwdCompletes ℓ q
    · rw [ind_of hq, one_mul]
      exact sum_ext_trialC_le G rec hrec n ℓ hℓ q
    · rw [Finset.sum_eq_zero fun T _ ↦ ind_of_not fun h ↦ hq (fwdCompletes_of_trialC h)]
      exact zero_le
  calc ∑ T ∈ ext ℓ, ind (TrialSteps G rec ℓ (q, T.ans q) T)
      ≤ ∑ T ∈ ext ℓ, (ind (AliasStep G rec ℓ (q, T.ans q) T) +
          ind (TrialC G rec ℓ (q, T.ans q) T)) :=
        Finset.sum_le_sum fun T _ ↦ ind_or_le _ _
    _ = _ := Finset.sum_add_distrib
    _ ≤ aDisc (n + w) * (ext ℓ).card + ind (FwdCompletes ℓ q) *
          (δ + eCouple groupStates (n + w + 2 * groupStates + 2)) * (ext ℓ).card :=
        add_le_add (sum_ext_aliasStep_le G rec hrec n ℓ hℓ q) hT
    _ = _ := by ring

/-- **The trials on the main log**: for an adversary run from `ℓ₀` and a referee of at most
`m z` calls on its output `z`, the adversary's half queries and `2 m z` together at most `Q` on
every run, with records `recA` in the adversary's log and `recR ℓA` in the referee's, a step of a
trial has probability at most `Q (aDisc (n + w) + b / 2)` and `b / 2` for each open forward edge
of `ℓ₀`, per completion of `ℓ₀`, with `n = |ℓ₀| + Q`, `b = δ + eCouple g M` and
`M = n + w + 2g + 2`. -/
theorem sum_ext_mainLog_trials_le {β : Type} (A : OracleComp SplitOracles β) (Q : ℕ)
    (m : β → ℕ) (hA : QueryCostThenAtMost A halfCost (fun z ↦ 2 * m z) Q)
    (ref : β → SplitLog → OracleComp PSpec Unit)
    (hR : ∀ z ℓA, IsTotalQueryBound (ref z ℓA) (m z)) (ℓ₀ : SplitLog)
    (G : GroupTest P w δ) (recA : SplitLog → KeccakState → Rom.Shape)
    (recR : SplitLog → SplitLog → KeccakState → Rom.Shape) (hrecA : ∀ ℓ x, ShapeOk P (recA ℓ x))
    (hrecR : ∀ ℓA ℓ x, ShapeOk P (recR ℓA ℓ x)) :
    ∑ T ∈ ext ℓ₀, Pr{let z ← (simulateQ (loggedSplit T) A).run ℓ₀}[
        StepEv (TrialSteps G recA) T ℓ₀.length z.2 ∨
          StepEv (TrialSteps G (recR z.2)) T z.2.length (mainLog T (ref z.1 z.2) z.2)] ≤
      (Q * (aDisc (ℓ₀.length + Q + w) +
          (δ + eCouple groupStates (ℓ₀.length + Q + w + 2 * groupStates + 2)) / 2) +
        (openU ℓ₀ : ℝ≥0∞) *
          ((δ + eCouple groupStates (ℓ₀.length + Q + w + 2 * groupStates + 2)) / 2)) *
        (ext ℓ₀).card := by
  set n := ℓ₀.length + Q
  set b := δ + eCouple groupStates (n + w + 2 * groupStates + 2)
  have hb : 2 * (b / 2) = b := ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top
  refine sum_ext_mainLog_le A Q m hA ref hR ℓ₀ (TrialSteps G recA)
    (fun ℓA ↦ TrialSteps G (recR ℓA))
    (fun ℓ q ↦ aDisc (n + w) + ind (FwdCompletes ℓ q) * (2 * (b / 2)))
    (fun ℓ ↦ (openU ℓ : ℝ≥0∞) * (b / 2)) (aDisc (n + w) + b / 2)
    (fun ℓ q hℓ ↦ by
      rw [hb]; exact sum_ext_trialSteps_le G recA hrecA n ℓ hℓ.le q)
    (fun ℓA ℓ q hℓ ↦ by
      rw [hb]; exact sum_ext_trialSteps_le G (recR ℓA) (hrecR ℓA) n ℓ hℓ.le q)
    (fun ℓ q y _ ↦ ?_)
  calc aDisc (n + w) + ind (FwdCompletes ℓ q) * (2 * (b / 2)) +
        (openU (ℓ ++ [(q, y)]) : ℝ≥0∞) * (b / 2)
      = aDisc (n + w) + (ind (FwdCompletes ℓ q) * (2 * (b / 2)) +
        (openU (ℓ ++ [(q, y)]) : ℝ≥0∞) * (b / 2)) := by ring
    _ ≤ aDisc (n + w) + ((openU ℓ : ℝ≥0∞) * (b / 2) + b / 2) :=
        add_le_add le_rfl (trialPotential_step (b / 2) ℓ q y)
    _ = _ := by ring

end
end Recursion.Split
