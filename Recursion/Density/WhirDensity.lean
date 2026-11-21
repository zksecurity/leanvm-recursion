/-
  Recursion.Density.WhirDensity

  The share of bad challenges at a boundary inside the stacked opening's WHIR opening is at most
  `2^-128`.
-/

module

public import Recursion.Density.Whir
public import Recursion.Density.Alike
public import Recursion.Density.Split
public import Recursion.Doom
public import Recursion.Doom.Whir

/-!
# Bad challenges inside the WHIR opening

Past the stacked opening's batching challenge, at the history's `k`-th event (the opening's first),
the computed doom of a history is a part carried from the front times the WHIR opening's computed
doom `whirB` on the local run `h.drop k` after `h.take k`, and the program is the opening's
followed by `ret true`. A bad group of the history `h` is then a bad group of the opening at the
local boundary `h.drop k`: the reading's carried part is that of the history after the group (the
same first word), the computed doom is leanVM's on reachable histories (`leanVmDoomDecides`), and
`whirB` decides `whirSpec`'s doom on shaped local runs (`decides_whir` with the deployed
certificates). `whirSpec_localBad` bounds such groups by the opening's `εmax`, the deployed
`whirEps ≤ 2^-128` (`deployed_spec_hyps`).

* `badShare_le_of_tail`: the bound from the clauses of the opening's position.
* `whirDensity`: the bound at every reachable boundary in the opening (`TailAt`).
-/

namespace Recursion.Density

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.LeanIsa LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound LeanVM.Protocol.EndToEnd
  LeanVM.Protocol.EndToEnd.Front VerifierProgram
open scoped ENNReal

@[expose] public section

/-- A reading with fewer columns is alike up to the words. -/
theorem sameH_of_readsFewer {h₀ h : List Ev} (hh : ReadsFewer h₀ h) : SameH h h₀ := by
  induction hh with
  | nil => exact .nil
  | cons he _ ih =>
    refine .cons ?_ ih
    rcases he with rfl | ⟨ht, w, W, W', rfl, rfl, -⟩
    · exact .inl rfl
    · exact .inr ⟨ht, w, W', W, rfl, rfl⟩

/-- A history whose prefix has a first word has that first word. -/
theorem firstWord_append_of_isSome {a b : List Ev} (ha : (firstWord a).isSome) :
    firstWord (a ++ b) = firstWord a := by
  unfold firstWord at ha ⊢
  rw [commits_append_hist]
  cases hc : commits a with
  | nil => simp [hc] at ha
  | cons c cs => rfl

variable {prog : LeanIsaProgram} {input : PublicInput}

/-- **The bound inside the WHIR opening**, from the clauses of the opening's position: past the
event `k`, the doom of every history alike up to the words before `k` and along the program is the
carried part `cr` of its first word times `whirB` on its run after `k`, the program is the
opening's followed by `ret true`, and a reachable such history is a shaped run of the opening. -/
theorem badShare_le_of_tail {h : List Ev} {p : VerifierProgram Bool}
    (hr : (programOf prog input).Reachable h) (hb : Boundary h)
    (hp : (programOf prog input).after h = some p) {μ R : ℕ} {w : List E → E} {t : E}
    (hwA : Whir.Admissible μ R) (hw : IsMultiaffine μ w) (k : ℕ) (hk : k < h.length)
    (hW : (firstWord (h.take k)).isSome) (cr : Word → Bool)
    (hall : ∀ h', SameH (h.take k) (h'.take k) → k < h'.length →
      ((programOf prog input).after h' ≠ none → ∀ W, firstWord h' = some W →
        leanVmDoom prog input h' = (cr W && Doom.whirB μ w R t (h'.take k) (h'.drop k))) ∧
      (programOf prog input).after h' =
        ((verifyWhirT μ R t w).after (h'.drop k)).map (·.bind fun _ ↦ .ret true) ∧
      ((programOf prog input).Reachable h' →
        (verifyWhirT μ R t w).Reach (h'.take k) (h'.drop k) ∧ Doom.ShapedHist (h'.take k))) :
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * badShare (seededLeanVm prog input) h p ≤ (2 : ℝ≥0∞)⁻¹ ^ 128 := by
  classical
  obtain ⟨level, rest, hc⟩ := EndToEnd.Sound.exists_ladder hwA
  have hd := Whir.Params.deployed_spec_hyps hwA hc
  have hdec := Doom.decides_whir (Dom := Doom.ShapedHist) (t := t) hc hd.1 hd.2.1 hd.2.2.1
    hd.2.2.2.1 hw hd.2.2.2.2.2.1 hd.2.2.2.2.2.2 0 hwA rfl (Doom.deployed_certs hwA hc)
    fun _ h ↦ h
  have hhL : h.take k ++ h.drop k = h := List.take_append_drop k h
  have hL : h.drop k ≠ [] := by
    intro h0
    have := congrArg List.length h0
    simp only [List.length_drop, List.length_nil] at this
    omega
  obtain ⟨-, hprog, hreach⟩ := hall h (SameH.take (sameH_refl h) k) hk
  obtain ⟨hR, -⟩ := hreach hr
  rw [hp] at hprog
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hprog.symm
  have hm : EndsMove (h.drop k) := by
    have hne : h ≠ [] := fun h0 ↦ by simp [h0] at hk
    have := (endsMove_iff_boundary hne).2 hb
    rwa [← hhL, endsMove_append hL] at this
  have hgrind : (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 ≤ 1 :=
    pow_le_one₀ zero_le (ENNReal.inv_le_one.mpr (by norm_num))
  refine (mul_le_of_le_one_left zero_le hgrind).trans ?_
  refine (esc_le_lesc _ _ _).trans ?_
  rw [lesc_bind_ret]
  by_cases hqc : IsChal q
  swap
  · refine (lesc_le_of_not_isChal hqc).trans ?_
    have hnb : ¬ BadChallenges (seededLeanVm prog input) h h := by
      rintro ⟨-, -, h₀, -, -, hD0, hD1⟩
      rw [List.drop_length, List.append_nil] at hD1
      exact hD1 hD0
    simp only [hnb, not_false_eq_true, ↓reduceIte, zero_le]
  have hfin := whirSpec_localBad (t := t) hc hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hw hd.2.2.2.2.2.1
    hd.2.2.2.2.2.2 0 (h.take k) (h.drop k) hR hL hm q hq (by
      cases q with
      | sample k => exact .inl ⟨k, rfl⟩
      | query i ps k => exact .inr ⟨i, ps, k, rfl⟩
      | _ => exact absurd hqc id)
  rw [hhL] at hfin
  refine (lesc_le_of_stops q h fun g r hg hqg _ hD ↦ ?_).trans hfin
  obtain ⟨-, hno, h₀, hRF, hR0, hD0, hD1⟩ := not_not.mp hD
  rw [List.drop_left] at hD1
  have hnoG : NoOpen g := fun rows hrow ↦ hno ⟨rows, by rwa [List.drop_left]⟩
  have hlen : h₀.length = h.length := hRF.length_eq
  have hk0 : k < h₀.length := hlen ▸ hk
  have hS : SameH (h.take k) (h₀.take k) := sameH_of_readsFewer (hRF.take k)
  obtain ⟨hdoom0, -, hreach0⟩ := hall h₀ hS hk0
  obtain ⟨hR0', hsh0⟩ := hreach0 hR0
  have hW0 : (firstWord (h₀.take k)).isSome := by
    rw [← isSome_firstWord_sameH hS]
    exact hW
  obtain ⟨W, hWk⟩ := Option.isSome_iff_exists.mp hW0
  have hWh₀ : firstWord h₀ = some W := by
    rw [← List.take_append_drop k h₀, firstWord_append_of_isSome hW0, hWk]
  have hWg : firstWord (h₀ ++ g) = some W := by
    rw [← List.take_append_drop k h₀, List.append_assoc, firstWord_append_of_isSome hW0, hWk]
  -- The reading is doomed: its carried part holds and `whirB` holds at its run.
  have hafter0 : (programOf prog input).after h₀ ≠ none := by
    obtain ⟨q', hq'⟩ := (reach_nil_iff.mpr hR0).after_isSome
    rw [hq']
    exact Option.some_ne_none _
  have hdoomT := (leanVmDoomDecides prog input h₀ hR0).mpr hD0
  rw [hdoom0 hafter0 W hWh₀, Bool.and_eq_true] at hdoomT
  obtain ⟨hcr, hwhir0⟩ := hdoomT
  have hL0 : h₀.drop k ≠ [] := by
    intro h0
    have := congrArg List.length h0
    simp only [List.length_drop, List.length_nil] at this
    omega
  have hSD0 := (hdec _ _ hsh0 hR0' hL0).mp hwhir0
  -- After the group: reachable, and not doomed.
  have hafterg : (programOf prog input).after (h₀ ++ g) = some (r.bind fun _ ↦ .ret true) := by
    rw [after_eq_of_readsFewer (hRF.append (readsFewer_refl g)), VerifierProgram.after_append, hp,
      Option.bind_some, after_bind_of_after _ q g hqg]
  have hR1 : (programOf prog input).Reachable (h₀ ++ g) :=
    reach_nil_iff.mp (reach_append_samples (samples_of_chalOnly hg hnoG)
      (reach_nil_iff.mpr hR0) hafterg)
  have htk : (h₀ ++ g).take k = h₀.take k := List.take_append_of_le_length hk0.le
  have hdk : (h₀ ++ g).drop k = h₀.drop k ++ g := List.drop_append_of_le_length hk0.le
  obtain ⟨hdoom1, -, hreach1⟩ := hall (h₀ ++ g) (by rw [htk]; exact hS)
    (by simp only [List.length_append]; omega)
  obtain ⟨hR1', -⟩ := hreach1 hR1
  rw [htk, hdk] at hR1'
  have hdoom1' := hdoom1 (by rw [hafterg]; exact Option.some_ne_none _) W hWg
  rw [htk, hdk, hcr, Bool.true_and] at hdoom1'
  have hSD1 : ¬ (whirSpec (codes := Whir.Params.deployedCodes μ R) (t := t) hc hd.1 hd.2.1
      hd.2.2.1 hd.2.2.2.1 hw hd.2.2.2.2.2.1 hd.2.2.2.2.2.2 0).D (h₀.take k) (h₀.drop k ++ g) := by
    intro hS1
    have hwT := (hdec _ _ hsh0 hR1' (by simp [hL0])).mpr hS1
    apply hD1
    show (Sound.leanVmCert prog input).D _
    rw [← leanVmDoomDecides prog input _ hR1, hdoom1']
    exact hwT
  refine not_not.mpr ⟨g, by rw [hhL], hnoG, h₀.take k, h₀.drop k, hRF.take k, hRF.drop k, hR0',
    hSD0, hSD1⟩

/-- **The bad challenges inside the WHIR opening are rare**: at a reachable boundary in the stacked
opening's WHIR opening, the share of bad challenges, discounted by the proof of work before the
group, is at most `2^-128`. -/
theorem whirDensity (h : List Ev) (p : VerifierProgram Bool)
    (hr : (programOf prog input).Reachable h) (hb : Boundary h)
    (hp : (programOf prog input).after h = some p) (hT : TailAt prog input h) :
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * badShare (seededLeanVm prog input) h p ≤ (2 : ℝ≥0∞)⁻¹ ^ 128 := by
  obtain ⟨s, ρ, cl, y, ρ', k, b, f, hk, hW, -, hadm, hall⟩ := hT
  obtain ⟨hwA, hcl⟩ := hadm hr
  refine badShare_le_of_tail (t := Doom.batchedT (Doom.stackClaims prog s cl y) ρ') hr hb hp hwA
    (isMultiaffine_batched _ hcl ρ') k hk hW
    (fun W ↦ b && (Doom.stackCands prog s ρ W).all f) fun h' hs hk' ↦ ?_
  obtain ⟨hd, ha, hre⟩ := hall h' hs hk'
  exact ⟨fun hn W hW' ↦ hd hn (Doom.stackCands prog) (Doom.whirTail prog) W hW', ha, hre⟩

end
end Recursion.Density
