/-
  Recursion.Count.CheckCost

  The counted escape checker within its budget.
-/

module

public import Recursion.Count.Run
public import Recursion.Count.Doom.Walks

/-!
# The escape checker's steps

At the verifier's program, every run costs at most `leanVmCost` quarters with commitments of
height at most `costHeight` (leanVM's `costLE_leanVmProgram`), so the runs are within `runPrice`
(`Recursion/Count/Run.lean`), the listed history has at most `eventsBound π` events, and the
listed roots at most `leanVmCost` roots of height at most `costHeight`. **`escapeCheck_steps_le`**:
for a doom of at most `Bd` steps at every prefix of the listed history, the counted escape checker
is within `checkerBudget L π Bd`.
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom VerifierProgram
open Recursion.Counted

@[expose] public section

attribute [local irreducible] instFintypeDigest instFintypeKState

variable (prog : LeanIsaProgram) (input : PublicInput)

theorem programOf_costs : (programOf prog input).Costs costHeight leanVmCost fun _ ↦ True :=
  costLE_leanVmProgram (bytecodeWords prog) (publicInputDigest input)

theorem programC_erase : (programC prog input).erase = programOf prog input :=
  CV.erase_leanVmVerifierProgramC _ _

/-- **The verifier's program is paced** from its lead. -/
theorem programC_paced : Paced (programC prog input) CV.verifierLead fun _ _ ↦ True :=
  (CV.pays_leanVmVerifierProgramC (bytecodeWords_le prog) _ 0).mono (by omega)
    fun _ _ _ _ _ ↦ trivial

theorem roots_nil (σ : Sponge) (st : List E) (os : List (List Opening)) :
    RootsNarrow ⟨σ, st, os, []⟩ := fun _ h ↦ by simp at h

/-- **The listed history is shaped.** -/
theorem historyC_shaped (L : List Bytes) (π : Proof) :
    HistShaped (Steps.historyC prog input L π).val := by
  unfold Steps.historyC
  simp only [bind_val, tick]
  rcases (seedRun (listedTable prog keccakAnswers L) (lookupPrice (keysOf prog L))
    (seedOf prog input)).val with _ | seed
  · simp [HistShaped]
  · simp only [bind_val]
    rcases hr : (Steps.xrunW (listedTable prog keccakAnswers L) (lookupPrice (keysOf prog L))
      (word prog L) (programC prog input) ⟨⟨seed, []⟩, π.stream, π.openings, []⟩ []).val with
        _ | ⟨a, s', hist⟩
    · simp [HistShaped]
    · simp only [step_val]
      exact xrunW_shaped _ _ _ _ _ _ (programC_paced prog input) (roots_nil _ _ _)
        (fun _ h ↦ by simp at h) hr

theorem seedOf_hs : (seedOf prog input).hs = [fun _ ↦ ivInput prog] := rfl

theorem seedRun_steps_le (H : Bytes → Option Digest) (hp : ℕ → ℕ) :
    (seedRun H hp (seedOf prog input)).steps ≤ seedPrice prog hp := by
  unfold seedRun seedPrice
  simp only [bind_steps, seedOf_hs, hsRun, priced_steps, priced_val, bind_val, tick]
  rcases H (ivInput prog) with _ | d
  · simp only [step_steps, step_val]; omega
  · simp only [bind_steps, append_steps, append_val, bind_val, step_steps, step_val,
      priced_steps, List.length_nil]
    omega

theorem wordPrice_mono (keys : List Bytes) {h ht : ℕ} (hh : h ≤ ht) :
    wordPrice keys h ≤ wordPrice keys ht := by
  unfold wordPrice descendPrice
  have h1 : 2 ^ h ≤ 2 ^ ht := Nat.pow_le_pow_right (by norm_num) hh
  have h2 : (h + 1) * (2 * bytesSize keys + 16 * keys.length + 8) ≤
      (ht + 1) * (2 * bytesSize keys + 16 * keys.length + 8) := Nat.mul_le_mul (by omega) le_rfl
  have := Nat.mul_le_mul h1 (Nat.add_le_add_right h2 1)
  omega

theorem historyC_steps_le (L : List Bytes) (π : Proof) :
    (Steps.historyC prog input L π).steps ≤
      listedRunPrice prog L π (wordPrice (keysOf prog L) costHeight) := by
  unfold Steps.historyC listedRunPrice
  simp only [bind_steps, tick]
  have hs := seedRun_steps_le prog input (listedTable prog keccakAnswers L)
    (lookupPrice (keysOf prog L))
  rcases (seedRun (listedTable prog keccakAnswers L) (lookupPrice (keysOf prog L))
    (seedOf prog input)).val with _ | seed
  · simp only [step_steps]; omega
  · simp only [bind_steps]
    have hx := xrunW_steps_le (listedTable prog keccakAnswers L) (lookupPrice (keysOf prog L))
      (word prog L) costHeight (wordPrice (keysOf prog L) costHeight)
      (fun r h w hh ↦ by simp only [word, priced_steps]; exact wordPrice_mono _ hh)
      (programOf prog input) leanVmCost _ ⟨⟨seed, []⟩, π.stream, π.openings, []⟩ []
      (programOf_costs prog input)
    have ht := xrunW_ticks (listedTable prog keccakAnswers L) (lookupPrice (keysOf prog L))
      (word prog L) costHeight (programC prog input) leanVmCost _
      ⟨⟨seed, []⟩, π.stream, π.openings, []⟩ [] ((programC_erase prog input).symm ▸
        programOf_costs prog input) (programC_paced prog input) (roots_nil _ _ _)
    rw [programC_erase] at ht
    simp only [List.length_nil] at hx ht
    unfold runPrice eventsBound
    split <;> simp only [step_steps] <;> omega

theorem listedRoots_steps_le (L : List Bytes) (π : Proof) :
    (Steps.listedRoots prog input L π).steps ≤ listedRunPrice prog L π 0 := by
  unfold Steps.listedRoots listedRunPrice
  simp only [bind_steps, tick]
  have hs := seedRun_steps_le prog input (listedTable prog keccakAnswers L)
    (lookupPrice (keysOf prog L))
  rcases (seedRun (listedTable prog keccakAnswers L) (lookupPrice (keysOf prog L))
    (seedOf prog input)).val with _ | seed
  · simp only [step_steps]; omega
  · simp only [bind_steps]
    have hx := run_steps_le (listedTable prog keccakAnswers L) (lookupPrice (keysOf prog L))
      costHeight (programOf prog input) leanVmCost _ ⟨⟨seed, []⟩, π.stream, π.openings, []⟩
      (programOf_costs prog input)
    have ht := run_ticks (listedTable prog keccakAnswers L) (lookupPrice (keysOf prog L))
      costHeight (programC prog input) leanVmCost _ ⟨⟨seed, []⟩, π.stream, π.openings, []⟩
      ((programC_erase prog input).symm ▸ programOf_costs prog input) (programC_paced prog input)
      (roots_nil _ _ _)
    rw [programC_erase] at ht
    simp only [List.length_nil] at hx ht
    unfold runPrice eventsBound
    split <;> simp only [step_steps] <;> omega

/-- The listed roots: at most `leanVmCost`, each of height at most `costHeight`. -/
theorem listedRoots_bounds (L : List Bytes) (π : Proof) :
    (Steps.listedRoots prog input L π).val.length ≤ leanVmCost ∧
      ∀ r ∈ (Steps.listedRoots prog input L π).val, r.2.1 ≤ costHeight := by
  unfold Steps.listedRoots
  simp only [bind_val, tick]
  rcases (seedRun (listedTable prog keccakAnswers L) (lookupPrice (keysOf prog L))
    (seedOf prog input)).val with _ | seed
  · simp
  · simp only [bind_val]
    rw [run_val_ofVP, programC_erase]
    rcases hr : (run (listedTable prog keccakAnswers L) (lookupPrice (keysOf prog L))
      (CProgram.ofVP (programOf prog input)) ⟨⟨seed, []⟩, π.stream, π.openings, []⟩).val with
        _ | _ | ⟨a, s'⟩
    · simp
    · simp
    · have := run_roots (listedTable prog keccakAnswers L) (lookupPrice (keysOf prog L)) costHeight
        (programOf prog input) leanVmCost _ _ (programOf_costs prog input) hr
      simp only [step_val, List.length_nil, zero_add] at this ⊢
      exact ⟨this.1, this.2 (by simp)⟩

theorem accepts_steps_le (π : Proof) : (accepts prog input π).steps ≤ acceptsPrice prog π := by
  unfold accepts acceptsPrice verify
  simp only [bind_steps, tick, bind_val, step_steps]
  have hs := seedRun_steps_le prog input keccakAnswers keccak256Price
  rcases (seedRun keccakAnswers keccak256Price (seedOf prog input)).val with _ | seed
  · simp only [step_steps]; omega
  · simp only [bind_steps]
    have hx := run_steps_le keccakAnswers keccak256Price costHeight (programOf prog input)
      leanVmCost _ ⟨⟨seed, []⟩, π.stream, π.openings, []⟩ (programOf_costs prog input)
    have ht := run_ticks keccakAnswers keccak256Price costHeight (programC prog input) leanVmCost _
      ⟨⟨seed, []⟩, π.stream, π.openings, []⟩
      ((programC_erase prog input).symm ▸ programOf_costs prog input) (programC_paced prog input)
      (roots_nil _ _ _)
    rw [programC_erase] at ht
    simp only [List.length_nil] at hx ht
    unfold runPrice eventsBound
    split <;> simp only [step_steps] <;> omega

theorem historyC_length_le (L : List Bytes) (π : Proof) :
    (Steps.historyC prog input L π).val.length ≤ eventsBound π := by
  unfold Steps.historyC eventsBound
  simp only [bind_val, tick]
  rcases (seedRun (listedTable prog keccakAnswers L) (lookupPrice (keysOf prog L))
    (seedOf prog input)).val with _ | seed
  · simp
  · simp only [bind_val]
    rw [xrunW_val_ofVP, programC_erase]
    rcases hr : (Steps.xrunW (listedTable prog keccakAnswers L) (lookupPrice (keysOf prog L))
      (word prog L) (CProgram.ofVP (programOf prog input))
      ⟨⟨seed, []⟩, π.stream, π.openings, []⟩ []).val with _ | ⟨a, s', hist⟩
    · simp
    · have := xrunW_length_le (listedTable prog keccakAnswers L) (lookupPrice (keysOf prog L))
        (word prog L) costHeight (programOf prog input) leanVmCost _ _ _
        (programOf_costs prog input) hr
      simp only [step_val, List.length_nil] at this ⊢
      omega

theorem bytesSize_ge {keys : List Bytes} {x : Bytes} (hx : x ∈ keys) :
    x.length ≤ bytesSize keys := by
  unfold bytesSize
  exact List.le_sum_of_mem (List.mem_map_of_mem hx)

theorem keccak256Price_mono {m n : ℕ} (h : m ≤ n) : keccak256Price m ≤ keccak256Price n := by
  unfold keccak256Price
  exact Nat.mul_le_mul (by have := Nat.div_le_div_right (c := 136) h; omega) le_rfl

theorem sameDigestS_steps_le (L : List Bytes) {x y : Bytes} (hx : x ∈ keysOf prog L)
    (hy : y ∈ keysOf prog L) :
    (sameDigestS x y).steps ≤
      bytesSize (keysOf prog L) + 2 * keccak256Price (bytesSize (keysOf prog L)) + 7 := by
  unfold sameDigestS
  simp only [bind_steps, priced_steps, priced_val]
  have hxs := bytesSize_ge hx
  have := keccak256Price_mono hxs
  have := keccak256Price_mono (bytesSize_ge hy)
  have : min x.length y.length ≤ x.length := min_le_left _ _
  cases hd : decide (x ≠ y) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, priced_steps, step_steps] <;> omega

theorem collidesWithS_steps_le (L : List Bytes) {x : Bytes} (hx : x ∈ keysOf prog L) :
    (collidesWithS prog L x).steps ≤ setupPrice prog + (keysOf prog L).length *
      (bytesSize (keysOf prog L) + 2 * keccak256Price (bytesSize (keysOf prog L)) + 8) + 1 := by
  unfold collidesWithS
  simp only [bind_steps, tick_steps]
  have := any_steps_le (sameDigestS x) _ (keysOf prog L) fun y hy ↦
    sameDigestS_steps_le prog L hx hy
  have e : (keysOf prog L).length * (bytesSize (keysOf prog L) +
      2 * keccak256Price (bytesSize (keysOf prog L)) + 7 + 1) = (keysOf prog L).length *
      (bytesSize (keysOf prog L) + 2 * keccak256Price (bytesSize (keysOf prog L)) + 8) := rfl
  omega

theorem collisionB_steps_le (L : List Bytes) :
    (Steps.collisionB prog L).steps ≤ collisionPrice prog L := by
  unfold Steps.collisionB collisionPrice
  simp only [bind_steps, tick_steps]
  have := any_steps_le (collidesWithS prog L) _ (keysOf prog L) fun x hx ↦
    collidesWithS_steps_le prog L hx
  have e : (keysOf prog L).length * (setupPrice prog + (keysOf prog L).length *
      (bytesSize (keysOf prog L) + 2 * keccak256Price (bytesSize (keysOf prog L)) + 8) + 1 + 1) =
      (keysOf prog L).length * (setupPrice prog + (keysOf prog L).length *
      (bytesSize (keysOf prog L) + 2 * keccak256Price (bytesSize (keysOf prog L)) + 8) + 2) := rfl
  omega

theorem boundaryB_steps_le (h : List Ev) : (Steps.boundaryB h).steps ≤ h.length + 2 := by
  unfold Steps.boundaryB
  split
  · simp
  · simp only [bind_steps, getLast?_steps, step_steps]; omega

theorem noBoundaryAt_steps_le {ℓ : ℕ} (h h_e : List Ev) (n : ℕ) (hh : h.length ≤ ℓ)
    (he : h_e.length ≤ ℓ) : (noBoundaryAt h h_e n).steps ≤ 3 * ℓ + 6 := by
  unfold noBoundaryAt
  simp only [bind_steps, tick_steps]
  split
  · simp only [bind_steps, take_steps, step_steps, take_val]
    have := boundaryB_steps_le (h_e.take n)
    have : (h_e.take n).length ≤ h_e.length := List.length_take_le' _ _
    have : min n h_e.length ≤ h_e.length := min_le_right _ _
    omega
  · simp only [step_steps]; omega

theorem groupEndB_steps_le {P : CProgram Bool} {Q : Bool → ℕ → Prop}
    (hP : Paced P CV.verifierLead Q) {ℓ : ℕ} (h h_e : List Ev) (hh : h.length ≤ ℓ)
    (he : h_e.length ≤ ℓ) (hs : HistShaped h_e) :
    (Steps.groupEndB P h h_e).steps ≤ groupEndPrice ℓ := by
  unfold Steps.groupEndB groupEndPrice
  simp only [bind_steps, range_steps, tick_steps, range_val]
  have ha := all_steps_le (noBoundaryAt h h_e) (3 * ℓ + 6) (List.range (h_e.length + 1))
    fun n _ ↦ noBoundaryAt_steps_le h h_e n hh he
  simp only [List.length_range] at ha
  have hm : (h_e.length + 1) * (3 * ℓ + 6 + 1) ≤ (ℓ + 1) * (3 * ℓ + 7) :=
    Nat.mul_le_mul (by omega) (by omega)
  split
  · simp only [bind_steps, step_steps]
    have := after_steps_le P h_e hP hs
    have := Nat.mul_le_mul_left gapMax he
    omega
  · simp only [step_steps]; omega

theorem HistShaped.take {l : List Ev} (hl : HistShaped l) (n : ℕ) : HistShaped (l.take n) :=
  fun rows hr ↦ hl rows (List.mem_of_mem_take hr)

theorem groupEndTest_steps_le {P : CProgram Bool} {Q : Bool → ℕ → Prop}
    (hP : Paced P CV.verifierLead Q) (hist : List Ev) (hs : HistShaped hist) (n e : ℕ) :
    (groupEndTest P hist n e).steps ≤ 2 * (hist.length + 1) + groupEndPrice hist.length := by
  unfold groupEndTest
  simp only [bind_steps, take_steps, take_val]
  have := groupEndB_steps_le hP (hist.take n) (hist.take e) (ℓ := hist.length)
    (List.length_take_le' _ _) (List.length_take_le' _ _) (hs.take e)
  have : min n hist.length ≤ hist.length := min_le_right _ _
  have : min e hist.length ≤ hist.length := min_le_right _ _
  omega

theorem groupEndAt_steps_le {P : CProgram Bool} {Q : Bool → ℕ → Prop}
    (hP : Paced P CV.verifierLead Q) (hist : List Ev) (hs : HistShaped hist) (n : ℕ) :
    (Steps.groupEndAt P hist n).steps ≤ groupEndAtPrice hist.length := by
  unfold Steps.groupEndAt groupEndAtPrice
  simp only [bind_steps, tick_steps, range_steps, range_val]
  have hf := filter_steps_le (fun e ↦ step (decide (n ≤ e))) 1 (List.range (hist.length + 1))
    fun _ _ ↦ by simp
  have hl := length_filter_val_le (fun e ↦ step (decide (n ≤ e))) (List.range (hist.length + 1))
  have hd := find?_steps_le (groupEndTest P hist n) _
    (filter (fun e ↦ step (decide (n ≤ e))) (List.range (hist.length + 1))).val fun e _ ↦
      groupEndTest_steps_le hP hist hs n e
  simp only [List.length_range] at hf hl
  have hm := Nat.mul_le_mul hl (le_refl (2 * (hist.length + 1) + groupEndPrice hist.length + 1))
  omega

theorem opensB_steps_le {ℓ : ℕ} (h h_e : List Ev) (hh : h.length ≤ ℓ) (he : h_e.length ≤ ℓ) :
    (Steps.opensB h h_e).steps ≤ 4 * ℓ + 3 := by
  unfold Steps.opensB
  simp only [bind_steps, tick_steps, drop_steps, drop_val]
  have := any_steps_le isQueryS 1 (h_e.drop h.length) fun e _ ↦ by simp [isQueryS]
  simp only [List.length_drop] at this
  have : min h.length h_e.length ≤ ℓ := (min_le_left _ _).trans hh
  omega

theorem completeB_steps_le (keys : List Bytes) (pairs : List (Bytes × Digest))
    (r : Digest × ℕ × ℕ) (hr : r.2.1 ≤ costHeight) :
    (Steps.completeB keys pairs r).steps ≤ completePrice keys := by
  unfold Steps.completeB completePrice
  simp only [bind_steps, range_steps, range_val]
  have := all_steps_le (descendS keys pairs r) (descendPrice keys r.2.1) (List.range (2 ^ r.2.1))
    fun _ _ ↦ by simp [descendS]
  simp only [List.length_range] at this
  have h1 : 2 ^ r.2.1 ≤ 2 ^ costHeight := Nat.pow_le_pow_right (by norm_num) hr
  have h2 : descendPrice keys r.2.1 ≤ descendPrice keys costHeight := by
    unfold descendPrice; exact Nat.mul_le_mul (by omega) le_rfl
  have := Nat.mul_le_mul h1 (Nat.add_le_add_right h2 1)
  omega

theorem pairs_steps_le (L : List Bytes) :
    (pairs prog L).steps ≤ setupPrice prog + pairsPrice (keysOf prog L) := by
  simp [pairs, tick]

theorem groupEndPrice_mono {a b : ℕ} (h : a ≤ b) : groupEndPrice a ≤ groupEndPrice b := by
  unfold groupEndPrice
  have := Nat.mul_le_mul (Nat.add_le_add_right h 1)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h) 7)
  have := Nat.mul_le_mul_left gapMax h
  omega

theorem groupEndAtPrice_mono {a b : ℕ} (h : a ≤ b) : groupEndAtPrice a ≤ groupEndAtPrice b := by
  unfold groupEndAtPrice
  have := groupEndPrice_mono h
  have := Nat.mul_le_mul (Nat.add_le_add_right h 1)
    (show 2 * (a + 1) + groupEndPrice a + 1 ≤ 2 * (b + 1) + groupEndPrice b + 1 by omega)
  omega

/-- **An escape from a prefix**, within `prefixPrice`. -/
theorem escapeAt_steps_le (d : List Ev → Counted Bool) (L : List Bytes) (π : Proof) (Bd : ℕ)
    (hist : List Ev) (hℓ : hist.length ≤ eventsBound π) (hs : HistShaped hist)
    (hd : ∀ m, (d (hist.take m)).steps ≤ Bd) (n : ℕ) :
    (escapeAt prog input d L π hist n).steps ≤ prefixPrice prog L π (eventsBound π) Bd := by
  unfold escapeAt prefixPrice
  have hb := boundaryB_steps_le (hist.take n)
  have htn : (hist.take n).length ≤ eventsBound π := (List.length_take_le' _ _).trans hℓ
  have hmn : min n hist.length ≤ eventsBound π := (min_le_right _ _).trans hℓ
  have hdn := hd n
  have hga := groupEndAt_steps_le (programC_paced prog input) hist hs n
  have hgm := groupEndAtPrice_mono hℓ
  have hLR := listedRoots_steps_le prog input L π
  have hRB := listedRoots_bounds prog input L π
  have hP := pairs_steps_le prog L
  simp only [bind_steps, take_steps, take_val]
  cases (Steps.boundaryB (hist.take n)).val
  · simp only [Bool.not_false, ↓reduceIte, step_steps]; omega
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_steps]
    cases (d (hist.take n)).val
    · simp only [Bool.not_false, ↓reduceIte, step_steps]; omega
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_steps, tick_steps]
      cases (Steps.groupEndAt (programC prog input) hist n).val with
      | none => simp only [step_steps]; omega
      | some e =>
        simp only [bind_steps, take_steps, take_val]
        have hde := hd e
        have hme : min e hist.length ≤ eventsBound π := (min_le_right _ _).trans hℓ
        have ho := opensB_steps_le (hist.take n) (hist.take e) htn
          ((List.length_take_le' _ _).trans hℓ)
        cases (d (hist.take e)).val
        · simp only [Bool.false_eq_true, ↓reduceIte, bind_steps]
          cases (Steps.opensB (hist.take n) (hist.take e)).val
          · simp only [Bool.not_false, ↓reduceIte, step_steps]; omega
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_steps, 
              commitCount, priced_steps, priced_val, take_steps, take_val]
            have hrs := all_steps_le (Steps.completeB (keysOf prog L) (pairs prog L).val)
              (completePrice (keysOf prog L))
              ((Steps.listedRoots prog input L π).val.take (commits (hist.take n)).length)
              fun r hr ↦ completeB_steps_le _ _ r (hRB.2 r (List.mem_of_mem_take hr))
            have hrl : ((Steps.listedRoots prog input L π).val.take
                (commits (hist.take n)).length).length ≤ leanVmCost :=
              (List.length_take_le' _ _).trans hRB.1
            have := Nat.mul_le_mul hrl (le_refl (completePrice (keysOf prog L) + 1))
            have : min (commits (hist.take n)).length
                (Steps.listedRoots prog input L π).val.length ≤ leanVmCost :=
              (min_le_right _ _).trans hRB.1
            omega
        · simp only [↓reduceIte, step_steps]; omega

/-- **The counted escape checker within its budget**, for a doom of at most `Bd` steps at every
prefix of the listed history. -/
theorem escapeCheck_steps_le (d : List Ev → Counted Bool) (L : List Bytes) (π : Proof) (Bd : ℕ)
    (hd : ∀ m, (d ((Steps.historyC prog input L π).val.take m)).steps ≤ Bd) :
    (Steps.escapeCheck prog input d L π).steps ≤ checkerBudget prog L π Bd := by
  have hH := historyC_steps_le prog input L π
  have hℓ := historyC_length_le prog input L π
  have hC := collisionB_steps_le prog L
  have hA := accepts_steps_le prog input π
  have hpre := any_steps_le (escapeAt prog input d L π (Steps.historyC prog input L π).val)
    (prefixPrice prog L π (eventsBound π) Bd)
    (List.range ((Steps.historyC prog input L π).val.length + 1))
    fun n _ ↦ escapeAt_steps_le prog input d L π Bd _ hℓ (historyC_shaped prog input L π) hd n
  simp only [List.length_range] at hpre
  have hm := Nat.mul_le_mul (Nat.add_le_add_right hℓ 1)
    (le_refl (prefixPrice prog L π (eventsBound π) Bd + 1))
  unfold Steps.escapeCheck checkerBudget
  simp only [bind_steps]
  have h0 := Nat.zero_le ((eventsBound π + 1) * (prefixPrice prog L π (eventsBound π) Bd + 1))
  cases (Steps.collisionB prog L).val
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_steps]
    cases (accepts prog input π).val
    · simp only [Bool.not_false, ↓reduceIte, step_steps]
      omega
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_steps, tick_steps,
        range_steps, range_val]
      omega
  · simp only [↓reduceIte, step_steps]
    omega

end
end Recursion.Steps
