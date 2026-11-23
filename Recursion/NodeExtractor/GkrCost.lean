/-
  Recursion.NodeExtractor.GkrCost

  The price of the verifier's sumcheck and of the bus's GKR walk, compiled.
-/

module

public import Recursion.NodeExtractor.GkrC
public import Recursion.NodeExtractor.WhirInv

/-!
# The price of the sumcheck and of the GKR walk

On states of the invariant (`Inv L`):

* `sumcheckPrice c k`: a sumcheck of `k` rounds of round polynomials of `c ≤ 5` coefficients
  (`sumcheckSC_cost`); it returns `k` challenges (`sumcheckS_spec`);
* `gkrStepPrice p`: a step of the GKR walk at a point of at most `p` coordinates
  (`gkrStepSC_cost`); it returns three values and a point of `step` more coordinates
  (`gkrStepS_spec`);
* **`gkrPrice depth`**: the walk of `depth ≤ 40` levels (`gkrSC_cost`).
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Cost.Library LeanVM.Parameters
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## What the sumcheck and a step return -/

theorem roundEqS_inv {L count : ℕ} {claim e : E} {s : VerifierProgramState} (h : Inv L s)
    {r : List E × VerifierProgramState} (hr : roundEqS count claim e s = some r) : Inv L r.2 := by
  unfold roundEqS at hr
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
  exact (readNS_inv _ h ht).1

theorem roundPolyS_inv {L count : ℕ} {claim : E} {eq : Option E} {s : VerifierProgramState}
    (h : Inv L s) {r : List E × VerifierProgramState} (hr : roundPolyS count claim eq s = some r) :
    Inv L r.2 := by
  cases eq with
  | none => exact (roundPlainS_inv h hr).1
  | some e => exact roundEqS_inv h hr

theorem roundPolyS_length {count : ℕ} {claim : E} {eq : Option E} {s : VerifierProgramState}
    (hc : 2 ≤ count) {r : List E × VerifierProgramState} (hr : roundPolyS count claim eq s = some r) :
    r.1.length = count := by
  cases eq with
  | none => exact roundPlainS_length hc hr
  | some e =>
    unfold roundPolyS roundEqS at hr
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
    simp only [List.length_cons, readNS_length _ _ ht]
    omega

theorem sumcheckS_spec (count : ℕ) : ∀ (eqs : List (Option E)) (claim : E) (s : VerifierProgramState)
    {L : ℕ} {r : (List E × E) × VerifierProgramState}, Inv L s → sumcheckS claim count eqs s = some r →
    Inv L r.2 ∧ r.1.1.length = eqs.length
  | [], _, s, L, r, h, hr => by
    simp only [sumcheckS, Option.some.injEq] at hr; subst hr; exact ⟨h, rfl⟩
  | eq :: eqs, claim, s, L, r, h, hr => by
    simp only [sumcheckS] at hr
    rcases h1 : roundPolyS count claim eq s with _ | ⟨message, s1⟩
    · simp [h1] at hr
    simp only [h1] at hr
    have i1 := roundPolyS_inv h h1
    obtain ⟨i2, -⟩ := sampleS_inv i1
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
    obtain ⟨i3, l3⟩ := sumcheckS_spec count eqs _ _ i2 ht
    exact ⟨i3, by simp [l3]⟩

theorem gkrStepS_spec (step : ℕ) (gs : GkrState) {L : ℕ} {s : VerifierProgramState} (h : Inv L s)
    {r : GkrState × VerifierProgramState} (hr : gkrStepS step gs s = some r) :
    Inv L r.2 ∧ r.1.values.length = 3 ∧ r.1.point.length = gs.point.length + step := by
  unfold gkrStepS at hr
  rcases h0 : sampleS s with ⟨combiner, s1⟩
  obtain ⟨i1, -⟩ := sampleS_inv h
  rw [h0] at i1
  simp only [h0] at hr
  rcases h1 : sumcheckS (polyEval gs.values combiner) (2 ^ step + 1) (gs.point.map some) s1 with
    _ | ⟨⟨x, claim'⟩, s2⟩
  · simp [h1] at hr
  simp only [h1] at hr
  obtain ⟨i2, l2⟩ := sumcheckS_spec _ _ _ _ i1 h1
  rcases h3 : readNS (2 ^ step) s2 with _ | ⟨c0, s3⟩
  · simp [h3] at hr
  simp only [h3] at hr
  obtain ⟨i3, -⟩ := readNS_inv _ i2 h3
  rcases h4 : readNS (2 ^ step) s3 with _ | ⟨c1, s4⟩
  · simp [h4] at hr
  simp only [h4] at hr
  obtain ⟨i4, -⟩ := readNS_inv _ i3 h4
  rcases h5 : readNS (2 ^ step) s4 with _ | ⟨c2, s5⟩
  · simp [h5] at hr
  simp only [h5] at hr
  obtain ⟨i5, -⟩ := readNS_inv _ i4 h5
  split at hr
  · rcases h6 : sampleNS step s5 with ⟨y, s6⟩
    obtain ⟨i6, -⟩ := sampleNS_inv step i5
    rw [h6] at i6
    have l6 := length_sampleNS step s5
    rw [h6] at l6
    simp only [h6, Option.some.injEq] at hr
    subst hr
    simp only at i6 l2 l6 ⊢
    refine ⟨i6, by simp, ?_⟩
    simp only [List.length_append, l6, l2, List.length_map]
    omega
  · simp at hr

/-! ## The prices -/

variable (P : MachineProgram)

/-- **A sumcheck** of `k` rounds of round polynomials of `c` coefficients. -/
def sumcheckPrice (c k : ℕ) : ℕ := k * (roundPrice c + sampleSPrice + 1100 * c + 200) + 13

theorem sumcheckSC_cost (hP : Includes P sumcheckSC.costDeps) (count : ℕ) (hc : 2 ≤ count)
    (hc' : count < 2 ^ 64) :
    ∀ (eqs : List (Option E)) (claim : E) (s : VerifierProgramState) {L : ℕ}, Inv L s →
      machineCost P sumcheckSC.costIdx [encodeValue claim, encodeValue count, encodeValue eqs,
        encodeValue s] ≤ sumcheckPrice count eqs.length
  | [], _, _, _, _ => by rw [sumcheckSC.costEq_nil P hP]; unfold sumcheckPrice; omega
  | eq :: eqs, claim, s, L, h => by
    rw [sumcheckSC.costEq_cons P hP]
    have c1 := roundPolySC_cost P (by includes) count claim eq s hc' h.1
    have e : (eqs.length + 1) * (roundPrice count + sampleSPrice + 1100 * count + 200) =
        eqs.length * (roundPrice count + sampleSPrice + 1100 * count + 200) +
          (roundPrice count + sampleSPrice + 1100 * count + 200) := by ring
    unfold sumcheckPrice
    simp only [List.length_cons]
    rcases h1 : roundPolyS count claim eq s with _ | ⟨message, s1⟩
    · simp only; omega
    simp only
    have i1 := roundPolyS_inv h h1
    have l1 := roundPolyS_length hc h1
    simp only at l1
    have c2 := sampleSC_cost P (by includes) s1 i1.1
    rcases h2 : sampleS s1 with ⟨c, s2⟩
    obtain ⟨i2, -⟩ := sampleS_inv i1
    rw [h2] at i2
    simp only
    have c3 := polyEvalC_cost P (by includes) message c
    have c4 := sumcheckSC_cost hP count hc hc' eqs (polyEval message c) s2 i2
    have c5 := optionMap_cost P (by includes) _ (.closure tailRoundsSC.lam0.costIdx [encodeValue c])
      (fun r ↦ RunsApp.of_spec (tailRoundsSC.lam0.costSpec P (by includes) c r)) 40
      (sumcheckS (polyEval message c) count eqs s2) (fun r _ ↦ by
        simp only [appCost_fn, List.cons_append, List.nil_append]
        rw [tailRoundsSC.lam0.costEq P (by includes)]
        simp)
    unfold sumcheckPrice at c4
    omega

/-- **A step of the GKR walk** at a point of at most `p` coordinates. -/
def gkrStepPrice (p : ℕ) : ℕ :=
  2 * sampleSPrice + sumcheckPrice 5 p + 3 * ((readSPrice + 60) * 4 + 11) + 2 * (sampleSPrice + 30) +
    30 * p + 70000

theorem sumcheckPrice_mono {c c' k : ℕ} (h : c ≤ c') : sumcheckPrice c k ≤ sumcheckPrice c' k := by
  unfold sumcheckPrice roundPrice
  generalize readSPrice + 60 = A
  generalize sampleSPrice = B
  have : (c + 1) * A ≤ (c' + 1) * A := Nat.mul_le_mul_right _ (by omega)
  have := Nat.mul_le_mul_left k (show (c + 1) * A + 400 * c + 1300 + B + 1100 * c + 200 ≤
    (c' + 1) * A + 400 * c' + 1300 + B + 1100 * c' + 200 by omega)
  omega

theorem gkrStepSC_cost (hP : Includes P gkrStepSC.costDeps) (step : ℕ) (hs : 1 ≤ step) (hs' : step ≤ 2)
    (gs : GkrState) (hv : gs.values.length ≤ 3) (hp : gs.point.length < 2 ^ 62) {L : ℕ}
    (s : VerifierProgramState) (h : Inv L s) :
    machineCost P gkrStepSC.costIdx [encodeValue step, encodeValue gs, encodeValue s] ≤
      gkrStepPrice gs.point.length := by
  rw [gkrStepSC.costEq P hP]
  have hpow : 2 ^ step ≤ 4 := le_trans (Nat.pow_le_pow_right (n := 2) (by norm_num) hs') (by norm_num)
  have hpow1 : 2 ≤ 2 ^ step := le_trans (by norm_num) (Nat.pow_le_pow_right (n := 2) (by norm_num) hs)
  have p1 : 1 <<< step < 2 ^ 64 := by rw [Nat.one_shiftLeft]; omega
  have m : (readSPrice + 60) * 2 ^ step ≤ (readSPrice + 60) * 4 := Nat.mul_le_mul_left _ hpow
  rw [limbs_of_lt p1, limbs_of_lt (by omega : step < 2 ^ 64), limbs_of_lt (by omega : 2 ^ step + 1 < 2 ^ 64),
    limbs_of_lt (by omega : 2 ^ step < 2 ^ 64)]
  simp only [max_self]
  have c0 := sampleSC_cost P (by includes) s h.1
  unfold gkrStepPrice
  rcases h0 : sampleS s with ⟨combiner, s1⟩
  obtain ⟨i1, -⟩ := sampleS_inv h
  rw [h0] at i1
  simp only
  have c1 := polyEvalC_cost P (by includes) gs.values combiner
  have c2 := map_cost P (by includes) _ (.closure gkrStepSC.lam0.costIdx [])
    (fun a ↦ RunsApp.of_spec (gkrStepSC.lam0.costSpec P (by includes) a)) 10 gs.point
    (fun a _ ↦ by rw [appCost_fn, List.nil_append, gkrStepSC.lam0.costEq P (by includes)]; simp)
  have c3 := sumcheckSC_cost P (by includes) (2 ^ step + 1) (by omega) (by omega) (gs.point.map some)
    (polyEval gs.values combiner) s1 i1
  have c3' := sumcheckPrice_mono (k := (gs.point.map some).length) (show 2 ^ step + 1 ≤ 5 by omega)
  rw [List.length_map] at c3' c3
  rcases h1 : sumcheckS (polyEval gs.values combiner) (2 ^ step + 1) (gs.point.map some) s1 with
    _ | ⟨⟨x, claim'⟩, s2⟩
  · simp only; omega
  simp only
  obtain ⟨i2, -⟩ := sumcheckS_spec _ _ _ _ i1 h1
  have r1 := readNS_cost P (by includes) (2 ^ step) s2 (by omega) i2.1
  rcases h3 : readNS (2 ^ step) s2 with _ | ⟨c0', s3⟩
  · simp only; omega
  simp only
  obtain ⟨i3, -⟩ := readNS_inv _ i2 h3
  have r2 := readNS_cost P (by includes) (2 ^ step) s3 (by omega) i3.1
  rcases h4 : readNS (2 ^ step) s3 with _ | ⟨c1', s4⟩
  · simp only; omega
  simp only
  obtain ⟨i4, -⟩ := readNS_inv _ i3 h4
  have r3 := readNS_cost P (by includes) (2 ^ step) s4 (by omega) i4.1
  rcases h5 : readNS (2 ^ step) s4 with _ | ⟨c2', s5⟩
  · simp only; omega
  simp only
  obtain ⟨i5, -⟩ := readNS_inv _ i4 h5
  have l0 := readNS_length _ _ h3
  have l1 := readNS_length _ _ h4
  have l2 := readNS_length _ _ h5
  simp only at l0 l1 l2
  have hprod : ∀ c ∈ [c0', c1', c2'], c.length ≤ 4 := by
    intro c hc; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> omega
  have c4 := map_cost P (by includes) _ (.closure gkrStepSC.lam1.costIdx [])
    (fun a ↦ RunsApp.of_spec (gkrStepSC.lam1.costSpec P (by includes) a)) 3000 [c0', c1', c2']
    (fun a ha ↦ by
      rw [appCost_fn, List.nil_append, gkrStepSC.lam1.costEq P (by includes), prodEC.costEq P (by includes)]
      have := listFoldl_le P (by includes) (fun a b : E ↦ a * b) (.closure eqEvalC.lam0.costIdx [])
        (fun a b ↦ RunsApp.of_spec (eqEvalC.lam0.costSpec P (by includes) a b)) 600 (fun _ ↦ True) a 1 trivial
        (fun acc _ b _ ↦ ⟨trivial, by
          rw [appCost_fn, List.nil_append, eqEvalC.lam0.costEq P (by includes)]
          norm_num⟩)
      have := hprod a ha
      simp only [List.length_nil]
      omega)
  have c5 := polyEvalC_cost P (by includes) ([c0', c1', c2'].map prodE) combiner
  simp only [List.length_map, List.length_cons, List.length_nil] at c4 c5
  have e : (gs.point.map some).length = gs.point.length := List.length_map _
  have c6 := sampleNS_cost P (by includes) step s5 (by omega) i5.1
  have l6 := length_sampleNS step s5
  have c7 := map_cost P (by includes) _ (.closure gkrStepSC.lam2.costIdx [encodeValue (sampleNS step s5).1])
    (fun a ↦ RunsApp.of_spec (gkrStepSC.lam2.costSpec P (by includes) (sampleNS step s5).1 a)) 9000
    [c0', c1', c2']
    (fun a ha ↦ by
      rw [appCost_fn, List.cons_append, List.nil_append, gkrStepSC.lam2.costEq P (by includes)]
      have := multilinearEvalC_cost P (by includes) a (sampleNS step s5).1
      have := hprod a ha
      have : (sampleNS step s5).1.length * (1100 * a.length + 30) ≤ 2 * (1100 * 4 + 30) :=
        Nat.mul_le_mul (by omega) (by omega)
      simp only [List.length_cons, List.length_nil]
      omega)
  have c8 := append_cost P (by includes) (sampleNS step s5).1 x
  have m2 : (sampleSPrice + 30) * step ≤ (sampleSPrice + 30) * 2 := Nat.mul_le_mul_left _ hs'
  simp only [List.length_cons, List.length_nil] at c7
  rw [l6] at c8
  split_ifs <;> omega

theorem gkrStepPrice_mono {p p' : ℕ} (h : p ≤ p') : gkrStepPrice p ≤ gkrStepPrice p' := by
  unfold gkrStepPrice sumcheckPrice
  gcongr

/-- **The GKR walk's layers**, `d` levels. -/
def gkrLayersPrice (d : ℕ) : ℕ := d * (gkrStepPrice 40 + 100) + 20

theorem gkrLayersS_cost (hP : Includes P Auto.Recursion.NodeExtractor.gkrLayersS.c1302.costDeps) {L : ℕ} :
    ∀ (n d : ℕ), d ≤ n → ∀ (gs : GkrState) (s : VerifierProgramState), Inv L s →
      gs.values.length ≤ 3 → gs.point.length + d ≤ 40 →
      machineCost P Auto.Recursion.NodeExtractor.gkrLayersS.c1302.costIdx
        [encodeValue d, encodeValue gs, encodeValue s] ≤ gkrLayersPrice d
  | 0, d, hd, gs, s, h, hv, hp => by
    obtain rfl : d = 0 := by omega
    rw [Auto.Recursion.NodeExtractor.gkrLayersS.c1302.costEq P hP]
    unfold gkrLayersPrice; simp
  | n + 1, d, hd, gs, s, h, hv, hp => by
    rw [Auto.Recursion.NodeExtractor.gkrLayersS.c1302.costEq P hP, limbs_of_lt (by omega : d < 2 ^ 64)]
    unfold gkrLayersPrice
    rcases d with _ | k
    · simp only [Nat.rec_zero]; omega
    simp only
    rw [limbs_of_lt (by omega : k < 2 ^ 64)]
    rcases k with _ | k1
    · simp only [Nat.rec_zero]
      have c1 := gkrStepSC_cost P (by includes) 1 le_rfl (by norm_num) gs hv (by omega) s h
      have c1' := gkrStepPrice_mono (show gs.point.length ≤ 40 by omega)
      rcases h1 : gkrStepS 1 gs s with _ | ⟨g1, s1⟩
      · simp only; omega
      simp only
      obtain ⟨i1, v1, p1⟩ := gkrStepS_spec 1 gs h h1
      simp only at i1 v1 p1
      have := gkrLayersS_cost hP n 0 (by omega) g1 s1 i1 (by omega) (by omega)
      unfold gkrLayersPrice at this
      omega
    simp only
    rw [limbs_of_lt (by omega : k1 < 2 ^ 64), limbs_of_lt (by omega : k1 % 2 < 2 ^ 64)]
    have e : (k1 + 1 + 1) * (gkrStepPrice 40 + 100) =
        k1 * (gkrStepPrice 40 + 100) + 2 * (gkrStepPrice 40 + 100) := by ring
    split
    · have c1 := gkrStepSC_cost P (by includes) 1 le_rfl (by norm_num) gs hv (by omega) s h
      have c1' := gkrStepPrice_mono (show gs.point.length ≤ 40 by omega)
      rcases h1 : gkrStepS 1 gs s with _ | ⟨g1, s1⟩
      · simp only; omega
      simp only
      obtain ⟨i1, v1, p1⟩ := gkrStepS_spec 1 gs h h1
      simp only at i1 v1 p1
      have := gkrLayersS_cost hP n (k1 + 1) (by omega) g1 s1 i1 (by omega) (by omega)
      unfold gkrLayersPrice at this
      rw [limbs_of_lt (by omega : k1 + 1 < 2 ^ 64)]
      have e2 : (k1 + 1) * (gkrStepPrice 40 + 100) = k1 * (gkrStepPrice 40 + 100) + (gkrStepPrice 40 + 100) := by
        ring
      simp only [max_self]
      omega
    · have c1 := gkrStepSC_cost P (by includes) 2 (by norm_num) le_rfl gs hv (by omega) s h
      have c1' := gkrStepPrice_mono (show gs.point.length ≤ 40 by omega)
      rcases h1 : gkrStepS 2 gs s with _ | ⟨g1, s1⟩
      · simp only; omega
      simp only
      obtain ⟨i1, v1, p1⟩ := gkrStepS_spec 2 gs h h1
      simp only at i1 v1 p1
      have := gkrLayersS_cost hP n k1 (by omega) g1 s1 i1 (by omega) (by omega)
      unfold gkrLayersPrice at this
      omega

/-- **The GKR walk** of `d` levels. -/
def gkrPrice (d : ℕ) : ℕ := 2 * readSPrice + gkrLayersPrice d + 100

theorem gkrSC_cost (hP : Includes P gkrSC.costDeps) (d : ℕ) (hd : d ≤ 40) {L : ℕ}
    (s : VerifierProgramState) (h : Inv L s) :
    machineCost P gkrSC.costIdx [encodeValue d, encodeValue s] ≤ gkrPrice d := by
  rw [gkrSC.costEq P hP]
  have c1 := readSC_cost P (by includes) s h.1
  unfold gkrPrice
  rcases h1 : readS s with _ | ⟨shared, s1⟩
  · simp only; have := Nat.zero_le (gkrLayersPrice d); omega
  simp only
  obtain ⟨i1, -⟩ := readS_inv h h1
  have c2 := readSC_cost P (by includes) s1 i1.1
  rcases h2 : readS s1 with _ | ⟨count, s2⟩
  · simp only; have := Nat.zero_le (gkrLayersPrice d); omega
  simp only
  obtain ⟨i2, -⟩ := readS_inv i1 h2
  have c3 := gkrLayersS_cost P (by includes) d d le_rfl ⟨[shared, shared, count], []⟩ s2 i2 (by simp)
    (by simp; omega)
  have c4 := optionMap_cost P (by includes) _ (.closure gkrSC.lam0.costIdx [encodeValue count])
    (fun r ↦ RunsApp.of_spec (gkrSC.lam0.costSpec P (by includes) count r)) 30
    (gkrLayersS d ⟨[shared, shared, count], []⟩ s2) (fun r _ ↦ by
      simp only [appCost_fn, List.cons_append, List.nil_append]
      rw [gkrSC.lam0.costEq P (by includes)]
      simp)
  omega

end

end Recursion.NodeExtractor
