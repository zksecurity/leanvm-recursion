/-
  Recursion.NodeExtractor.RingCost

  The price of the verifier's public-input phase for two digests and of its ring switching,
  compiled.
-/

module

public import Recursion.NodeExtractor.RingC
public import Recursion.NodeExtractor.KeccakCost
public import LeanVM.Cost.Bounds.Guest.Log

/-!
# The price of the public input for two digests and of ring switching

* a digest's limbs (`pubLimbsDC_cost`), the public-input phase for two digests at a memory of at
  most `64` variables (`publicPhasePrice`, `publicPhaseSC_cost`);
* a value through the drawn map (`phiMapDC_cost`), the map's Frobenius coefficients
  (`ringCoefficientsDC_cost`), ring switching of at most `64` slices (`ringSwitchPrice`,
  `ringSwitchSC_cost`).
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Cost.Library LeanVM.Parameters
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable (P : MachineProgram)

/-! ## The public input for two digests -/

theorem pubLimbsDC_cost (hP : Includes P pubLimbsDC.costDeps) (digest : Digest) (r : E) :
    machineCost P pubLimbsDC.costIdx [encodeValue digest, encodeValue r] ≤ 7000 := by
  rw [pubLimbsDC.costEq P hP]
  have := multilinearEvalC_cost P (by includes) [ofK (K.ofLane digest[0]), ofK (K.ofLane digest[2])]
    [r]
  have := multilinearEvalC_cost P (by includes) [ofK (K.ofLane digest[1]), ofK (K.ofLane digest[3])]
    [r]
  have := multilinearEvalC_cost P (by includes) [ofK 0, ofK 0] [r]
  simp only [List.length_cons, List.length_nil] at *
  omega

/-- **The public-input phase for two digests.** -/
def publicPhasePrice : ℕ := sampleSPrice + 20000

theorem publicPhaseSC_cost (hP : Includes P publicPhaseSC.costDeps) (mv : ℕ) (hmv : mv ≤ 64)
    (publicInput second : Digest) (s : VerifierProgramState) {L : ℕ} (h : Inv L s) :
    machineCost P publicPhaseSC.costIdx [encodeValue mv, encodeValue publicInput,
      encodeValue second, encodeValue s] ≤ publicPhasePrice := by
  rw [publicPhaseSC.costEq P hP, limbs_of_lt (by omega : mv < 2 ^ 64)]
  unfold publicPhasePrice
  split
  · have c1 := sampleSC_cost P (by includes) s h.1
    rcases h1 : sampleS s with ⟨r, s1⟩
    simp only
    have c2 := replicate_cost P (by includes) (0 : E) (mv - 1) (by omega)
    have c3 := replicate_cost P (by includes) (0 : E) (mv - 2) (by omega)
    have c4 := pubLimbsDC_cost P (by includes) publicInput r
    have c5 := pubLimbsDC_cost P (by includes) second r
    have z := fun (pt : List E) (l : List E) ↦ listZipWith_le P (by includes)
      (fun column value ↦ (⟨column, pt, value⟩ : ColumnClaim))
      (.closure publicPhaseSC.lam0.costIdx [encodeValue pt])
      (fun a b ↦ RunsApp.of_spec (publicPhaseSC.lam0.costSpec P (by includes) pt a b)) 10 [0, 1, 2] l
      (fun a _ b _ ↦ by
        rw [appCost_fn]
        simp only [List.cons_append, List.nil_append]
        rw [publicPhaseSC.lam0.costEq P (by includes)]
        simp)
    have z1 := z (r :: List.replicate (mv - 1) 0) (pubLimbsD publicInput r)
    have z2 := z (r :: 1 :: List.replicate (mv - 2) 0) (pubLimbsD second r)
    have a := append_cost P (by includes)
      (List.zipWith (fun column value ↦ (⟨column, r :: List.replicate (mv - 1) 0, value⟩ :
        ColumnClaim)) [0, 1, 2] (pubLimbsD publicInput r))
      (List.zipWith (fun column value ↦ (⟨column, r :: 1 :: List.replicate (mv - 2) 0, value⟩ :
        ColumnClaim)) [0, 1, 2] (pubLimbsD second r))
    have hm : ∀ l : List E, min [0, 1, 2].length l.length ≤ 3 := fun l ↦ min_le_left _ _
    have := hm (pubLimbsD publicInput r)
    have := hm (pubLimbsD second r)
    have hz : (List.zipWith (fun column value ↦ (⟨column, r :: List.replicate (mv - 1) 0, value⟩ :
        ColumnClaim)) [0, 1, 2] (pubLimbsD publicInput r)).length ≤ 3 := by
      rw [List.length_zipWith]; exact min_le_left _ _
    simp only [List.length_cons, List.length_nil] at *
    omega
  · omega

/-! ## Ring switching -/

theorem phiMapDC_cost (hP : Includes P phiMapDC.costDeps) (value : E) (challenges : List E) :
    machineCost P phiMapDC.costIdx [encodeValue value, encodeValue challenges] ≤ 130000 := by
  rw [phiMapDC.costEq P hP]
  have z := listZipWith_le P (by includes) (fun a b ↦ (a, b))
    (.closure inducedWeightDC.lam2.costIdx [])
    (fun a b ↦ RunsApp.of_spec (inducedWeightDC.lam2.costSpec P (by includes) a b)) 5 challenges
    [32, 16, 8, 4, 2, 1] (fun a _ b _ ↦ by
      rw [appCost_fn, List.nil_append, inducedWeightDC.lam2.costEq P (by includes)]
      simp)
  have hz : min challenges.length [32, 16, 8, 4, 2, 1].length ≤ 6 := min_le_right _ _
  have f := listFoldl_le P (by includes) _ (.closure phiMapDC.lam0.costIdx [])
    (fun a b ↦ RunsApp.of_spec (phiMapDC.lam0.costSpec P (by includes) a b)) 20400 (fun _ ↦ True)
    (challenges.zip [32, 16, 8, 4, 2, 1]) value trivial (fun acc _ x hx ↦ ⟨trivial, by
      rw [appCost_fn, List.nil_append, phiMapDC.lam0.costEq P (by includes)]
      obtain ⟨c, sh⟩ := x
      have hs : sh ∈ [32, 16, 8, 4, 2, 1] := (List.of_mem_zip hx).2
      have hs' : sh ≤ 32 := by simp at hs; omega
      have hp : 2 ^ sh < 2 ^ 33 := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have := Guest.powSqE_cost_lt P (by includes) acc (2 ^ sh) 33 (by norm_num) (by norm_num) hp
      have h2 : 1 <<< sh < 2 ^ 64 := by
        rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      simp only [List.length_nil]
      rw [limbs_of_lt h2, limbs_of_lt (by omega : sh < 2 ^ 64), max_self]
      omega⟩)
  have hl : (challenges.zip [32, 16, 8, 4, 2, 1]).length ≤ 6 := by
    rw [List.length_zip]; exact min_le_right _ _
  have : (20400 + 11) * (challenges.zip [32, 16, 8, 4, 2, 1]).length ≤ 20411 * 6 :=
    Nat.mul_le_mul_left _ hl
  have : (5 + 19) * min challenges.length [32, 16, 8, 4, 2, 1].length ≤ 24 * 6 :=
    Nat.mul_le_mul_left _ hz
  omega

theorem ringCoefficientsDC_cost (hP : Includes P ringCoefficientsDC.costDeps) (challenges : List E) :
    machineCost P ringCoefficientsDC.costIdx [encodeValue challenges] ≤ 7800000 := by
  rw [ringCoefficientsDC.costEq P hP]
  have r1 := rangeLoop_cost P (by includes) 64 [] (by norm_num)
  have m := map_cost P (by includes) _ (.closure ringCoefficientsDC.lam0.costIdx
      [encodeValue challenges])
    (fun k ↦ RunsApp.of_spec (ringCoefficientsDC.lam0.costSpec P (by includes) challenges k)) 120000
    (List.range 64) (fun k hk ↦ by
      have hk := List.mem_range.1 hk
      rw [appCost_fn]
      simp only [List.cons_append, List.nil_append]
      rw [ringCoefficientsDC.lam0.costEq P (by includes)]
      have z := listZipWith_le P (by includes) (fun a b ↦ (a, b))
        (.closure inducedWeightDC.lam2.costIdx [])
        (fun a b ↦ RunsApp.of_spec (inducedWeightDC.lam2.costSpec P (by includes) a b)) 5 challenges
        [32, 16, 8, 4, 2, 1] (fun a _ b _ ↦ by
          rw [appCost_fn, List.nil_append, inducedWeightDC.lam2.costEq P (by includes)]
          simp)
      have hz : min challenges.length [32, 16, 8, 4, 2, 1].length ≤ 6 := min_le_right _ _
      have hl : (challenges.zip [32, 16, 8, 4, 2, 1]).length ≤ 6 := by
        rw [List.length_zip]; exact min_le_right _ _
      have hmem : ∀ x ∈ challenges.zip [32, 16, 8, 4, 2, 1], 1 ≤ x.2 ∧ x.2 ≤ 32 := fun x hx ↦ by
        have hs : x.2 ∈ [32, 16, 8, 4, 2, 1] := (List.of_mem_zip hx).2
        simp at hs; omega
      have f := filter_cost P (by includes) _ (.closure ringCoefficientsDC.lam0.lam1.costIdx
          [encodeValue k])
        (fun x ↦ RunsApp.of_spec (ringCoefficientsDC.lam0.lam1.costSpec P (by includes) k x)) 15
        (challenges.zip [32, 16, 8, 4, 2, 1]) (fun x hx ↦ by
          rw [appCost_fn]
          simp only [List.cons_append, List.nil_append]
          rw [ringCoefficientsDC.lam0.lam1.costEq P (by includes)]
          obtain ⟨c, sh⟩ := x
          have := hmem _ hx
          simp only at this ⊢
          rw [limbs_of_lt (by omega : k < 2 ^ 64), limbs_of_lt (by omega : sh < 2 ^ 64),
            limbs_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega : k < 2 ^ 64)),
            limbs_of_lt (by omega : k / sh % 2 < 2 ^ 64)]
          simp)
      set fl := (challenges.zip [32, 16, 8, 4, 2, 1]).filter
        fun x ↦ Prod.casesOn x fun _ snd ↦ decide (k / snd % 2 = 1)
      have hfl : fl.length ≤ 6 := le_trans (List.length_filter_le _ _) hl
      have hflm : ∀ x ∈ fl, 1 ≤ x.2 ∧ x.2 ≤ 32 := fun x hx ↦ hmem x (List.mem_of_mem_filter hx)
      have g := listFoldl_le P (by includes) _ (.closure ringCoefficientsDC.lam0.lam0.costIdx
          [encodeValue k])
        (fun a b ↦ RunsApp.of_spec (ringCoefficientsDC.lam0.lam0.costSpec P (by includes) k a b))
        19800 (fun _ ↦ True) fl 1 trivial (fun acc _ x hx ↦ ⟨trivial, by
          rw [appCost_fn]
          simp only [List.cons_append, List.nil_append]
          rw [ringCoefficientsDC.lam0.lam0.costEq P (by includes)]
          obtain ⟨c, sh⟩ := x
          have hs := hflm _ hx
          simp only at hs ⊢
          have hm : k % sh < 32 := lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hs.2 |>.trans_le le_rfl
            |> fun h ↦ by omega
          have hp : 2 ^ (k % sh) < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) hm
          have := Guest.powSqE_cost_lt P (by includes) c (2 ^ (k % sh)) 32 (by norm_num)
            (by norm_num) hp
          have h2 : 1 <<< (k % sh) < 2 ^ 64 := by
            rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
          rw [limbs_of_lt (by omega : k < 2 ^ 64), limbs_of_lt (by omega : sh < 2 ^ 64), limbs_of_lt h2,
            limbs_of_lt (by omega : k % sh < 2 ^ 64), max_self]
          simp only [List.length_cons, List.length_nil]
          omega⟩)
      have : (15 + 15) * (challenges.zip [32, 16, 8, 4, 2, 1]).length ≤ 30 * 6 :=
        Nat.mul_le_mul_left _ hl
      have : (19800 + 11) * fl.length ≤ 19811 * 6 := Nat.mul_le_mul_left _ hfl
      have : (5 + 19) * min challenges.length [32, 16, 8, 4, 2, 1].length ≤ 24 * 6 :=
        Nat.mul_le_mul_left _ hz
      simp only [List.length_cons, List.length_nil]
      omega)
  simp only [List.length_range] at m
  omega

/-- **Ring switching** of at most `64` slices. -/
def ringSwitchPrice : ℕ := (sampleSPrice + 30) * 6 + 17000000

theorem ringSwitchSC_cost (hP : Includes P ringSwitchSC.costDeps) (s : List E)
    (st : VerifierProgramState) {L : ℕ} (h : Inv L st) (hs : s.length ≤ 64) :
    machineCost P ringSwitchSC.costIdx [encodeValue s, encodeValue st] ≤ ringSwitchPrice := by
  rw [ringSwitchSC.costEq P hP]
  have c1 := sampleNS_cost P (by includes) 6 st (by norm_num) h.1
  rcases h1 : sampleNS 6 st with ⟨challenges, st1⟩
  simp only
  have c2 := ringCoefficientsDC_cost P (by includes) challenges
  have m := map_cost P (by includes) (fun x ↦ phiMapD x challenges)
    (.closure ringSwitchSC.lam0.costIdx [encodeValue challenges])
    (fun x ↦ RunsApp.of_spec (ringSwitchSC.lam0.costSpec P (by includes) challenges x)) 130010 s
    (fun x _ ↦ by
      rw [appCost_fn]
      simp only [List.cons_append, List.nil_append]
      rw [ringSwitchSC.lam0.costEq P (by includes)]
      have := phiMapDC_cost P (by includes) x challenges
      simp only [List.length_cons, List.length_nil]
      omega)
  have c3 := polyEvalC_cost P (by includes) (s.map fun x ↦ phiMapD x challenges) gen
  rw [List.length_map] at c3
  have : (130010 + 13) * s.length ≤ 130023 * 64 := Nat.mul_le_mul_left _ hs
  unfold ringSwitchPrice
  omega

end

end Recursion.NodeExtractor
