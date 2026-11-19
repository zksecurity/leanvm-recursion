/-
  Recursion.Count.WhirDecoder

  The WHIR levels' list decoder in the counting model is leanVM's compiled pruning, within its
  proved bound, and returns at most the level's Johnson list bound.
-/

module

public import Recursion.Count.WhirShapeDefs
public import Recursion.Count.Decoder
public import Recursion.Doom.WhirInv

/-!
# The WHIR levels' list decoder, priced

* `pruneUpTo_length_le_listHi`: at a checked certificate `c`, after any `U ≥ 1` lanes at most
  `c.listHi` prefixes survive the pruning at the level's threshold. The survivors' encodings are
  distinct interleaved codewords on `U` lanes close to the word's first `U` lanes
  (`length_pruneUpTo_le`, `evalTuple_mem_code`), so the Johnson bound of the certificate's code
  caps them (`card_iList_johnsonAgreement_le_floor`, `Params.Cert.listMax_le`), as leanVM's
  `pruneUpTo_length_le` does at level `0`.
* **`whirPrune_compiled`**: at a `WhirLevelOk` level, on `1 ≤ U ≤ 192` lanes of a word read in at
  most `64` steps a column with columns of at most `U` words, leanVM's compiled pruning
  (`pruneUpToPMC`, the compiled `pruneUpToWith pmSolver`) in any program holding it runs within
  `whirPrunePrice c U` (`pruneUpToPMC_cost`, each lane by `decoderLanePMC_cost` at `whirPrices`),
  and computes `Extraction.pruneUpTo` (`pruneUpToWith_eq`, the final root check redundant).
* `whirPrunePrice_mono`, `whirPrunePrice_le`: the price grows with the lanes, so a level's price
  on at most `192` lanes is within `whirPruneMax`.
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Cost.Library
open LeanVM.Cost.Bounds.Decoder LeanVM.Cost.Extractor LeanVM.Extraction LeanVM.Extraction.Fast
open CompPoly CompPoly.GuruswamiSudan LeanVM.Cost.Bounds.PMBasis LeanVM.Cost.Bounds.PMLane
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound Recursion.Doom

@[expose] public section

/-- **The Johnson list bound at a checked level**: after any `U ≥ 1` lanes at most `c.listHi`
prefixes survive. -/
theorem pruneUpTo_length_le_listHi {c : Params.Cert} (hok : c.OK) (W : ℕ → List K) {U : ℕ}
    (hU : 0 < U) : (Extraction.pruneUpTo c.κ c.R (certThr c) W U).length ≤ c.listHi := by
  classical
  set P := c.toCode hok with hP
  have hn64 : P.κ + P.R ≤ 64 := P.h64
  let O : Fin U → Fin P.n → K := fun u v ↦ Extraction.laneSymbol W u v
  let T := LeanVM.Protocol.Whir.iList (ReedSolomon.code
    (Extraction.LaneProofs.domainEmb P.n (Nat.pow_le_pow_right (by norm_num) hn64)) (P.D + 1))
    P.thr O
  have hT : ∀ cs : List (Array K), cs.length = U → (∀ u < U, (cs.getD u #[]).size = 2 ^ P.κ) →
      P.thr ≤ (Extraction.PruneProofs.commonCols P.κ P.R W cs U).length →
        Extraction.PruneProofs.evalTuple P.κ P.R U cs ∈ T := by
    intro cs _ _ hA
    rw [LeanVM.Protocol.Whir.mem_iList]
    refine ⟨fun u ↦ ?_, ?_⟩
    · rw [← P.two_pow_κ_eq]
      exact Extraction.PruneProofs.evalTuple_mem_code hn64 cs u
    · refine ⟨Finset.univ.filter fun v : Fin P.n ↦
          v.val ∈ Extraction.PruneProofs.commonCols P.κ P.R W cs U, ?_, ?_⟩
      · refine hA.trans (le_of_eq ?_)
        have hnd : (Extraction.PruneProofs.commonCols P.κ P.R W cs U).Nodup :=
          (List.nodup_range).filter _
        rw [← List.toFinset_card_of_nodup hnd]
        symm
        refine Finset.card_bij (fun v _ ↦ v.val) (fun v hv ↦ ?_)
          (fun a _ b _ h ↦ Fin.ext h) (fun b hb ↦ ?_)
        · simpa using (Finset.mem_filter.mp hv).2
        · have hb' := List.mem_toFinset.mp hb
          have hlt : b < P.n := by
            simp only [Extraction.PruneProofs.commonCols, List.mem_filter, List.mem_range] at hb'
            exact hb'.1
          exact ⟨⟨b, hlt⟩, by simpa using hb', rfl⟩
      · intro u v hv
        have hv' := (Finset.mem_filter.mp hv).2
        simp only [Extraction.PruneProofs.commonCols, List.mem_filter, List.mem_range,
          decide_eq_true_eq] at hv'
        exact (hv'.2 u u.isLt).symm
  calc _ ≤ T.card := by
        rw [← certThr_eq c hok]
        exact Extraction.PruneProofs.length_pruneUpTo_le (show P.κ ≤ 64 by omega) W hU T hT
    _ ≤ P.listMax := LeanVM.Protocol.Whir.card_iList_johnsonAgreement_le_floor _
        (by have := P.one_le_D; omega) (Nat.two_pow_pos _) P.hη O
    _ ≤ c.listHi := Params.Cert.listMax_le hok

/-- **leanVM's compiled pruning at a WHIR level**: in any program holding it, on `1 ≤ U ≤ 192`
lanes of a word read in at most `64` steps a column with columns of at most `U` words, within
`whirPrunePrice c U`, computing `Extraction.pruneUpTo`. -/
theorem whirPrune_compiled (P : MachineProgram) (hP : Includes P pruneUpToPMC.costDeps)
    {c : Params.Cert} (hc : WhirLevelOk c) {U : ℕ} (hU : 0 < U) (hU' : U ≤ 192)
    (W : ℕ → List K) (WVal : MachineValue)
    (hW : ∀ a, RunsApp P WVal [encodeValue a] (encodeValue (W a)))
    (hBW : ∀ v : ℕ, v < 2 ^ 64 → appCost P WVal [encodeValue v] ≤ 64)
    (hLw : ∀ v, (W v).length ≤ U) :
    machineCost P pruneUpToPMC.costIdx
        [encodeValue c.κ, encodeValue c.R, encodeValue (certThr c), WVal, encodeValue U] ≤
      whirPrunePrice c U ∧
    pruneUpToWith pmSolver c.κ c.R (certThr c) W U = Extraction.pruneUpTo c.κ c.R (certThr c) W U := by
  obtain ⟨hok, hsz, hI, hA1, hκR, hL1, -, -⟩ := hc
  have hsz' := hsz
  obtain ⟨-, hAn, -, -, hk1, -, -⟩ := hsz'
  have hcr := checkRedundant_of_le (show c.κ + c.R ≤ 64 by omega) hA1 hAn
  have hn : 2 ^ (c.κ + c.R) ≤ 2 ^ 28 := Nat.pow_le_pow_right (by norm_num) hκR
  set T := laneTable (2 ^ (c.κ + c.R)) W with hT
  have hSV := fun a b ↦ RunsApp.of_spec (us := [encodeValue T])
    (vs := [encodeValue a, encodeValue b])
    (fastStacksFastC.lam1.lam2.costSpec P (by includes_sub) T a b)
  have hLc : ∀ u, (laneEncodedDistinct c.κ c.R (certThr c) (tableSymbol T) u).length ≤
      whirLaneCands c := fun u ↦ by
    rw [laneEncodedDistinct_length]; exact laneListDistinct_length_le (by omega) hk1 _ u
  have hp : PMFFT.FFTPricesOK whirPrices := PMSolve.fftPricesOK_margin
  refine ⟨?_, by rw [pruneUpToWith_eq pmSolver hcr, pruneUpToDistinct_eq hcr, pruneUpToFast_eq]⟩
  exact pruneUpToPMC_cost P hP c.κ c.R (certThr c) U hcr (by omega) (by omega) (by omega) W WVal
    hW hBW hLw (G := decoderLaneBoundPM whirPrices c.κ c.R (certThr c) 13)
    (fun u _ ↦ decoderLanePMC_cost P (by includes_sub) hp c.κ c.R (certThr c) hI (tableSymbol T)
      (.closure fastStacksFastC.lam1.lam2.costIdx [encodeValue T]) hSV
      (fun a b ↦ by
        simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons,
          List.length_nil]
        rw [fastStacksFastC.lam1.lam2.costEq P (by includes_sub),
          (cost_const% tableSymbol costEq) P (by includes_sub)]) u hsz)
    hLc (Smax := c.listHi) (fun u _ ↦ by
      rcases Nat.eq_zero_or_pos u with rfl | hu
      · simpa [pruneUpToDistinct] using hL1
      · rw [pruneUpToDistinct_eq hcr, pruneUpToFast_eq]
        exact pruneUpTo_length_le_listHi hok W hu)

/-- The pruning's price grows with the lanes. -/
theorem whirPrunePrice_mono (c : Params.Cert) {U U' : ℕ} (h : U ≤ U') :
    whirPrunePrice c U ≤ whirPrunePrice c U' := by
  unfold whirPrunePrice pruneBound
  gcongr

/-- **A level's price on at most `192` lanes** is within `whirPruneMax`. -/
theorem whirPrunePrice_le {c : Params.Cert} (hc : WhirLevelOk c) {U : ℕ} (hU : U ≤ 192) :
    whirPrunePrice c U ≤ whirPruneMax :=
  (whirPrunePrice_mono c hU).trans hc.2.2.2.2.2.2.2

end
end Recursion.Steps
