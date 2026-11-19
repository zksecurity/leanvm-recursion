/-
  Recursion.Count.Doom.Walks

  The counted programs the doom walks, each paced from `gapMax`.
-/

module

public import Recursion.Count.Doom.Within
public import Recursion.Count.Verifier.WhirPace

/-!
# The doom's walks

Each program the doom walks is paced from `gapMax` (`Walk`), from its pacing
(`Recursion/Count/Verifier/*Pace.lean`) on the sizes the doom's walks have.
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash Recursion.Counted Recursion.CV

@[expose] public section

theorem lead_le {L : ℕ} (h : L ≤ 2 ^ 39) : L ≤ gapMax := h.trans (by rw [gapMax_eq]; norm_num)

theorem walk_readScalar : Walk CProgram.readScalar := Pays.readScalar.walk (Nat.zero_le _)

theorem walk_readScalars (n : ℕ) : Walk (CProgram.readScalars n) :=
  (Pays.readScalars n).walk (Nat.zero_le _)

theorem walk_sampleChallenge : Walk CProgram.sampleChallenge :=
  Pays.sampleChallenge.walk (Nat.zero_le _)

theorem walk_sampleChallenges (n : ℕ) : Walk (CProgram.sampleChallenges n) :=
  (Pays.sampleChallenges n).walk (Nat.zero_le _)

theorem walk_readCommitment (ht : ℕ) {w : ℕ} (hw : w ≤ 256) : Walk (CProgram.readCommitment ht w) :=
  (Pays.readCommitment ht w hw).walk (Nat.zero_le _)

theorem walk_grindProofOfWork (b : ℕ) : Walk (CProgram.grindProofOfWork b) :=
  (Pays.grindProofOfWork b).walk (lead_le (by norm_num))

theorem walk_require {n : ℕ} (P : Prop) [Decidable P] (h : n ≤ 2 ^ 39) :
    Walk (CProgram.require (priced n (decide P))) :=
  (Pays.require_le (x := priced n (decide P)) (L := n) le_rfl).walk (lead_le h)

theorem walk_liftOption {α : Type} (o : Option α) : Walk (CProgram.liftOption o) :=
  (Pays.liftOption o).walk (lead_le (by norm_num))

theorem walk_sumcheckRoundPolyC {count : ℕ} (hc : count ≤ 2 ^ 20) (claim : E) (eq : Option E) :
    Walk (sumcheckRoundPolyC count claim eq) :=
  (pays_sumcheckRoundPolyC hc claim eq).walk (lead_le (by omega))

theorem walk_sumcheckC {count : ℕ} (hc : count ≤ 2 ^ 20) (claim : E) (eqs : List (Option E)) :
    Walk (sumcheckC claim count eqs) :=
  (pays_sumcheckC hc claim eqs).walk (lead_le (by omega))

theorem walk_gkrStepC {step : ℕ} (h1 : 1 ≤ step) (h2 : step ≤ 2) {s : GkrState}
    (hv : s.values.length ≤ 3) (hp : s.point.length ≤ 64) : Walk (gkrStepC step s) :=
  (pays_gkrStepC h1 h2 s hv hp).walk (Nat.zero_le _)

theorem walk_gkrLayersC {n : ℕ} {s : GkrState} (hv : s.values.length ≤ 3)
    (hp : s.point.length + n ≤ 64) : Walk (gkrLayersC n s) :=
  (pays_gkrLayersC n s hv hp).walk (lead_le (by norm_num))

theorem walk_verifyGkrGrandProductsC {depth : ℕ} (hd : depth ≤ 64) :
    Walk (verifyGkrGrandProductsC depth) :=
  (pays_verifyGkrGrandProductsC hd).walk (Nat.zero_le _)

theorem walk_abProgC : Walk abProgC := pays_abProgC.walk (Nat.zero_le _)

theorem walk_queryFragC {depth t : ℕ} (hd : 1 ≤ depth) (ht : t ≤ 256) (i : ℕ) :
    Walk (queryFragC depth t i) :=
  (pays_queryFragC hd ht i).walk (lead_le (by norm_num))

theorem walk_foldRoundsTC {n : ℕ} {s : WhirStateT} {lf : List E} (hq : s.quad.length ≤ 5)
    (hf : s.folds.length + n ≤ 64) (hl : lf.length + n ≤ 64) : Walk (foldRoundsTC n s lf) :=
  (pays_foldRoundsTC n s lf hq hf hl).walk (Nat.zero_le _)

theorem walk_tailRoundsTC (n : ℕ) (t : E) {q : List E} (hq : q.length ≤ 5) :
    Walk (tailRoundsTC n t q) :=
  (pays_tailRoundsTC n t q hq).walk (Nat.zero_le _)

theorem walk_keccakPackRoundsC (point : List E) (value scale : E) :
    Walk (keccakPackRoundsC point value scale) :=
  (pays_keccakPackRoundsC point value scale).walk (lead_le (by norm_num))

theorem walk_verifyKeccakLayerC (logSteps step : ℕ) {claim : KeccakClaim} (hc : KClaimOK claim) :
    Walk (verifyKeccakLayerC logSteps step claim) :=
  (pays_verifyKeccakLayerC logSteps step hc).walk (Nat.zero_le _)

theorem walk_keccakLayersC (logSteps : ℕ) (steps : List ℕ) {claim : KeccakClaim}
    (hc : KClaimOK claim) : Walk (keccakLayersC logSteps steps claim) :=
  (pays_keccakLayersC logSteps steps claim hc).walk (Nat.zero_le _)

theorem walk_keccakOpenC (logSteps : ℕ) {claim : KeccakClaim} (hc : KClaimOK claim) (first : ℕ)
    {count : ℕ} (hcount : count ≤ 2) (value : E) :
    Walk (keccakOpenC logSteps claim first count value) :=
  (pays_keccakOpenC logSteps hc first hcount value).walk (lead_le (by norm_num))

theorem walk_verifyKeccakC (logSteps : ℕ) {inst output : List E} (hi : inst.length ≤ 36)
    (ho : output.length ≤ 25) : Walk (verifyKeccakC logSteps inst output) :=
  (pays_verifyKeccakC logSteps hi ho).walk (Nat.zero_le _)

theorem walk_keccakPhaseClaimsC (layout : Layout) {claims : List ColumnClaim}
    (hl : claims.length ≤ 208) (hp : ∀ c ∈ claims, c.point.length ≤ 36) :
    Walk (keccakPhaseClaimsC layout claims) :=
  (pays_keccakPhaseClaimsC layout hl hp).walk (lead_le (by norm_num))

theorem walk_ringSwitchDC {sv : List E} (hs : sv.length ≤ 64) : Walk (ringSwitchDC sv) :=
  (pays_ringSwitchDC hs).walk (Nat.zero_le _)

theorem walk_publicInputPhaseC {layout : Layout} (hl : LayoutShape layout) (pi : Digest) :
    Walk (publicInputPhaseC layout pi) :=
  (pays_publicInputPhaseC hl pi).walk (Nat.zero_le _)

theorem walk_commitStackC (logN logInvRate : ℕ) : Walk (commitStackC logN logInvRate) :=
  (pays_commitStackC logN logInvRate).walk (lead_le (by norm_num))

theorem walk_readAnnouncedSizesC {bytecode : List K} (hb : bytecode.length ≤ 2 ^ 35) :
    Walk (readAnnouncedSizesC bytecode) :=
  (pays_readAnnouncedSizesC hb).walk (Nat.zero_le _)

theorem walk_verifyExecutionClaimsC {bytecode : List K} (hb : bytecode.length ≤ 2 ^ 35)
    (pi : Digest) : Walk (verifyExecutionClaimsC bytecode pi) :=
  (pays_verifyExecutionClaimsC hb pi).walk (lead_le (by unfold verifierLead; norm_num))

theorem walk_busTable {layout : Layout} (hl : LayoutShape layout) :
    Walk ((verifyBusBalanceC layout).bind (tablePhaseClaimsC layout)) :=
  (Pays.bind0 (D₁ := 0) (D₂ := 0) (pays_verifyBusBalanceC hl) fun _ hb ↦
    pays_tablePhaseClaimsC hl hb).walk (lead_le (by norm_num))

theorem walk_tableTermsClaimsC (cP fP point : List E) (hp : point.length ≤ 36)
    (rows : List (Table × ℕ × List Form × E)) (hrows : ∀ r ∈ rows, RowOK r)
    (hcur : (rows.map (·.1.nConstraints)).sum ≤ 12) (hcl : (rows.map (·.1.width)).sum ≤ 200) :
    Walk (tableTermsClaimsC cP fP point rows 0 0 []) :=
  (pays_tableTermsClaimsC cP fP point hp rows 0 0 [] hrows (by omega) (by simpa using hcl)
    (by simp)).walk (Nat.zero_le _)

theorem walk_tableSumcheckClaimsC {heights : List ℕ} {busForms : List (List Form)}
    (hh : ∀ h ∈ heights, h ≤ 30) (hhl : heights.length = 6) (hf : formsSize busForms ≤ 3082)
    (hrl : ∀ row ∈ busForms, row.length = 3) (cP fP : List E) {eqPoint : List E}
    (he : eqPoint.length ≤ 36) (target : E) :
    Walk (tableSumcheckClaimsC heights busForms cP fP eqPoint target) :=
  (pays_tableSumcheckClaimsC hh hhl hf hrl cP fP he target).walk (lead_le (by norm_num))

theorem bytecodeWords_le (prog : LeanIsaProgram) : (bytecodeWords prog).length ≤ 2 ^ 35 := by
  have h : (bytecodeWords prog).length = 16 * 2 ^ prog.logSize := by simp [bytecodeWords]; omega
  have := prog.logSize_le
  have : 2 ^ prog.logSize ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) this
  omega

/-- **The verifier's layout of a program's sizes has the verifier's shape.** -/
theorem verifierLayout_shape {prog : LeanIsaProgram} {s : LeanVM.Protocol.LeanIsa.Sizes}
    (hb : LayoutBounds (EndToEnd.Front.verifierLayout prog s)) :
    LayoutShape (EndToEnd.Front.verifierLayout prog s) := by
  refine ⟨hb.logMemory_le, hb.logBytecode_le, bytecodeWords_le prog, hb.heights_length,
    hb.heights_le, ⟨EndToEnd.Front.tableRows s, by simp [EndToEnd.Front.tableRows], rfl⟩, ?_⟩
  exact placementsOf_vc (columnKappas_le hb.logMemory_le hb.logBytecode_le hb.heights_le)

/-- **The bus result the doom reads off a witness** has the bus phase's forms. -/
theorem busResult_shape {layout : Layout} (hl : LayoutShape layout)
    (w : EndToEnd.Front.BusWit) : formsSize (w.result layout).forms ≤ 3082 ∧
      (∀ row ∈ (w.result layout).forms, row.length = 3) ∧ (w.result layout).point = w.point := by
  have hpush := hl.push_size
  have hpull := hl.pull_size
  have hcount := hl.count_size
  unfold EndToEnd.Front.BusWit.result EndToEnd.Front.refBusResult
  dsimp only
  refine ⟨?_, ?_, rfl⟩
  · refine (formsSize_accumulateSide _ _ _ _ _ _ _ _ _).trans ?_
    refine le_trans (Nat.add_le_add_right (formsSize_accumulateSide _ _ _ _ _ _ _ _ _) _) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
      (formsSize_accumulateSide _ _ _ _ _ _ _ _ _) _) _) ?_
    rw [formsSize_forms0]
    omega
  · refine rows_accumulateSide _ _ _ _ _ _ _ _ _ ?_
    refine rows_accumulateSide _ _ _ _ _ _ _ _ _ ?_
    refine rows_accumulateSide _ _ _ _ _ _ _ _ _ ?_
    simp

theorem walk_tick {α : Type} {n : ℕ} {p : CProgram α} {L D : ℕ} {Q : α → Prop} (hp : Pays L D p Q)
    (h : n + L ≤ 2 ^ 39) : Walk (CProgram.tick n p) :=
  (Pays.tick hp le_rfl).walk (lead_le h)

end
end Recursion.Steps
