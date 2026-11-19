/-
  Recursion.Count.Verifier.Sumcheck

  The counted sumcheck rounds, GKR walk and query groups erase to leanVM's.
-/

module

public import RecursionStatement.Count.Verifier.Sumcheck
public import Recursion.Count.Program

/-!
# Sumcheck and GKR: erasures
-/

namespace Recursion.CV

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile Recursion.Counted
open Recursion.CProgram

@[expose] public section

@[simp] theorem erase_sumcheckRoundPolyC (count : ℕ) (claim : E) (eq : Option E) :
    (sumcheckRoundPolyC count claim eq).erase = sumcheckRoundPoly count claim eq := by
  cases eq <;>
    simp only [sumcheckRoundPolyC, sumcheckRoundPoly, bind_eq, pure_eq, erase_bind,
      erase_readScalar, erase_readScalars, erase_lift, erase_ret, priced_val] <;> rfl

@[simp] theorem erase_sumcheckC (claim : E) (count : ℕ) :
    ∀ eqs, (sumcheckC claim count eqs).erase = sumcheck claim count eqs
  | [] => rfl
  | e :: es => by
    simp only [sumcheckC, sumcheck, bind_eq, pure_eq, erase_bind, erase_sumcheckRoundPolyC,
      erase_sampleChallenge, erase_lift, erase_ret, polyEvalC, priced_val]
    congr 1; funext m; congr 1; funext c
    show (VerifierProgram.bind ((sumcheckC (polyEval m c) count es).erase) _) = _
    rw [erase_sumcheckC (polyEval m c) count es]
    rfl

@[simp] theorem erase_gkrStepC (step : ℕ) (s : GkrState) :
    (gkrStepC step s).erase = gkrStep step s := by
  simp only [gkrStepC, gkrStep, bind_eq, erase_bind, erase_sampleChallenge, erase_lift,
    priced_val, erase_readScalars]
  congr 1; funext c
  show VerifierProgram.bind ((sumcheckC _ _ _).erase) _ = _
  rw [erase_sumcheckC]
  congr 1; funext r
  rcases r with ⟨x, claim⟩
  simp only [erase_require_priced, erase_sampleChallenges]
  rfl

@[simp] theorem erase_gkrLayersC : ∀ (n : ℕ) (s : GkrState),
    (gkrLayersC n s).erase = gkrLayers n s
  | 0, _ => rfl
  | 1, s => by
    simp only [gkrLayersC, gkrLayers, bind_eq, erase_bind, erase_gkrStepC]
    rfl
  | n + 2, s => by
    simp only [gkrLayersC, gkrLayers, erase_tick]
    split
    · simp only [bind_eq, erase_bind, erase_gkrStepC]
      congr 1; funext s'; exact erase_gkrLayersC (n + 1) s'
    · simp only [bind_eq, erase_bind, erase_gkrStepC]
      congr 1; funext s'; exact erase_gkrLayersC n s'

@[simp] theorem erase_verifyGkrGrandProductsC (depth : ℕ) :
    (verifyGkrGrandProductsC depth).erase = verifyGkrGrandProducts depth := by
  simp only [verifyGkrGrandProductsC, verifyGkrGrandProducts, bind_eq, pure_eq, erase_bind,
    erase_readScalar, erase_gkrLayersC, erase_ret]
  rfl

@[simp] theorem erase_abProgC :
    abProgC.erase = LeanVM.Protocol.EndToEnd.Front.abProg := by
  simp only [abProgC, LeanVM.Protocol.EndToEnd.Front.abProg, bind_eq, pure_eq, erase_bind,
    erase_sampleChallenges, erase_sampleChallenge, erase_ret]

@[simp] theorem erase_sampleQueriesAuxC (depth : ℕ) :
    ∀ fuel remaining, (sampleQueriesAuxC depth fuel remaining).erase =
      sampleQueriesAux depth fuel remaining
  | 0, _ => rfl
  | fuel + 1, remaining => by
    simp only [sampleQueriesAuxC, sampleQueriesAux, erase_tick]
    split
    · rfl
    · simp only [bind_eq, erase_bind, erase_sampleChallenge, erase_lift, priced_val]
      congr 1; funext e
      show VerifierProgram.bind ((sampleQueriesAuxC depth fuel _).erase) _ = _
      rw [erase_sampleQueriesAuxC depth fuel]
      rfl

@[simp] theorem erase_sampleQueriesC (depth count : ℕ) :
    (sampleQueriesC depth count).erase = sampleQueries depth count :=
  erase_sampleQueriesAuxC depth count count

@[simp] theorem erase_queryFragC (depth t i : ℕ) :
    (queryFragC depth t i).erase = LeanVM.Protocol.Whir.Sound.queryFrag depth t i := by
  simp only [queryFragC, LeanVM.Protocol.Whir.Sound.queryFrag, bind_eq, pure_eq, erase_bind,
    erase_sampleQueriesC, erase_sampleChallenge, erase_queryOpenings, erase_ret]
  rfl

instance (count : ℕ) (claim : E) (eq : Option E) :
    Erases (sumcheckRoundPolyC count claim eq) (sumcheckRoundPoly count claim eq) :=
  ⟨erase_sumcheckRoundPolyC count claim eq⟩
instance (claim : E) (count : ℕ) (eqs : List (Option E)) :
    Erases (sumcheckC claim count eqs) (sumcheck claim count eqs) := ⟨erase_sumcheckC claim count eqs⟩
instance (step : ℕ) (s : GkrState) : Erases (gkrStepC step s) (gkrStep step s) :=
  ⟨erase_gkrStepC step s⟩
instance (n : ℕ) (s : GkrState) : Erases (gkrLayersC n s) (gkrLayers n s) := ⟨erase_gkrLayersC n s⟩
instance (depth : ℕ) : Erases (verifyGkrGrandProductsC depth) (verifyGkrGrandProducts depth) :=
  ⟨erase_verifyGkrGrandProductsC depth⟩
instance : Erases abProgC LeanVM.Protocol.EndToEnd.Front.abProg := ⟨erase_abProgC⟩
instance (depth t i : ℕ) : Erases (queryFragC depth t i) (LeanVM.Protocol.Whir.Sound.queryFrag depth t i) :=
  ⟨erase_queryFragC depth t i⟩

/-! ## Pacing -/

/-- **A round polynomial**: its derived coefficient after the reads, `count + 3` steps at most,
paid by the reads or led. -/
theorem pays_sumcheckRoundPolyC {count : ℕ} (hc : count ≤ 2 ^ 20) (claim : E) (eq : Option E) :
    Pays (count + 3) 0 (sumcheckRoundPolyC count claim eq) fun l ↦ l.length ≤ count + 2 := by
  cases eq with
  | none =>
    refine (Pays.read (L := count + 2) (D := 0) (fun x ↦ ?_) (by parith)).weaken
      (Nat.zero_le _) (Nat.zero_le _) fun _ h ↦ h
    refine (Pays.bind ((Pays.readScalars (count - 2)).frame (count + 2)) (fun tail ht ↦
      Pays.bind0 (Pays.lift_le (L := count + 2) (by simp only [priced_steps]; omega))
        (fun v _ ↦ Pays.ret ?_)) (Nat.le_add_left _ _)).weaken (by omega) (Nat.zero_le _)
      fun _ h ↦ h
    simp only [List.length_cons]; omega
  | some r =>
    refine (Pays.bind ((Pays.readScalars (count - 1)).frame (count + 3)) (fun tail ht ↦
      Pays.bind0 (Pays.lift_le (L := count + 3) (by simp only [priced_steps]; omega))
        (fun v _ ↦ Pays.ret ?_)) (Nat.le_add_left _ _)).weaken (by omega) (Nat.zero_le _)
      fun _ h ↦ h
    simp only [List.length_cons]; omega

/-- **A sumcheck**: per round its polynomial, its challenge and the next claim. -/
theorem pays_sumcheckC {count : ℕ} (hc : count ≤ 2 ^ 20) :
    ∀ (claim : E) (eqs : List (Option E)), Pays (count + 3) 0 (sumcheckC claim count eqs)
      fun r ↦ r.1.length = eqs.length
  | _, [] => (Pays.ret (Q := fun r ↦ r.1.length = 0) rfl).weaken (Nat.zero_le _) le_rfl
    fun _ h ↦ h
  | claim, e :: es => by
    intro c
    rw [sumcheckC]
    simp only [bind_eq]
    refine Paced.bind (pays_sumcheckRoundPolyC hc claim e c) fun m d ⟨hm, hd⟩ ↦ ?_
    simp only [sampleChallenge, sample_bind, ret_bind, paced_sample, polyEvalC, lift_bind,
      paced_tick, priced_steps, priced_val]
    intro ch
    refine ⟨by parith, Paced.bind ((pays_sumcheckC hc _ es).at_
      (c := d + gapMax - (2 * m.length + 1)) (by parith))
      fun r d' ⟨hr, hd'⟩ ↦ ?_⟩
    obtain ⟨pt, fin⟩ := r
    simp only [paced_ret, pure_eq, List.length_cons]
    refine ⟨by simp only at hr; omega, ?_⟩
    parith

/-- **A GKR step** on a state of at most three values at a point of at most `64` coordinates. -/
theorem pays_gkrStepC {step : ℕ} (h1 : 1 ≤ step) (h2 : step ≤ 2) (s : GkrState)
    (hv : s.values.length ≤ 3) (hp : s.point.length ≤ 64) :
    Pays 0 1 (gkrStepC step s) fun s' ↦ s'.values.length = 3 ∧
      s'.point.length = step + s.point.length := by
  have hs : 2 ^ step ≤ 4 := (Nat.pow_le_pow_right (by omega) h2).trans (by norm_num)
  have hs1 : 2 ≤ 2 ^ step := (Nat.pow_le_pow_right (by omega) h1).trans' (by norm_num)
  intro c
  rw [gkrStepC]
  cexec
  intro comb
  refine ⟨by parith, Paced.bind ((pays_sumcheckC (count := 2 ^ step + 1)
    (by omega) _ _).at_ (by parith)) fun r d ⟨hr, hd⟩ ↦ ?_⟩
  obtain ⟨x, claim⟩ := r
  simp only [List.length_map] at hr
  cexec
  refine Paced.bind ((Pays.readScalars_pos (n := 2 ^ step) (by omega)).at_ (Nat.zero_le _))
    fun c0 d0 ⟨h0, hd0⟩ ↦ ?_
  refine Paced.bind ((Pays.readScalars_pos (n := 2 ^ step) (by omega)).at_ (Nat.zero_le _))
    fun c1 d1 ⟨h1', hd1⟩ ↦ ?_
  refine Paced.bind ((Pays.readScalars_pos (n := 2 ^ step) (by omega)).at_ (Nat.zero_le _))
    fun c2 d2 ⟨h2', hd2⟩ ↦ ?_
  refine Paced.bind ((Pays.require_le (L := 3 * 4 + 12) (by simp only [priced_steps]; omega)).at_
    (by parith)) fun _ d3 ⟨_, hd3⟩ ↦ ?_
  refine Paced.bind ((Pays.sampleChallenges_pos (n := step) h1).at_ (Nat.zero_le _))
    fun y d4 ⟨hy, hd4⟩ ↦ ?_
  cexec
  refine ⟨by parith, ⟨by simp, by simp only [List.length_append, hy, hr]⟩, ?_⟩
  parith

/-- **The GKR layers** from a state of at most three values, the point staying within `64`
coordinates. -/
theorem pays_gkrLayersC : ∀ (n : ℕ) (s : GkrState), s.values.length ≤ 3 →
    s.point.length + n ≤ 64 → Pays 1 0 (gkrLayersC n s) fun s' ↦ s'.values.length ≤ 3 ∧
      s'.point.length ≤ s.point.length + n
  | 0, s, hv, _ => (Pays.ret (Q := fun s' ↦ s'.values.length ≤ 3 ∧
      s'.point.length ≤ s.point.length + 0) ⟨hv, by omega⟩).weaken (Nat.zero_le _) le_rfl
      fun _ h ↦ h
  | 1, s, hv, hp => by
    rw [gkrLayersC]
    refine (Pays.bind (pays_gkrStepC (step := 1) le_rfl (by omega) s hv (by omega))
      (fun s' hs' ↦ (pays_gkrLayersC 0 s' (by omega) (by omega)).weaken le_rfl le_rfl
        fun _ h ↦ ⟨h.1, by omega⟩) le_rfl).weaken (Nat.zero_le _) (Nat.zero_le _) fun _ h ↦ h
  | n + 2, s, hv, hp => by
    rw [gkrLayersC]
    refine Pays.tick (L := 0) ?_ (by omega)
    split
    · exact (Pays.bind (pays_gkrStepC (step := 1) le_rfl (by omega) s hv (by omega))
        (fun s' hs' ↦ (pays_gkrLayersC (n + 1) s' (by omega) (by omega)).weaken le_rfl le_rfl
          fun _ h ↦ ⟨h.1, by omega⟩) le_rfl).weaken le_rfl (Nat.zero_le _) fun _ h ↦ h
    · exact (Pays.bind (pays_gkrStepC (step := 2) (by omega) le_rfl s hv (by omega))
        (fun s' hs' ↦ (pays_gkrLayersC n s' (by omega) (by omega)).weaken le_rfl le_rfl
          fun _ h ↦ ⟨h.1, by omega⟩) le_rfl).weaken le_rfl (Nat.zero_le _) fun _ h ↦ h

/-- **The grand products** of a GKR of depth at most `64`. -/
theorem pays_verifyGkrGrandProductsC {depth : ℕ} (hd : depth ≤ 64) :
    Pays 0 0 (verifyGkrGrandProductsC depth) fun r ↦ r.2.1.length ≤ depth ∧ r.2.2.length ≤ 3 := by
  rw [verifyGkrGrandProductsC]
  refine (Pays.bind0 Pays.readScalar fun _ _ ↦ Pays.bind Pays.readScalar (fun _ _ ↦
    Pays.bind0 (pays_gkrLayersC depth _ (by simp) (by simp; omega)) fun s hs ↦
      Pays.ret (Q := fun r : E × List E × List E ↦ r.2.1.length ≤ depth ∧ r.2.2.length ≤ 3)
        ⟨by simpa using hs.2, hs.1⟩) (by parith)).weaken le_rfl (Nat.zero_le _)
    fun _ h ↦ h

theorem pays_abProgC : Pays 0 0 abProgC fun r ↦ r.1.length = 4 := by
  rw [abProgC]
  exact (Pays.bind0 (Pays.sampleChallenges 4) fun as has ↦ Pays.bind0 Pays.sampleChallenge
    fun _ _ ↦ Pays.ret (Q := fun r : List E × E ↦ r.1.length = 4) has).weaken le_rfl
    (Nat.zero_le _) fun _ h ↦ h

/-- **The query positions**: per challenge its bits split, at most `192` positions appended. -/
theorem pays_sampleQueriesAuxC {depth : ℕ} (hd : 1 ≤ depth) :
    ∀ fuel remaining, Pays 1 0 (sampleQueriesAuxC depth fuel remaining)
      fun qs ↦ qs.length ≤ remaining
  | 0, r => (Pays.ret (Q := fun qs : List ℕ ↦ qs.length ≤ r) (by simp)).weaken (Nat.zero_le _)
      le_rfl fun _ h ↦ h
  | fuel + 1, r => by
    rw [sampleQueriesAuxC]
    refine Pays.tick (L := 0) ?_ (by omega)
    split
    · exact Pays.ret (by simp)
    · intro c
      cexec
      intro e
      have h192 : min (192 / depth) r ≤ 192 := (Nat.min_le_left _ _).trans (Nat.div_le_self _ _)
      refine ⟨by parith, Paced.bind (((pays_sampleQueriesAuxC hd fuel _).frame 194).at_
        (by parith)) fun qs d ⟨hq, hd'⟩ ↦ ?_⟩
      simp only [Counted.append, paced_tick, paced_ret, priced_steps, priced_val,
        List.length_append, List.length_map, List.length_range]
      refine ⟨by parith, by omega, by parith⟩

theorem pays_queryFragC {depth t : ℕ} (hd : 1 ≤ depth) (ht : t ≤ 256) (i : ℕ) :
    Pays 1 0 (queryFragC depth t i) fun g ↦ g.1.length ≤ t ∧ RowsShaped g.2.2 := by
  rw [queryFragC]
  refine (Pays.bind0 (pays_sampleQueriesAuxC hd t t) fun qs hq ↦ Pays.bind0 Pays.sampleChallenge
    fun lam _ ↦ Pays.bind0 (Pays.queryOpenings i qs (by omega)) fun words hw ↦
      Pays.ret (Q := fun g : List ℕ × E × List (List K) ↦ g.1.length ≤ t ∧ RowsShaped g.2.2)
        ⟨hq, hw⟩).weaken le_rfl (Nat.zero_le _) fun _ h ↦ h

end
end Recursion.CV