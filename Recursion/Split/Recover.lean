/-
  Recursion.Split.Recover

  A split escape off the flags is a hit of a trial: at one of the adversary's half queries, or at
  one of the referee's calls after the IV.
-/

import Recursion.Split.IvExclusion
import Recursion.Split.Run
import LeanVM.Protocol.EndToEnd.Sound.Runs

/-!
# A split escape is a trial's hit

Let the adversary's log be consistent with the tables and the main log have no flag. A group of the
listed history that leaves a statement's doom (`SplitEscape`) is a group of leanVM's
random-oracle reading of the derived log: the derived log has no failure (`noFail_derivedLog`),
answers the hash as the list explains (`lookH_derivedLog_main`) and runs the listed verifier
(`xverifyM_derived`). leanVM's escape inequality (`final_escape`) gives a record of term at least
one; a group without squeezes escapes with probability one, which the test's sparsity excludes for
`δ < 1`. The record is the decoder's reading of an input at its completion (`mem_kinds_derivedLog`),
and that reading is the one at the input's first forward `U` query (`stepF_issue`), the trial's
record. Its group hits on the tables within `groupStates` states (`termF_of_term`). The query is
one of the adversary's, or the `U` query of a referee call; the IV's calls are excluded
(`ivCall_term_zero`). Hence `recover`.
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom LeanVM.Rpm LeanVM.Protocol.EndToEnd.Sound
open OracleComp OracleSpec
open scoped ENNReal

attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## Records of the derived log -/

/-- **The records of the derived log**: the decoder's readings of the inputs of forward
completions, at their completion. -/
theorem mem_kinds_derivedLog {T : Tables} {L : SplitLog} (hc : Consistent T L) (cut : ℕ)
    (iv : Bytes) {κ : Compile.Rom.Shape × KeccakState} :
    ∀ (n : ℕ) (hn : n ≤ L.length),
      κ ∈ (decode leanVmSeeds anyProgram (derivedLog cut iv (L.take n))).kinds →
      ∃ (k : ℕ) (hk : k < n) (x : KeccakState),
        edgeSem T (L.take k) (L[k]'(by omega)) = some (.forward x, T.perm x) ∧
        κ = ((stepF leanVmSeeds anyProgram (derivedLog cut iv (L.take k))
          (decode leanVmSeeds anyProgram (derivedLog cut iv (L.take k))) x).1, T.perm x) := by
  intro n
  induction n with
  | zero => intro _ h; simp [derivedLog, DState.init, decode, decodeAux, Dec.init] at h
  | succ n ih =>
    intro hn h
    have hnl : n < L.length := by omega
    rcases derivedLog_step hc cut iv hnl with he | ⟨x, hed, he | ⟨s', bs', m', -, -, he⟩⟩
    · rw [he] at h
      obtain ⟨k, hk, x', h1, h2⟩ := ih (by omega) h
      exact ⟨k, by omega, x', h1, h2⟩
    all_goals
      first
        | (rw [he, kinds_decode_append_inr] at h)
        | (rw [he, show ∀ (A : Log) (b c : Entry), A ++ [b, c] = (A ++ [b]) ++ [c] from
            fun _ _ _ ↦ by simp, decode_append_inl, kinds_decode_append_inr] at h)
      rcases List.mem_append.mp h with h | h
      · obtain ⟨k, hk, x', h1, h2⟩ := ih (by omega) h
        exact ⟨k, by omega, x', h1, h2⟩
      · rw [List.mem_singleton] at h
        exact ⟨n, by omega, x, hed, h⟩

theorem edgeEntries_cut {cut cut' : ℕ} (iv : Bytes) {j : ℕ} (hj : j < cut) (hj' : j < cut')
    (R R' : TranscriptReplay) (ed : Common.PermutationQuery KeccakState × KeccakState) :
    edgeEntries cut iv j R R' ed = edgeEntries cut' iv j R R' ed := by
  rcases ed with ⟨x | y, z⟩
  · simp only [edgeEntries]
    split
    · split
      · simp [hj, hj']
      · rfl
    · rfl
  · rfl

/-- The derived log of a log no longer than both cuts does not depend on the cut. -/
theorem derivedLog_cut (iv : Bytes) :
    ∀ (ℓ : SplitLog) {cut cut' : ℕ}, ℓ.length ≤ cut → ℓ.length ≤ cut' →
      derivedLog cut iv ℓ = derivedLog cut' iv ℓ := by
  intro ℓ
  induction ℓ using List.reverseRecOn with
  | nil => intro _ _ _ _; rfl
  | append_singleton ℓ e ih =>
    intro cut cut' h1 h2
    simp only [List.length_append, List.length_singleton] at h1 h2
    rw [derivedLog_append, derivedLog_append, ih (cut := cut) (cut' := cut') (by omega) (by omega)]
    have hp : ∀ c, (dstates c iv ℓ).proj = (dstates 0 iv ℓ).proj := fun c ↦ by
      rw [dstates_proj, dstates_proj]
    have hr : ∀ c, (dstates c iv ℓ).replay = (dstates 0 iv ℓ).replay := fun c ↦ by
      rw [dstates_replay, dstates_replay]
    rw [hp cut, hr cut, hp cut', hr cut']
    congr 1
    cases (dstates 0 iv ℓ).proj.edge e with
    | none => rfl
    | some ed => exact edgeEntries_cut iv (by omega) (by omega) _ _ _

theorem pcalls_length_le (f : KeccakState → KeccakState) {α : Type} :
    ∀ (oa : OracleComp PSpec α) (n : ℕ), IsTotalQueryBound oa n → (pcalls f oa).length ≤ n
  | PFunctor.FreeM.pure a, n, _ => by simp [pcalls]
  | PFunctor.FreeM.liftBind s k, n, hn => by
    rw [show (PFunctor.FreeM.liftBind s k : OracleComp PSpec α) =
      (liftM (PSpec.query s) >>= k : OracleComp PSpec α) from rfl,
      isTotalQueryBound_query_bind_iff] at hn
    have := pcalls_length_le f (k (f s)) (n - 1) (hn.2 _)
    simp only [pcalls, List.length_cons]
    omega

theorem getElem?_flatMap_callHalves (T : Tables) :
    ∀ (l : List KeccakState) (c : ℕ) (hc : c < l.length),
      (l.flatMap (callHalves T))[2 * c]? = some (.fwd .u l[c], T.1 l[c]) ∧
        (l.flatMap (callHalves T))[2 * c + 1]? = some (.fwd .v (T.1 l[c]), T.perm l[c])
  | [], c, hc => by simp at hc
  | a :: l, 0, _ => by simp [callHalves]
  | a :: l, c + 1, hc => by
    have ih := getElem?_flatMap_callHalves T l c (by simpa using hc)
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    rw [List.getElem?_append_right (by simp only [callHalves, List.length_cons, List.length_nil]; omega),
      List.getElem?_append_right (by simp only [callHalves, List.length_cons, List.length_nil]; omega)]
    simp only [callHalves, List.length_cons, List.length_nil]
    rw [show 2 * (c + 1) - (0 + 1 + 1) = 2 * c by omega,
      show 2 * (c + 1) + 1 - (0 + 1 + 1) = 2 * c + 1 by omega]
    exact ih

theorem length_flatMap_callHalves (T : Tables) (l : List KeccakState) :
    (l.flatMap (callHalves T)).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [callHalves, ih]; ring

/-! ## The inclusion -/

/-- **A split escape off the flags is a trial's hit**: at one of the adversary's half queries, or
at the `U` query of one of the referee's calls after the IV. -/
theorem recover (prog : LeanIsaProgram) {w : ℕ} {δ : ℝ≥0∞}
    (G : (input : PublicInput) → GroupTest (programOf prog input) w δ) (hδ : δ < 1) {T : Tables}
    {input : PublicInput} {π : Proof} {ℓA : SplitLog} (hcA : Consistent T ℓA) {Q : ℕ}
    (hQ : ℓA.length ≤ Q) (hesc : SplitEscape prog input (G input) T ℓA π)
    (hf : ¬ Flags (mainLog T prog (input, π) ℓA)) :
    (∃ s < Q, TrialAt (anyTest prog G) T s (ivInput prog) ℓA s) ∨
      ∃ c, ivBlocks prog ≤ c ∧ c < ivBlocks prog + verifierQueries ∧
        TrialAt (anyTest prog G) T ℓA.length (ivInput prog) (mainLog T prog (input, π) ℓA)
          (ℓA.length + 2 * c) := by
  obtain ⟨hacc, h, he, hpre, hbd, ⟨hhe, hnb, pe, hae, hme⟩, hDh, hnDhe⟩ := hesc
  set L := mainLog T prog (input, π) ℓA with hL
  have hc := consistent_mainLog hcA prog (input, π)
  set iv := ivInput prog
  set Dd := derivedLog ℓA.length iv L
  set Hl := listedTable prog (splitHash T) (splitListed ℓA)
  have hlook : lookH Dd = Hl := lookH_derivedLog_main hcA prog (input, π) hf
  have hne : listedHistory (seededLeanVm prog input) (splitHash T) (splitPerm T) (splitListed ℓA) π ≠ [] := by
    intro h0
    rw [h0, List.prefix_nil] at hpre
    subst hpre
    rw [List.prefix_nil] at hhe
    subst hhe
    exact hnDhe hDh
  have hlacc := listed_accepted hacc hne
  have hxv := xverifyM_derived hcA π hf Hl
  have hvd : Rom.verify (lookH Dd) (lookF Dd) (seedOf prog input) (programOf prog input) π =
      some true := by
    rw [verify_eq_map Hl, hxv, ← verify_eq_map Hl]; exact hlacc
  have hhist : extractedHistory (lookH Dd) (lookF Dd) (seedOf prog input) (programOf prog input) π =
      listedHistory (seededLeanVm prog input) (splitHash T) (splitPerm T) (splitListed ℓA) π := by
    rw [extractedHistory_eq, listedHistory, extractedHistory_eq, hlook]
    rw [hlook] at hxv
    rw [hxv]
  have hfd := noFail_derivedLog hc hf ℓA.length iv
  have hroot := rootOk_stmtHistory (prog, input)
  have hv' : Rom.verify (lookH Dd) (lookF Dd) (leanVmSeeds.seed (prog, input))
      (nodeAt anyProgram (leanVmSeeds.root (prog, input))) π = some true := by
    rw [show leanVmSeeds.root (prog, input) = stmtHistory (prog, input) from rfl,
      nodeAt_stmtHistory]
    exact hvd
  have hEF := extractedFrom_eq (lookH Dd) (lookF Dd) _ _ (leanVmSeeds.root (prog, input)) π hv'
  have hacc' : (anyProgram.after (extractedFrom (lookH Dd) (lookF Dd) (leanVmSeeds.seed (prog, input))
      (nodeAt anyProgram (leanVmSeeds.root (prog, input))) (leanVmSeeds.root (prog, input)) π)).isSome := by
    rw [hEF, show leanVmSeeds.root (prog, input) = rootOf prog input from rfl, after_rootOf_append,
      nodeAt_stmtHistory]
    exact (by rw [(after_extractedHistory _ _ hvd).1]; rfl :
      ((programOf prog input).after (extractedHistory (lookH Dd) (lookF Dd) (seedOf prog input)
        (programOf prog input) π)).isSome)
  have hD := anyTestD_iff prog G T input h
  have hD' := anyTestD_iff prog G T input he
  rcases final_escape (σ := leanVmSeeds) (P := anyProgram) (anyTestD prog G T) hfd hroot hv' hacc'
      (hb := rootOf prog input ++ h) (h_b := rootOf prog input ++ he) (p_b := pe)
      ((List.prefix_append_right_inj _).mpr hhe)
      (by rw [hEF, show leanVmSeeds.root (prog, input) = rootOf prog input from rfl,
            nodeAt_stmtHistory]
          change _ <+: rootOf prog input ++
            extractedHistory (lookH Dd) (lookF Dd) (seedOf prog input) (programOf prog input) π
          rw [hhist]
          exact (List.prefix_append_right_inj _).mpr hpre)
      (by show (rootOf prog input).length ≤ _; simp) ((boundary_rootOf_append prog).mpr hbd) ((noBnd_rootOf_append prog).mpr hnb)
      (by rw [after_rootOf_append]; exact hae) hme (hD.mpr hDh) (fun h1 ↦ hnDhe (hD'.mp h1))
    with ⟨κ, hκ, hterm⟩ | ⟨p₀, hr, ha, hg, he1⟩
  swap
  · exfalso
    have := (anyTest prog G).sparse T hr ((boundary_rootOf_append prog).mpr hbd) ha (hD.mpr hDh)
    change _ * esc (anyTestD prog G T) _ p₀ ≤ δ at this
    rw [hg, he1] at this
    simp at this
    exact absurd this (not_le.mpr hδ)
  -- the record at its completion, and at its issue
  rw [← hL, ← List.take_length (l := L)] at hκ
  obtain ⟨k, hk, x, hed, rfl⟩ := mem_kinds_derivedLog hc ℓA.length iv L.length le_rfl hκ
  have hfe : FwdEdge T L x := ⟨k, hk, (fwdStep_of_edgeSem hed).1, (fwdStep_of_edgeSem hed).2.2⟩
  obtain ⟨i, k', hik', hk', hei, hni, hek', hnk'⟩ := fwdEdge_issue hc hfe
  have hkk : k' = k := by
    have hA := atCompletion hc hf hk hed
    exact newV_unique hk' hA.hk hek' hA.query hnk' hA.new
  subst hkk
  have hstep := stepF_issue hc hf (lt_trans hik' hk') hei ℓA.length iv hik'.le hk'.le
  have hhit : HitT (anyTest prog G) T (recAt ℓA.length iv (L.take i) x) x := by
    unfold HitT recAt
    rw [← hstep]
    refine termF_of_term (ht := costHeight) (anyTestD prog G T) T.perm Dd
      (fun s u hs ↦ ((lookF_derivedLog hc _ _ s u).mp hs).2) _ _ ?_ leanVmCost_le hterm
    intro h₁ p₁ hκ'
    have hok := stepF_shapeOk (σ := leanVmSeeds) (P := anyProgram)
      (derivedLog ℓA.length iv (L.take k')) x
    obtain ⟨h', hh', hDh'⟩ := one_le_term_hist hterm
    have hsame : h' = h₁ := by
      rcases hκ' with heq | ⟨pw, heq⟩ <;> rw [heq] at hh' <;> simpa [shapeHist] using hh'.symm
    subst hsame
    have hafter : anyProgram.after h' = some p₁ := by
      rcases hκ' with heq | ⟨pw, heq⟩ <;> rw [heq] at hok <;> exact hok.2.2.1
    obtain ⟨input', h'', rfl, -⟩ := hDh'
    rw [after_rootOf_append] at hafter
    exact costLE_after _ h'' (costLE_leanVmProgram _ _) hafter
  by_cases hiA : i < ℓA.length
  · -- one of the adversary's queries
    left
    have hLi : L.take i = ℓA.take i := by
      rw [hL, mainLog, List.take_append_of_le_length hiA.le]
    refine ⟨i, by omega, x, T.1 x, ?_, ?_, ?_⟩
    · have : L[i]? = some (.fwd .u x, T.1 x) := by rw [List.getElem?_eq_getElem (lt_trans hik' hk'), hei]
      rwa [hL, mainLog, List.getElem?_append_left hiA] at this
    · show x ∉ uDom (ℓA.take i)
      rw [← hLi]; exact hni
    · have hrec : recAt i iv (ℓA.take i) x = recAt ℓA.length iv (L.take i) x := by
        unfold recAt
        rw [hLi, derivedLog_cut iv (ℓA.take i) (cut := i) (cut' := ℓA.length) (by simp) (by simp)]
      rw [hrec]; exact hhit
  · -- the `U` query of a referee call
    right
    obtain ⟨calls, hcalls⟩ : ∃ l, refereeCalls T prog input π ℓA = l := ⟨_, rfl⟩
    have hRL : refereeLog T prog input π ℓA = calls.flatMap (callHalves T) := by
      rw [refereeLog, hcalls]
    have hilt : i < L.length := lt_trans hik' hk'
    have hLlen : L.length = ℓA.length + 2 * calls.length := by
      rw [hL, mainLog, List.length_append, hRL, length_flatMap_callHalves]
    obtain ⟨c, hj | hj⟩ := Nat.even_or_odd' (i - ℓA.length)
    · have hcl : c < calls.length := by omega
      have hiq : i = ℓA.length + 2 * c := by omega
      have hget : L[i]? = some (.fwd .u calls[c], T.1 calls[c]) := by
        rw [hL, mainLog, List.getElem?_append_right (by omega), hRL, hj]
        exact (getElem?_flatMap_callHalves T calls c hcl).1
      have hx : x = calls[c] := by
        rw [List.getElem?_eq_getElem hilt, hei] at hget
        simp only [Option.some.injEq, Prod.mk.injEq, HalfQuery.fwd.injEq, true_and] at hget
        exact hget.1
      have hcallsle : calls.length ≤ ivBlocks prog + verifierQueries := by
        rw [← hcalls, refereeCalls_def]
        exact pcalls_length_le _ _ _ (isTotalQueryBound_refereeP prog input π ℓA)
      refine ⟨c, ?_, by omega, x, T.1 x, ?_, by rw [← hiq]; exact hni, by rw [← hiq]; exact hhit⟩
      · by_contra hcc
        rw [not_le] at hcc
        have habs : (absorbCalls T.perm ((ivInput prog).length / rate) (Vector.replicate 25 0)
            (ivInput prog)).length = ivBlocks prog := by rw [absorbCalls_length]; rfl
        have hcalls_eq := refereeCalls_eq T prog input π ℓA
        rw [hcalls] at hcalls_eq
        have hxc : x = (absorbCalls T.perm ((ivInput prog).length / rate) (Vector.replicate 25 0)
            (ivInput prog))[c]'(by omega) := by
          rw [hx, List.getElem_of_eq hcalls_eq hcl, List.getElem_append_left]
        apply ivCall_term_zero hc hf ℓA.length prog G (fun y hy ↦ halves_mem_mainLog T prog
          (input, π) ℓA (by rw [refereeCalls_eq]; exact List.mem_append_left _ hy))
          (c := c) (lt_of_lt_of_eq hcc rfl) hk'.le (ℓ' := Dd) (u := T.perm x)
        rw [← hxc]
        exact hterm
      · rw [← hiq, hget, hx]
    · exfalso
      have hcl : c < calls.length := by omega
      have hget : L[i]? = some (.fwd .v (T.1 calls[c]), T.perm calls[c]) := by
        rw [hL, mainLog, List.getElem?_append_right (by omega), hRL, hj]
        exact (getElem?_flatMap_callHalves T calls c hcl).2
      rw [List.getElem?_eq_getElem hilt, hei] at hget
      simp at hget

end Recursion.Split
