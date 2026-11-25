/-
  Recursion.Split.Recover

  A group escape off the flags is a hit of a trial: at one of the adversary's half queries, or at
  one of the referee's calls after the IV's.
-/

import Recursion.Split.IvExclusion
import Recursion.Split.Run
import LeanVM.Protocol.EndToEnd.Sound.Runs

/-!
# A group escape is a trial's hit

Fix a family of statements (`Stmts`) with group tests, a seeded verifier of one of them, a
referee that hashes the IV's string and then runs a verifier, and a family of readings of the main
log. Let the adversary's log be consistent with the tables and the main log have no flag. A group
of the listed history that leaves the statement's doom is a group of leanVM's random-oracle reading
of the derived log: the derived log has no failure (`noFail_derivedLog`), answers the hash as the
list explains (an assumption of `recover`, `lookH_derivedLog_main` for the reading of a hashing)
and runs the listed verifier (`xverifyM_derived`). leanVM's escape inequality (`final_escape`)
gives a record of term at least one; a group without squeezes escapes with probability one, which
the test's sparsity excludes for `δ < 1`. The record is the decoder's reading of an input at its
completion (`mem_kinds_derivedLog`), and that reading is the one at the input's first forward `U`
query (`stepF_issue`), the trial's record. Its group hits on the tables within `groupStates`
states (`termF_of_term`). The input is not a block input of the IV's string (`ivCall_term_zero`),
and its query is one of the adversary's, or the `U` query of a referee call after the IV's.
Hence `recover`.
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom LeanVM.Rpm LeanVM.Protocol.EndToEnd.Sound
open OracleComp OracleSpec
open scoped ENNReal

attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## Records of the derived log -/

variable {X : Type} {σ : Seeds X} {P : VerifierProgram Bool}

/-- **The records of the derived log**: the decoder's readings of the inputs of forward
completions, at their completion. -/
theorem mem_kinds_derivedLog {T : Tables} {L : SplitLog} (hc : Consistent T L) (rd : Reading)
    {κ : Compile.Rom.Shape × KeccakState} :
    ∀ (n : ℕ) (hn : n ≤ L.length),
      κ ∈ (decode σ P (derivedLog rd (L.take n))).kinds →
      ∃ (k : ℕ) (hk : k < n) (x : KeccakState),
        edgeSem T (L.take k) (L[k]'(by omega)) = some (.forward x, T.perm x) ∧
        κ = ((stepF σ P (derivedLog rd (L.take k))
          (decode σ P (derivedLog rd (L.take k))) x).1, T.perm x) := by
  intro n
  induction n with
  | zero => intro _ h; simp [derivedLog, DState.init, decode, decodeAux, Dec.init] at h
  | succ n ih =>
    intro hn h
    have hnl : n < L.length := by omega
    rcases derivedLog_step hc rd hnl with he | ⟨x, hed, he | ⟨s', bs', m', x', -, -, -, he⟩⟩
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

/-- **Readings that agree below a cut give one derived log** on a log no longer than the cut. -/
theorem derivedLog_congr {rd rd' : Reading} (hrd : ∀ j m, rd.read j m = rd'.read j m) :
    ∀ ℓ : SplitLog, derivedLog rd ℓ = derivedLog rd' ℓ := by
  intro ℓ
  induction ℓ using List.reverseRecOn with
  | nil => rfl
  | append_singleton ℓ e ih =>
    rw [derivedLog_append, derivedLog_append, ih]
    have hp : (dstates rd ℓ).proj = (dstates rd' ℓ).proj := by rw [dstates_proj, dstates_proj]
    have hr : (dstates rd ℓ).replay = (dstates rd' ℓ).replay := by
      rw [dstates_replay, dstates_replay]
    rw [hp, hr]
    congr 1
    cases (dstates rd' ℓ).proj.edge e with
    | none => rfl
    | some ed =>
      rcases ed with ⟨x | y, z⟩
      · simp only [edgeEntries, hrd]
      · rfl

/-- The derived log of a log no longer than both cuts of a family of readings that agree below
both does not depend on the cut. -/
theorem derivedLog_cut (rdc : ℕ → Reading)
    (hrdc : ∀ c c' j m, j < c → j < c' → (rdc c).read j m = (rdc c').read j m) :
    ∀ (ℓ : SplitLog) {cut cut' : ℕ}, ℓ.length ≤ cut → ℓ.length ≤ cut' →
      derivedLog (rdc cut) ℓ = derivedLog (rdc cut') ℓ := by
  intro ℓ
  induction ℓ using List.reverseRecOn with
  | nil => intro _ _ _ _; rfl
  | append_singleton ℓ e ih =>
    intro cut cut' h1 h2
    simp only [List.length_append, List.length_singleton] at h1 h2
    rw [derivedLog_append, derivedLog_append, ih (cut := cut) (cut' := cut') (by omega) (by omega)]
    have hp : ∀ c, (dstates (rdc c) ℓ).proj = (dstates Reading.empty ℓ).proj := fun c ↦ by
      rw [dstates_proj, dstates_proj]
    have hr : ∀ c, (dstates (rdc c) ℓ).replay = (dstates Reading.empty ℓ).replay := fun c ↦ by
      rw [dstates_replay, dstates_replay]
    rw [hp cut, hr cut, hp cut', hr cut']
    congr 1
    cases (dstates Reading.empty ℓ).proj.edge e with
    | none => rfl
    | some ed =>
      rcases ed with ⟨x | y, z⟩
      · simp only [edgeEntries, hrdc cut cut' ℓ.length _ (by omega) (by omega)]
      · rfl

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
    have hl : (callHalves T a).length = 2 := rfl
    rw [List.getElem?_append_right (by rw [hl]; omega),
      List.getElem?_append_right (by rw [hl]; omega)]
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

/-- **A group of a listed history that leaves a statement's doom, off the flags, is a trial's
hit**: at one of the adversary's half queries, not at a block input of the IV's string, or at the
`U` query of one of the referee's calls after the IV's.

The statements are those of a family `S`, the doom the family's tests; the verifier `V` is the
one of a public input `i`; the referee `r` hashes the IV's string `s₀` (its first calls) and then
makes at most `verifierQueries` more calls, among them the listed run's, and its verifier follows
the duplex discipline; the main log is read by `rdc ℓA.length`, a reading of a family that reads
`s₀`, and only `s₀`, at `S.iv`, whose readings agree below their cuts, and whose derived log
answers the hash as the list explains. -/
theorem recover (S : Stmts) {w : ℕ} {δ : ℝ≥0∞} (G : (i : S.In) → GroupTest (S.program i) w δ)
    (hδ : δ < 1) {T : Tables} {ℓA : SplitLog} (hcA : Consistent T ℓA) {Q : ℕ}
    (hQ : ℓA.length ≤ Q) (V : SeededVerifier) (i : S.In)
    (hVs : V.seed = S.seeds.seed (S.stmt i)) (hVp : V.program = S.program i)
    {hash : Bytes → Option Digest} {L : List Bytes} {π : Proof}
    (hacc : Accepted V hash (splitPerm T) π) {h h_e : List Ev}
    (hle : h_e <+: listedHistory V hash (splitPerm T) L π) (hbd : Boundary h)
    (hge : GroupEnd (S.program i) h h_e) (hDh : (G i).D T h) (hnDhe : ¬ (G i).D T h_e)
    (r : OracleComp PSpec Unit) (s₀ : Bytes) (rest : List KeccakState)
    (hcalls : refereeCalls T r =
      absorbCalls T.perm (s₀.length / rate) (Vector.replicate 25 0) s₀ ++ rest)
    (hrest : rest.length ≤ verifierQueries)
    (hsub : ∀ x ∈ listedCalls V hash L π T, x ∈ refereeCalls T r)
    (hdup : DuplexVm (verifierComp V.seed V.program π) [])
    (rdc : ℕ → Reading)
    (hrdc : ∀ c c' j m, j < c → j < c' → (rdc c).read j m = (rdc c').read j m)
    (hrdiv : ∀ c j m, (rdc c).read j m = some S.iv → m = s₀)
    (hrds : ∀ c j, (rdc c).read j s₀ = some S.iv)
    (hf : ¬ Flags (rdc ℓA.length).named (mainLog T r ℓA))
    (hlook : lookH (derivedLog (rdc ℓA.length) (mainLog T r ℓA)) = listedTable V.prog hash L) :
    (∃ s < Q, ∃ x a, ℓA[s]? = some (.fwd .u x, a) ∧
        x ∉ absorbCalls T.perm (s₀.length / rate) (Vector.replicate 25 0) s₀ ∧
        TrialAt (anyTest S G) T (recAt S.seeds S.P (rdc s)) ℓA s) ∨
      ∃ c, s₀.length / rate + 1 ≤ c ∧ c < s₀.length / rate + 1 + verifierQueries ∧
        TrialAt (anyTest S G) T (recAt S.seeds S.P (rdc ℓA.length)) (mainLog T r ℓA)
          (ℓA.length + 2 * c) := by
  obtain ⟨hhe, hnb, pe, hae, hme⟩ := hge
  set Lm := mainLog T r ℓA with hL
  have hc := consistent_mainLog hcA r
  set rd := rdc ℓA.length
  set Dd := derivedLog rd Lm
  set Hl := listedTable V.prog hash L
  have hne : listedHistory V hash (splitPerm T) L π ≠ [] := by
    intro h0
    rw [h0, List.prefix_nil] at hle
    subst hle
    rw [List.prefix_nil] at hhe
    subst hhe
    exact hnDhe hDh
  have hlacc := listed_accepted hacc hne
  have hxv := xverifyM_derived hcA hf hsub hdup hlook Hl
  have hvd : Rom.verify (lookH Dd) (lookF Dd) V.seed V.program π = some true := by
    rw [verify_eq_map Hl, hxv, ← verify_eq_map Hl]; exact hlacc
  have hhist : extractedHistory (lookH Dd) (lookF Dd) V.seed V.program π =
      listedHistory V hash (splitPerm T) L π := by
    rw [extractedHistory_eq, listedHistory, extractedHistory_eq, hlook]
    rw [hlook] at hxv
    rw [hxv]
  have hfd := noFail_derivedLog S.seeds S.offs_nil rd hc hf
  have hroot := S.rootOk (S.stmt i)
  have hnode : nodeAt S.P (S.seeds.root (S.stmt i)) = S.program i := by
    simp [nodeAt, S.after_root i]
  have hv' : Rom.verify (lookH Dd) (lookF Dd) (S.seeds.seed (S.stmt i))
      (nodeAt S.P (S.seeds.root (S.stmt i))) π = some true := by
    rw [hnode, ← hVs, ← hVp]
    exact hvd
  have hEF := extractedFrom_eq (lookH Dd) (lookF Dd) _ _ (S.seeds.root (S.stmt i)) π hv'
  have hacc' : (S.P.after (extractedFrom (lookH Dd) (lookF Dd) (S.seeds.seed (S.stmt i))
      (nodeAt S.P (S.seeds.root (S.stmt i))) (S.seeds.root (S.stmt i)) π)).isSome := by
    rw [hEF, S.after_rootOf_append, hnode, ← hVp, ← hVs, (after_extractedHistory _ _ hvd).1]
    rfl
  have hD := anyTestD_iff S G T i h
  have hD' := anyTestD_iff S G T i h_e
  rcases final_escape (σ := S.seeds) (P := S.P) (anyTestD S G T) hfd hroot hv' hacc'
      (hb := S.rootOf i ++ h) (h_b := S.rootOf i ++ h_e) (p_b := pe)
      ((List.prefix_append_right_inj _).mpr hhe)
      (by rw [hEF, hnode, ← hVp, ← hVs, hhist]
          exact (List.prefix_append_right_inj _).mpr hle)
      (by simp) (S.boundary_rootOf_append.mpr hbd) (S.noBnd_rootOf_append.mpr hnb)
      (by rw [S.after_rootOf_append]; exact hae) hme (hD.mpr hDh) (fun h1 ↦ hnDhe (hD'.mp h1))
    with ⟨κ, hκ, hterm⟩ | ⟨p₀, hr, ha, hg, he1⟩
  swap
  · exfalso
    have := (anyTest S G).sparse T hr (S.boundary_rootOf_append.mpr hbd) ha (hD.mpr hDh)
    change _ * esc (anyTestD S G T) _ p₀ ≤ δ at this
    rw [hg, he1] at this
    simp at this
    exact absurd this (not_le.mpr hδ)
  -- the record at its completion, and at its issue
  rw [← hL, ← List.take_length (l := Lm)] at hκ
  obtain ⟨k, hk, x, hed, rfl⟩ := mem_kinds_derivedLog hc rd Lm.length le_rfl hκ
  have hfe : FwdEdge T Lm x := ⟨k, hk, (fwdStep_of_edgeSem hed).1, (fwdStep_of_edgeSem hed).2.2⟩
  obtain ⟨i', k', hik', hk', hei, hni, hek', hnk'⟩ := fwdEdge_issue hc hfe
  have hkk : k' = k := by
    have hA := atCompletion hc hf hk hed
    exact newV_unique hk' hA.hk hek' hA.query hnk' hA.new
  subst hkk
  have hstep := stepF_issue S.seeds S.offs_nil S.P rd hc hf (lt_trans hik' hk') hei hik'.le hk'.le
  have hhit : HitT (anyTest S G) T (recAt S.seeds S.P rd (Lm.take i') x) x := by
    unfold HitT recAt
    rw [← hstep]
    refine termF_of_term (ht := costHeight) (anyTestD S G T) T.perm Dd
      (fun s u hs ↦ ((lookF_derivedLog hc _ s u).mp hs).2) _ _ ?_ leanVmCost_le hterm
    intro h₁ p₁ hκ'
    have hok := stepF_shapeOk (σ := S.seeds) (P := S.P) (derivedLog rd (Lm.take k')) x
    obtain ⟨h', hh', hDh'⟩ := one_le_term_hist hterm
    have hsame : h' = h₁ := by
      rcases hκ' with heq | ⟨pw, heq⟩ <;> rw [heq] at hh' <;> simpa [shapeHist] using hh'.symm
    subst hsame
    have hafter : S.P.after h' = some p₁ := by
      rcases hκ' with heq | ⟨pw, heq⟩ <;> rw [heq] at hok <;> exact hok.2.2.1
    obtain ⟨i'', h'', rfl, -⟩ := hDh'
    rw [S.after_rootOf_append] at hafter
    exact costLE_after _ h'' (S.cost i'') hafter
  -- the IV's calls charge no trial
  have hnotiv : x ∉ absorbCalls T.perm (s₀.length / rate) (Vector.replicate 25 0) s₀ := by
    intro hx
    obtain ⟨c, hc', hxc⟩ := List.mem_iff_getElem.mp hx
    have hc'' : c < s₀.length / rate + 1 := by rwa [absorbCalls_length] at hc'
    refine ivCall_term_zero S.seeds S.P rd hc hf s₀ S.iv (hrdiv _) (hrds _) (anyTestD_root S G T)
      (fun y hy ↦ halves_mem_mainLog T r ℓA (by rw [hcalls]; exact List.mem_append_left _ hy))
      (c := c) hc'' hk'.le (ℓ' := Dd) (u := T.perm x) ?_
    rw [hxc]
    exact hterm
  by_cases hiA : i' < ℓA.length
  · -- one of the adversary's queries
    left
    have hLi : Lm.take i' = ℓA.take i' := by
      rw [hL, mainLog, List.take_append_of_le_length hiA.le]
    have hget : ℓA[i']? = some (.fwd .u x, T.1 x) := by
      have : Lm[i']? = some (.fwd .u x, T.1 x) := by
        rw [List.getElem?_eq_getElem (lt_trans hik' hk'), hei]
      rwa [hL, mainLog, List.getElem?_append_left hiA] at this
    refine ⟨i', by omega, x, T.1 x, hget, hnotiv, x, T.1 x, hget, ?_, ?_⟩
    · show x ∉ uDom (ℓA.take i')
      rw [← hLi]; exact hni
    · have hrec : recAt S.seeds S.P (rdc i') (ℓA.take i') x =
          recAt S.seeds S.P rd (Lm.take i') x := by
        unfold recAt
        rw [hLi, derivedLog_cut rdc hrdc (ℓA.take i') (cut := i') (cut' := ℓA.length)
          (by simp) (by simp)]
      rw [hrec]; exact hhit
  · -- the `U` query of a referee call
    right
    obtain ⟨calls, hcalls'⟩ : ∃ l, refereeCalls T r = l := ⟨_, rfl⟩
    have hRL : refereeLog T r = calls.flatMap (callHalves T) := by
      rw [refereeLog, hcalls']
    have hilt : i' < Lm.length := lt_trans hik' hk'
    have hLlen : Lm.length = ℓA.length + 2 * calls.length := by
      rw [hL, mainLog, List.length_append, hRL, length_flatMap_callHalves]
    obtain ⟨c, hj | hj⟩ := Nat.even_or_odd' (i' - ℓA.length)
    · have hcl : c < calls.length := by omega
      have hiq : i' = ℓA.length + 2 * c := by omega
      have hget : Lm[i']? = some (.fwd .u calls[c], T.1 calls[c]) := by
        rw [hL, mainLog, List.getElem?_append_right (by omega), hRL, hj]
        exact (getElem?_flatMap_callHalves T calls c hcl).1
      have hx : x = calls[c] := by
        rw [List.getElem?_eq_getElem hilt, hei] at hget
        simp only [Option.some.injEq, Prod.mk.injEq, HalfQuery.fwd.injEq, true_and] at hget
        exact hget.1
      have habs : (absorbCalls T.perm (s₀.length / rate) (Vector.replicate 25 0) s₀).length =
          s₀.length / rate + 1 := absorbCalls_length _ _ _ _
      have hcallslen : calls.length ≤ s₀.length / rate + 1 + verifierQueries := by
        rw [← hcalls', hcalls, List.length_append, habs]
        omega
      refine ⟨c, ?_, by omega, x, T.1 x, ?_, by rw [← hiq]; exact hni, by rw [← hiq]; exact hhit⟩
      · by_contra hcc
        rw [not_le] at hcc
        apply hnotiv
        have hxc : x = (absorbCalls T.perm (s₀.length / rate) (Vector.replicate 25 0)
            s₀)[c]'(by rw [habs]; exact hcc) := by
          rw [hx]
          have := hcalls
          rw [hcalls'] at this
          rw [List.getElem_of_eq this hcl, List.getElem_append_left]
        rw [hxc]
        exact List.getElem_mem _
      · rw [← hiq, hget, hx]
    · exfalso
      have hcl : c < calls.length := by omega
      have hget : Lm[i']? = some (.fwd .v (T.1 calls[c]), T.perm calls[c]) := by
        rw [hL, mainLog, List.getElem?_append_right (by omega), hRL, hj]
        exact (getElem?_flatMap_callHalves T calls c hcl).2
      rw [List.getElem?_eq_getElem hilt, hei] at hget
      simp at hget

end Recursion.Split
