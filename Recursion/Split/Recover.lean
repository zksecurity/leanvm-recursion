/-
  Recursion.Split.Recover

  A group escape off the flags is a step of a trial: an alias at the forward `U` query of a
  challenge's edge, or a hit at its forward completion.
-/

import Recursion.Split.IvExclusion
import Recursion.Split.Run
import Recursion.Split.ProbTrial
import LeanVM.Protocol.EndToEnd.Sound.Runs

/-!
# A group escape is a trial's step

Fix a family of statements (`Stmts`) with group tests, a seeded verifier of one of them, a
referee that runs the verifier, and a family of readings of the main log. Let the adversary's log
be consistent with the pair and the main log have no flag. A group of the listed history that
leaves the statement's doom is a group of leanVM's random-oracle reading of the derived log: the
derived log has no failure (`noFail_derivedLog`), answers the hash as the list explains (an
assumption of `recover`, `lookH_derivedLog_main` for the reading of a hashing) and runs the listed
verifier (`xverifyM_derived`). leanVM's escape inequality (`final_escape`) gives a record of term
at least one; a group without squeezes escapes with probability one, which the test's sparsity
excludes for `δ < 1`. The record is the decoder's reading of an input at its completion
(`mem_kinds_derivedLog`), and that reading is the one at the input's first forward `U` query
(`stepF_issue`). Its group hits on the pair within `groupStates` states (`termF_of_term`). At the
`U` query the answer lies in the known domain of `V` after the view of the record's keys (an alias,
`AliasStep`), or not, and then the forward completion is a trial (`TrialC`). Hence `recover`.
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
theorem mem_kinds_derivedLog {T : PermutationPair} {L : SplitLog} (hc : Consistent T L)
    (rd : Reading)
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

theorem getElem?_flatMap_callHalves (T : PermutationPair) :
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

theorem length_flatMap_callHalves (T : PermutationPair) (l : List KeccakState) :
    (l.flatMap (callHalves T)).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [callHalves, ih]; ring

/-! ## The inclusion -/

/-- **A group of a listed history that leaves a statement's doom, off the flags, is a trial's
step**: an alias at the forward `U` query of a challenge's edge, or a trial at its forward
completion; in the adversary's log, with records read with the cut at the query, or in the
referee's, with the cut at the adversary's log.

The statements are those of a family `S`, the doom the family's tests; the verifier `V` is the
one of a public input `i`; the referee `r` makes, among its calls, the listed run's, and its
verifier follows the duplex discipline; the main log holds the half queries of the calls of the
IV's string `s₀` and is read by `rdc ℓA.length`, a reading of a family that reads `s₀`, and only
`s₀`, at `S.iv`, whose readings agree below their cuts, and whose derived log answers the hash as
the list explains. The steps' records are `recA` in the adversary's log and `recR` in the
referee's, which at a new forward `U` query whose input is not a block input of `s₀` are the
decoder's with the cut at the query and at the adversary's log. -/
theorem recover (S : Stmts) {w : ℕ} {δ : ℝ≥0∞} (G : (i : S.In) → GroupTest (S.program i) w δ)
    (hδ : δ < 1) {T : PermutationPair} {ℓA : SplitLog} (hcA : Consistent T ℓA) (V : SeededVerifier)
    (i : S.In) (hVs : V.seed = S.seeds.seed (S.stmt i)) (hVp : V.program = S.program i)
    {hash : Bytes → Option Digest} {L : List Bytes} {π : Proof}
    (hacc : Accepted V hash (splitPerm T) π) {h h_e : List Ev}
    (hle : h_e <+: listedHistory V hash (splitPerm T) L π) (hbd : Boundary h)
    (hge : GroupEnd (S.program i) h h_e) (hDh : (G i).D T h) (hnDhe : ¬ (G i).D T h_e)
    (r : OracleComp PSpec Unit)
    (hsub : ∀ x ∈ listedCalls V hash L π T, x ∈ refereeCalls T r)
    (hdup : DuplexVm (verifierComp V.seed V.program π) []) (s₀ : Bytes)
    (hiv : ∀ y ∈ absorbCalls T.perm (s₀.length / rate) (Vector.replicate 25 0) s₀,
      (.fwd .u y, T.1 y) ∈ mainLog T r ℓA ∧ (.fwd .v (T.1 y), T.perm y) ∈ mainLog T r ℓA)
    (rdc : ℕ → Reading)
    (hrdc : ∀ c c' j m, j < c → j < c' → (rdc c).read j m = (rdc c').read j m)
    (hrdiv : ∀ c j m, (rdc c).read j m = some S.iv → m = s₀)
    (hrds : ∀ c j, (rdc c).read j s₀ = some S.iv)
    (hf : ¬ Flags (rdc ℓA.length).named (mainLog T r ℓA))
    (hlook : lookH (derivedLog (rdc ℓA.length) (mainLog T r ℓA)) = listedTable V.prog hash L)
    (recA : SplitLog → KeccakState → Compile.Rom.Shape)
    (recR : SplitLog → KeccakState → Compile.Rom.Shape)
    (hrecA : ∀ j x, j < ℓA.length → ℓA[j]? = some (.fwd .u x, T.1 x) →
      x ∉ absorbCalls T.perm (s₀.length / rate) (Vector.replicate 25 0) s₀ →
      recA (ℓA.take j) x = recAt S.seeds S.P (rdc j) (ℓA.take j) x)
    (hrecR : ∀ j x, (mainLog T r ℓA)[j]? = some (.fwd .u x, T.1 x) →
      x ∉ absorbCalls T.perm (s₀.length / rate) (Vector.replicate 25 0) s₀ →
      recR ((mainLog T r ℓA).take j) x =
        recAt S.seeds S.P (rdc ℓA.length) ((mainLog T r ℓA).take j) x) :
    StepEv (TrialSteps (anyTest S G) recA) T 0 ℓA ∨
      StepEv (TrialSteps (anyTest S G) recR) T ℓA.length (mainLog T r ℓA) := by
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
      hiv (c := c) hc'' hk'.le (ℓ' := Dd) (u := T.perm x) ?_
    rw [hxc]
    exact hterm
  -- the record at the issue, with any cut from the issue on below the adversary's log
  have hilt : i' < Lm.length := lt_trans hik' hk'
  have hrec : ∀ c, i' ≤ c → i' ≤ ℓA.length →
      recAt S.seeds S.P (rdc c) (Lm.take i') x = recAt S.seeds S.P rd (Lm.take i') x :=
    fun c h1 h2 ↦ by
      unfold recAt
      rw [derivedLog_cut rdc hrdc (Lm.take i') (cut := c) (cut' := ℓA.length)
        (by simp only [List.length_take]; omega) (by simp only [List.length_take]; omega)]
  set κ₀ := recAt S.seeds S.P rd (Lm.take i') x with hκ₀
  set K := recKeys (anyTest S G) κ₀
  have hLi : ∀ j, j ≤ ℓA.length → Lm.take j = ℓA.take j := fun j hj ↦ by
    rw [hL, mainLog, List.take_append_of_le_length hj]
  have hgetA : ∀ j (hj : j < ℓA.length), Lm[j]? = ℓA[j]? := fun j hj ↦ by
    rw [hL, mainLog, List.getElem?_append_left hj]
  have hgi : Lm[i']? = some (.fwd .u x, T.1 x) := by
    rw [List.getElem?_eq_getElem hilt, hei]
  have hgk : Lm[k']? = some (.fwd .v (T.1 x), T.perm x) := by
    rw [List.getElem?_eq_getElem hk', hek']
  have hrA : i' < ℓA.length → recA (ℓA.take i') x = κ₀ := fun hiA ↦ by
    rw [hrecA i' x hiA (by rw [← hgetA i' hiA]; exact hgi) hnotiv, ← hLi i' hiA.le,
      hrec i' le_rfl hiA.le]
  have hrR : recR (Lm.take i') x = κ₀ := hrecR i' x hgi hnotiv
  by_cases hal : T.1 x ∈ vDom (Lm.take i' ++ viewOf K T)
  · -- an alias at the issue
    by_cases hiA : i' < ℓA.length
    · left
      refine ⟨i', _, Nat.zero_le _, (hgetA i' hiA).symm.trans hgi, Or.inl ⟨x, rfl, ?_, ?_⟩⟩
      · show x ∉ uDom (ℓA.take i')
        rw [← hLi i' hiA.le]; exact hni
      · rw [hrA hiA, ← hLi i' hiA.le]
        exact hal
    · right
      refine ⟨i', _, by omega, hgi, Or.inl ⟨x, rfl, hni, ?_⟩⟩
      rw [hrR]
      exact hal
  · -- a trial at the completion
    have hm : T.1 x ∉ vDom (viewOf K T) := fun h ↦ hal (by
      rw [vDom_append_log]; exact List.mem_append_right _ h)
    by_cases hkA : k' < ℓA.length
    · left
      have hiA : i' < ℓA.length := lt_trans hik' hkA
      refine ⟨k', _, Nat.zero_le _, (hgetA k' hkA).symm.trans hgk,
        Or.inr ⟨T.1 x, rfl, ?_, i', x, ?_, ?_, ?_, ?_⟩⟩
      · show T.1 x ∉ vDom (ℓA.take k')
        rw [← hLi k' hkA.le]; exact hnk'
      · rw [List.getElem?_take_of_lt hik', ← hgetA i' hiA]; exact hgi
      · show x ∉ uDom ((ℓA.take k').take i')
        rw [List.take_take, Nat.min_eq_left hik'.le, ← hLi i' hiA.le]; exact hni
      · rw [List.take_take, Nat.min_eq_left hik'.le, hrA hiA]
        exact hm
      · rw [List.take_take, Nat.min_eq_left hik'.le, hrA hiA]
        exact hhit
    · right
      have hrR' : recR ((Lm.take k').take i') x = κ₀ := by
        rw [List.take_take, Nat.min_eq_left hik'.le]
        exact hrR
      refine ⟨k', _, by omega, hgk, Or.inr ⟨T.1 x, rfl, hnk', i', x, ?_, ?_, ?_, ?_⟩⟩
      · rw [List.getElem?_take_of_lt hik']; exact hgi
      · show x ∉ uDom ((Lm.take k').take i')
        rw [List.take_take, Nat.min_eq_left hik'.le]; exact hni
      · rw [hrR']; exact hm
      · rw [hrR']; exact hhit

end Recursion.Split
