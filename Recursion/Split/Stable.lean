/-
  Recursion.Split.Stable

  The record at the issue of a forward `U` query is the record leanVM's decoder gives its edge at
  its completion.
-/

import Recursion.Split.NoFail

/-!
# The record at the issue

The trials charge a forward `U` query at `x` with the record leanVM's decoder gives `x` on the
derived log before the query (`recAt`). The decoder reads the input `x` at its completion, on a
longer derived log. Off the flags both readings agree (`stepF_issue`):

* no hash entry added between the issue and the completion answers a digest that `x` refers to
  (`hEntriesBefore_issue`): each such digest is a pointer at the issue, and a new forward `V`
  answer equal to a pointer is flagged. So the seed recognition (`rootAt_issue`) and the words of
  the roots `x` completes (`consume_issue`) are the same;
* no permutation entry added in between has an output with the capacity of `x` (flagged at its
  `V` answer, which meets `x` in the known domain of `U`), so the decoding at that capacity is the
  same (`info_issue`).

A root straddling a forced permutation is a pointer because the decoding in the middle of a
commitment was set by the permutation before `x`, whose last slot holds the root's first half
(`half_of_info`, `straddleRoot_of_half`).
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom LeanVM.Rpm LeanVM.Protocol.EndToEnd.Sound

attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## The middle of a commitment -/

theorem consume_half {W : Digest → ℕ → ℕ → Word} :
    ∀ (ps : List (E × ℕ)) (h : List Ev) (pos : Pos) {h' : List Ev} {ht w : ℕ}
      {k : VerifierProgram Bool} {x₀ : E}, ps ≠ [] →
      consume W h pos ps = .done h' (.half ht w k x₀) → ps.getLast? = some (x₀, 1)
  | [], _, _, _, _, _, _, _, hne, _ => absurd rfl hne
  | (x, tag) :: rest, h, .node p, h', ht, w, k, x₀, _, hc => by
    simp only [consume] at hc
    split at hc
    · split at hc
      · rcases rest with _ | ⟨b, rest⟩
        · simp [consume] at hc
        · have := consume_half (b :: rest) _ _ (by simp) hc
          rw [List.getLast?_cons_cons]; exact this
      · cases hc
    · split at hc
      · rename_i htag
        rcases rest with _ | ⟨b, rest⟩
        · simp only [consume, Cons.done.injEq, Pos.half.injEq] at hc
          obtain ⟨-, -, -, -, rfl⟩ := hc
          simp [htag]
        · have := consume_half (b :: rest) _ _ (by simp) hc
          rw [List.getLast?_cons_cons]; exact this
      · cases hc
    · split at hc <;> cases hc
    · cases hc
  | (x, tag) :: rest, h, .half ht' w' k' x₀', h', ht, w, k, x₀, _, hc => by
    simp only [consume] at hc
    split at hc
    · split at hc
      · rcases rest with _ | ⟨b, rest⟩
        · simp [consume] at hc
        · have := consume_half (b :: rest) _ _ (by simp) hc
          rw [List.getLast?_cons_cons]; exact this
      · cases hc
    · cases hc

theorem getLast?_parsePending {t : KeccakState} (h4 : (parsePending t).length = 4) :
    (parsePending t).getLast? = some (slotE t 3, (slotTag t 3).toNat) := by
  have hl : ((List.range 4).takeWhile fun i ↦ slotTag t i ≠ 0).length = 4 := by
    simpa [parsePending] using h4
  have htw : ((List.range 4).takeWhile fun i ↦ slotTag t i ≠ 0) = List.range 4 := by
    have hpre := List.takeWhile_prefix (fun i ↦ decide (slotTag t i ≠ 0)) (l := List.range 4)
    exact hpre.eq_of_length (by simpa using hl)
  rw [parsePending, htw]
  simp [List.range_succ]

/-- **A decoding in the middle of a commitment** was set by an input whose last slot is the root's
first half. -/
theorem half_of_stepF {X : Type} {σ : Seeds X} {P : VerifierProgram Bool} {ℓ : Log} {δ : Dec}
    {t u : KeccakState} {h : List Ev} {ht w : ℕ} {k : VerifierProgram Bool} {x₀ : E}
    (hs : (stepF σ P ℓ δ t).2 u = some (h, .half ht w k x₀)) :
    slotE t 3 = x₀ ∧ slotTag t 3 = 1 := by
  unfold stepF at hs
  split at hs
  · unfold rootStep at hs; split at hs <;> simp at hs
  · split at hs
    · rename_i h₀ pos₀ _
      generalize hcons : consume (extract (lookH ℓ)) h₀ pos₀ (parsePending t) = cs at hs
      rcases cs with ⟨h₁, pos₁⟩ | ⟨h₁, b, k₁, n⟩ | _
      · rcases pos₁ with p₁ | ⟨ht₁, w₁, k₁, x₁⟩
        · simp only [decodeAt] at hs
          split at hs <;> first | (simp [forced] at hs; split at hs <;> simp at hs) | simp at hs
        · simp only [decodeAt] at hs
          split at hs
          · rename_i h4
            simp only [Option.some.injEq, Prod.mk.injEq, Pos.half.injEq] at hs
            obtain ⟨-, -, -, -, rfl⟩ := hs
            have hl := consume_half _ _ _ (by intro h0; rw [h0] at h4; simp at h4) hcons
            rw [getLast?_parsePending h4, Option.some.injEq, Prod.mk.injEq] at hl
            refine ⟨hl.1, ?_⟩
            have := hl.2
            exact UInt64.toNat_inj.mp (by rw [this]; rfl)
          · simp at hs
      · simp [decodeAt] at hs
      · simp [decodeAt] at hs
    · simp at hs

/-- The entry that set a decoding of the derived log. -/
theorem info_setter {X : Type} {σ : Seeds X} {P : VerifierProgram Bool} :
    ∀ (ℓ : Log) {c : Fin 9 → UInt64} {inf : Info}, (decode σ P ℓ).info c = some inf →
      ∃ s u, .inr (s, u) ∈ ℓ ∧ capOf u = c ∧ HalfOk s inf := by
  intro ℓ
  induction ℓ using List.reverseRecOn with
  | nil => intro c inf h; simp [decode, decodeAux, Dec.init] at h
  | append_singleton ℓ e ih =>
    intro c inf h
    rcases e with p | ⟨s, u⟩
    · rw [decode_append_inl] at h
      obtain ⟨s', u', hm, hc, hh⟩ := ih h
      exact ⟨s', u', List.mem_append_left _ hm, hc, hh⟩
    · rw [info_decode_append_inr] at h
      by_cases hcu : c = capOf u
      · subst hcu
        rcases ho : (stepF σ P ℓ (decode σ P ℓ) s).2 u with _ | j
        · rw [ho] at h
          obtain ⟨s', u', hm, hc, hh⟩ := ih h
          exact ⟨s', u', List.mem_append_left _ hm, hc, hh⟩
        · rw [ho, setInfo_self, Option.some.injEq] at h
          subst h
          refine ⟨s, u, by simp, rfl, fun ht w k x₀ hx ↦ ?_⟩
          obtain ⟨h₁, p₁⟩ := j
          simp only at hx
          subst hx
          exact half_of_stepF ho
      · rw [setInfo_of_ne _ hcu] at h
        obtain ⟨s', u', hm, hc, hh⟩ := ih h
        exact ⟨s', u', List.mem_append_left _ hm, hc, hh⟩

/-! ## Permutation entries with one capacity -/

/-- Off the flags two permutation entries of the derived log whose outputs share a capacity are
one entry. -/
theorem rightOf_capOf_inj {T : Tables} {L : SplitLog} (hc : Consistent T L) (hf : ¬ Flags L)
    {n : ℕ} {cut : ℕ} {iv : Bytes} {s u s' u' : KeccakState}
    (h1 : (s, u) ∈ rightOf (derivedLog cut iv (L.take n)))
    (h2 : (s', u') ∈ rightOf (derivedLog cut iv (L.take n))) (hcap : capOf u = capOf u') :
    s = s' ∧ u = u' := by
  have hcn := hc.take n
  have hfn := flags_take hf n
  obtain ⟨hf1, rfl⟩ := (mem_rightOf_derivedLog hcn cut iv).mp h1
  obtain ⟨hf2, rfl⟩ := (mem_rightOf_derivedLog hcn cut iv).mp h2
  obtain ⟨-, k, -, hk, -, -, hek, hnk⟩ := fwdEdge_issue hcn hf1
  obtain ⟨-, k', -, hk', -, -, hek', hnk'⟩ := fwdEdge_issue hcn hf2
  have := fwdV_cap8_inj hfn hk hk' hek hek' hnk hnk' (cap8_of_capOf hcap)
  subst this
  rw [hek] at hek'
  simp only [Prod.mk.injEq, HalfQuery.fwd.injEq, true_and] at hek'
  have := T.1.injective hek'.1
  subst this
  exact ⟨rfl, rfl⟩

theorem predIn_of_mem {T : Tables} {L : SplitLog} (hc : Consistent T L) (hf : ¬ Flags L)
    {n : ℕ} {cut : ℕ} {iv : Bytes} {s u t : KeccakState}
    (h : (s, u) ∈ rightOf (derivedLog cut iv (L.take n))) (hcap : capOf u = capOf t) :
    predIn (derivedLog cut iv (L.take n)) t = some s := by
  unfold predIn
  rcases hf' : (rightOf (derivedLog cut iv (L.take n))).find? (fun e ↦ decide (capOf e.2 = capOf t))
    with _ | ⟨s', u'⟩
  · rw [List.find?_eq_none] at hf'
    exact absurd (by simpa using hcap) (hf' _ h)
  · have hm := List.mem_of_find?_eq_some hf'
    have hp : capOf u' = capOf t := by simpa using List.find?_some hf'
    obtain ⟨rfl, -⟩ := rightOf_capOf_inj hc hf hm h (hp.trans hcap.symm)
    rw [hf']; rfl

theorem straddleRoot_congr {ℓ₁ ℓ₂ : Log} (h : rightOf ℓ₁ = rightOf ℓ₂) (t : KeccakState) :
    straddleRoot ℓ₁ t = straddleRoot ℓ₂ t := by
  simp only [straddleRoot, predIn, h]

/-- **A straddled root is the one before the input.** -/
theorem straddleRoot_of_half {T : Tables} {L : SplitLog} (hc : Consistent T L) (hf : ¬ Flags L)
    {n : ℕ} {cut : ℕ} {iv : Bytes} {t : KeccakState} {h : List Ev} {ht w : ℕ}
    {k : VerifierProgram Bool} {x₀ : E}
    (hinfo : (decode leanVmSeeds anyProgram (derivedLog cut iv (L.take n))).info (capOf t) =
      some (h, .half ht w k x₀))
    (htag : slotTag t 0 = 1) {r : Digest} (hr : digestFromHalves (x₀, slotE t 0) = some r) :
    straddleRoot (derivedLog cut iv (L.take n)) t = some r := by
  obtain ⟨s, u, hm, hcu, hh⟩ := info_setter _ hinfo
  obtain ⟨hs3, hst⟩ := hh ht w k x₀ rfl
  have hmr : (s, u) ∈ rightOf (derivedLog cut iv (L.take n)) := by
    simp only [rightOf, List.mem_filterMap]; exact ⟨_, hm, rfl⟩
  unfold straddleRoot
  rw [predIn_of_mem hc hf hmr hcu]
  simp [hst, htag, hs3, hr]

/-! ## The roots of the waiting slots -/

theorem mem_rootsList {l : List (E × ℕ)} {r : Digest} :
    r ∈ rootsList l → ∃ (j : ℕ) (hj : j + 1 < l.length), l[j].2 = 1 ∧ l[j + 1].2 = 1 ∧
      digestFromHalves (l[j].1, l[j + 1].1) = some r := by
  intro hr
  simp only [rootsList, List.mem_filterMap] at hr
  obtain ⟨⟨a, b⟩, hab, hr⟩ := hr
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hab
  simp only [List.length_zip, List.length_tail] at hj
  rw [List.getElem_zip] at hje
  simp only [Prod.mk.injEq] at hje
  obtain ⟨rfl, rfl⟩ := hje
  split at hr
  · rename_i htag
    refine ⟨j, by omega, htag.1, ?_, ?_⟩
    · simpa [List.getElem_tail] using htag.2
    · simpa [List.getElem_tail] using hr
  · cases hr

theorem getElem_parsePending (t : KeccakState) {j : ℕ} (hj : j < (parsePending t).length) :
    (parsePending t)[j] = (slotE t j, (slotTag t j).toNat) := by
  have hj' : j < ((List.range 4).takeWhile fun i ↦ slotTag t i ≠ 0).length := by
    simpa [parsePending] using hj
  have hpre := List.takeWhile_prefix (fun i ↦ decide (slotTag t i ≠ 0)) (l := List.range 4)
  have hget : ((List.range 4).takeWhile fun i ↦ slotTag t i ≠ 0)[j] = j := by
    rw [hpre.getElem hj']
    simp
  simp only [parsePending, List.getElem_map, hget]

theorem toNat_eq_one {a : UInt64} (h : a.toNat = 1) : a = 1 := UInt64.toNat_inj.mp h

/-- **The roots an input completes**: those of its adjacent slots, and the root straddling the
permutation before it. -/
theorem roots_of_pending {t : KeccakState} {pos : Pos} {r : Digest}
    (hr : r ∈ rootsList (prePos pos ++ parsePending t)) :
    (∃ i < 3, pairRoot t i = some r) ∨ ∃ ht w k x₀, pos = .half ht w k x₀ ∧ slotTag t 0 = 1 ∧
      digestFromHalves (x₀, slotE t 0) = some r := by
  have hlen : (parsePending t).length ≤ 4 := by
    simp only [parsePending, List.length_map]
    exact (List.takeWhile_prefix _).length_le.trans (by simp)
  have hpair : ∀ (j : ℕ) (hj : j + 1 < (parsePending t).length),
      (parsePending t)[j].2 = 1 → (parsePending t)[j + 1].2 = 1 →
        digestFromHalves ((parsePending t)[j].1, (parsePending t)[j + 1].1) = some r →
          ∃ i < 3, pairRoot t i = some r := by
    intro j hj h1 h2 h3
    simp only [getElem_parsePending] at h1 h2 h3
    refine ⟨j, by omega, ?_⟩
    simp [pairRoot, toNat_eq_one h1, toNat_eq_one h2, h3]
  rcases pos with p | ⟨ht, w, k, x₀⟩
  · simp only [prePos, List.nil_append] at hr
    obtain ⟨j, hj, h1, h2, h3⟩ := mem_rootsList hr
    exact Or.inl (hpair j hj h1 h2 h3)
  · simp only [prePos, List.singleton_append] at hr
    obtain ⟨j, hj, h1, h2, h3⟩ := mem_rootsList hr
    cases j with
    | zero =>
      right
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2 h3
      have h0 : 0 < (parsePending t).length := by simp at hj; omega
      rw [getElem_parsePending t h0] at h2 h3
      exact ⟨ht, w, k, x₀, rfl, toNat_eq_one h2, h3⟩
    | succ j =>
      left
      simp only [List.getElem_cons_succ] at h1 h2 h3
      exact hpair j (by simp at hj; omega) h1 h2 h3

/-! ## One step of the derived log -/

/-- **The entries one query adds to the derived log**: none, or the forward edge it completes,
followed by the hash entry of the path it adds. -/
theorem derivedLog_step {T : Tables} {L : SplitLog} (hc : Consistent T L) (cut : ℕ) (iv : Bytes)
    {n : ℕ} (hn : n < L.length) :
    derivedLog cut iv (L.take (n + 1)) = derivedLog cut iv (L.take n) ∨
      ∃ x, edgeSem T (L.take n) L[n] = some (.forward x, T.perm x) ∧
        (derivedLog cut iv (L.take (n + 1)) =
            derivedLog cut iv (L.take n) ++ [.inr (x, T.perm x)] ∨
          ∃ s' bs' m', newPath (replayAt L n) (replayAt L (n + 1)) = some (s', bs') ∧
            keccakUnpadded bs' = some m' ∧
            derivedLog cut iv (L.take (n + 1)) =
              derivedLog cut iv (L.take n) ++ [.inr (x, T.perm x), .inl (m', laneDigest s')]) := by
  have hc' : Consistent T (L.take n ++ [L[n]]) := by
    rw [← List.take_succ_eq_append_getElem hn]; exact hc.take _
  have hlen : (L.take n).length = n := by simp; omega
  rw [List.take_succ_eq_append_getElem hn, derivedLog_append, edge_dstates hc',
    replayAt_eq cut iv L n, hlen]
  rcases hed : edgeSem T (L.take n) L[n] with _ | ⟨q, y⟩
  · left; simp
  · rcases q with x | y'
    · have hy : y = T.perm x := by
        have := (edgeSem_pair hc' hed).1
        simpa [edgePair] using this
      subst hy
      right
      refine ⟨x, rfl, ?_⟩
      have hR' : (replayAt L n).step (.forward x, T.perm x) = replayAt L (n + 1) := by
        rw [replayAt_succ hc hn, hed]
      simp only [hR', edgeEntries]
      rcases hnp : newPath (replayAt L n) (replayAt L (n + 1)) with _ | ⟨s', bs'⟩
      · left; simp
      · rcases hun : keccakUnpadded bs' with _ | m'
        · left; simp [hun]
        · by_cases hcut : n < cut ∨ m' = iv
          · right; exact ⟨s', bs', m', rfl, hun, by simp [hun, hcut]⟩
          · left; simp [hun, hcut]
    · left; simp [edgeEntries]

/-- A forward `U` query completes no forward edge. -/
theorem edgeSem_fwdU_not_forward {T : Tables} {ℓ : SplitLog} {x a y z : KeccakState} :
    edgeSem T ℓ (.fwd .u x, a) ≠ some (.forward y, z) := by
  simp only [edgeSem]
  split <;> simp

/-- **No hash entry after the issue answers a pointer of the issue.** -/
theorem hEntriesBefore_issue {T : Tables} {L : SplitLog} (hc : Consistent T L) (hf : ¬ Flags L)
    {i : ℕ} (hi : i < L.length) {x a : KeccakState} (hei : L[i] = (.fwd .u x, a)) (cut : ℕ)
    (iv : Bytes) {r : Digest} (hr : r ∈ ptrs (L.take i) x) :
    ∀ n, i ≤ n → n ≤ L.length →
      HEntriesBefore (derivedLog cut iv (L.take n)) r (derivedLog cut iv (L.take i)).length := by
  intro n hin
  induction n, hin using Nat.le_induction with
  | base => intro _ p hp _ _; exact hp
  | succ n hin ih =>
    intro hn
    have hnl : n < L.length := by omega
    have ih' := ih (by omega)
    rcases derivedLog_step hc cut iv hnl with h | ⟨x', hed, h | ⟨s', bs', m', hnp, hun, h⟩⟩
    · rw [h]; exact ih'
    · rw [h]
      intro p hp m hpe
      rcases Nat.lt_or_ge p (derivedLog cut iv (L.take n)).length with hpl | hpl
      · rw [List.getElem_append_left hpl] at hpe; exact ih' p hpl m hpe
      · simp at hp
        have : p = (derivedLog cut iv (L.take n)).length := by omega
        subst this
        simp at hpe
    · rw [h]
      intro p hp m hpe
      rcases Nat.lt_or_ge p (derivedLog cut iv (L.take n)).length with hpl | hpl
      · rw [List.getElem_append_left hpl] at hpe; exact ih' p hpl m hpe
      · exfalso
        simp at hp
        rcases (show p = (derivedLog cut iv (L.take n)).length ∨
            p = (derivedLog cut iv (L.take n)).length + 1 by omega) with rfl | rfl
        · simp at hpe
        · have hpe' : (Sum.inl (m', laneDigest s') : Entry) = Sum.inl (m, r) := by
            rw [← hpe, List.getElem_append_right (by omega)]; simp
          simp only [Sum.inl.injEq, Prod.mk.injEq] at hpe'
          obtain ⟨-, hrd⟩ := hpe'
          have hni : n ≠ i := by
            rintro rfl
            rw [hei] at hed
            exact edgeSem_fwdU_not_forward hed
          have hA := atCompletion hc hf hnl hed
          obtain ⟨x₁, hed₁, s₁, bs₁, _, hp₁⟩ := newPath_fwd hc hnl hnp
          rw [hed] at hed₁
          have hx₁ := Option.some.inj hed₁
          simp only [Prod.mk.injEq, Common.PermutationQuery.forward.injEq] at hx₁
          obtain ⟨rfl, -⟩ := hx₁
          simp only [Prod.mk.injEq] at hp₁
          obtain ⟨rfl, -⟩ := hp₁
          apply hA.noflag
          right
          simp only [digSet, List.mem_cons, List.mem_append]
          right; left
          rw [hrd]
          exact ptrs_sub_allPtrs (by omega) hnl.le hei r hr

/-- **The decoding at the capacity of the issued input is the one at its issue.** -/
theorem info_issue {T : Tables} {L : SplitLog} (hc : Consistent T L) (hf : ¬ Flags L)
    {i : ℕ} (hi : i < L.length) {x a : KeccakState} (hei : L[i] = (.fwd .u x, a)) (cut : ℕ)
    (iv : Bytes) :
    ∀ n, i ≤ n → n ≤ L.length →
      (decode leanVmSeeds anyProgram (derivedLog cut iv (L.take n))).info (capOf x) =
        (decode leanVmSeeds anyProgram (derivedLog cut iv (L.take i))).info (capOf x) := by
  have hxu : ∀ n, i < n → n ≤ L.length → x ∈ uDom (L.take n) := fun n hn hnl ↦
    mem_uDom_take_of_lt hn (by omega) (by rw [hei]; rfl)
  intro n hin
  induction n, hin using Nat.le_induction with
  | base => intro _; rfl
  | succ n hin ih =>
    intro hn
    have hnl : n < L.length := by omega
    have ih' := ih (by omega)
    have hne : ∀ {x'}, edgeSem T (L.take n) L[n] = some (.forward x', T.perm x') →
        capOf (T.perm x') ≠ capOf x := by
      intro x' hed hcap
      have hni : n ≠ i := by
        rintro rfl
        rw [hei] at hed
        exact edgeSem_fwdU_not_forward hed
      have hA := atCompletion hc hf hnl hed
      apply hA.noflag
      left
      simp only [capSet, List.mem_cons, List.mem_append, List.mem_map]
      exact Or.inr (Or.inl ⟨x, hxu n (by omega) hnl.le, (cap8_of_capOf hcap).symm⟩)
    rcases derivedLog_step hc cut iv hnl with h | ⟨x', hed, h | ⟨s', bs', m', hnp, hun, h⟩⟩
    · rw [h]; exact ih'
    · rw [h, info_decode_append_inr, setInfo_of_ne _ (Ne.symm (hne hed))]; exact ih'
    · rw [h, show ∀ (A : Log) (b c : Entry), A ++ [b, c] = (A ++ [b]) ++ [c] from
        fun _ _ _ ↦ by simp, decode_append_inl, info_decode_append_inr,
        setInfo_of_ne _ (Ne.symm (hne hed))]
      exact ih'

/-! ## The record at the issue -/

theorem answered_mono {H H' : Bytes → Option Digest} (hH : ∀ x v, H x = some v → H' x = some v)
    {σ : Seed} {ds : List Digest} (h : Answered H σ ds) : Answered H' σ ds :=
  ⟨h.1, fun i hi ↦ by obtain ⟨f, hf, hv⟩ := h.2 i hi; exact ⟨f, hf, hH _ _ hv⟩⟩

theorem derivedLog_take_length {L : SplitLog} {cut : ℕ} {iv : Bytes} {i k : ℕ}
    (hik : i ≤ k) :
    (derivedLog cut iv (L.take k)).take (derivedLog cut iv (L.take i)).length =
      derivedLog cut iv (L.take i) :=
  (List.prefix_iff_eq_take.mp (derivedLog_prefix cut iv (List.take_prefix_take_left hik))).symm

theorem lookH_issue {T : Tables} {L : SplitLog} (hc : Consistent T L) (hf : ¬ Flags L)
    {i : ℕ} (hi : i < L.length) {x a : KeccakState} (hei : L[i] = (.fwd .u x, a)) (cut : ℕ)
    (iv : Bytes) {k : ℕ} (hik : i ≤ k) (hk : k ≤ L.length) {r : Digest}
    (hr : r ∈ ptrs (L.take i) x) {m : Bytes}
    (h : lookH (derivedLog cut iv (L.take k)) m = some r) :
    lookH (derivedLog cut iv (L.take i)) m = some r := by
  obtain ⟨p, hp, hpe, hn⟩ := (lookH_eq_some_iff _ m r).mp h
  have hpi := hEntriesBefore_issue hc hf hi hei cut iv hr k hik hk p hp m hpe
  have := lookH_take_of_first hp hpe hn hpi
  rwa [derivedLog_take_length hik] at this

/-- **The seed recognition at the issue.** -/
theorem rootAt_issue {T : Tables} {L : SplitLog} (hc : Consistent T L) (hf : ¬ Flags L)
    {i : ℕ} (hi : i < L.length) {x a : KeccakState} (hei : L[i] = (.fwd .u x, a)) (cut : ℕ)
    (iv : Bytes) {k : ℕ} (hik : i ≤ k) (hk : k ≤ L.length) :
    rootAt leanVmSeeds (derivedLog cut iv (L.take k)) x =
      rootAt leanVmSeeds (derivedLog cut iv (L.take i)) x := by
  classical
  have hmono : ∀ y v, lookH (derivedLog cut iv (L.take i)) y = some v →
      lookH (derivedLog cut iv (L.take k)) y = some v := fun y v hv ↦
    lookH_of_prefix (derivedLog_prefix cut iv (List.take_prefix_take_left hik)) hv
  have hinj := answersInj_lookH (noFail_derivedLog (hc.take k) (flags_take hf k) cut iv)
  have hback : ∀ x' ds, Answered (lookH (derivedLog cut iv (L.take k))) (leanVmSeeds.seed x') ds →
      (leanVmSeeds.seed x').fin ds = x →
        Answered (lookH (derivedLog cut iv (L.take i))) (leanVmSeeds.seed x') ds := by
    intro x' ds hans hfin
    refine ⟨hans.1, fun j hj ↦ ?_⟩
    obtain ⟨f, hf', hv⟩ := hans.2 j hj
    refine ⟨f, hf', lookH_issue hc hf hi hei cut iv hik hk ?_ hv⟩
    rcases leanVmSeeds.refs x' ds hans.1 j hj with hl | ⟨j', f', -, -, o, ho, -⟩
    · rw [← hl, hfin]
      exact List.mem_append_right _ List.mem_cons_self
    · simp [leanVmSeeds] at ho
  unfold rootAt
  by_cases hk' : ∃ x' ds, Answered (lookH (derivedLog cut iv (L.take k))) (leanVmSeeds.seed x') ds ∧
      (leanVmSeeds.seed x').fin ds = x
  · have hi' : ∃ x' ds, Answered (lookH (derivedLog cut iv (L.take i))) (leanVmSeeds.seed x') ds ∧
        (leanVmSeeds.seed x').fin ds = x := by
      obtain ⟨x', ds, hans, hfin⟩ := hk'
      exact ⟨x', ds, hback x' ds hans hfin, hfin⟩
    rw [dite_eq_left_of_eq_true (eq_true hk'), dite_eq_left_of_eq_true (eq_true hi')]
    congr 1
    obtain ⟨ds₁, ha₁, hf₁⟩ := hk'.choose_spec
    obtain ⟨ds₂, ha₂, hf₂⟩ := hi'.choose_spec
    exact leanVmSeeds.inj _ hinj _ _ ds₁ ds₂ ha₁ (answered_mono hmono ha₂) (hf₁.trans hf₂.symm)
  · have hi' : ¬ ∃ x' ds, Answered (lookH (derivedLog cut iv (L.take i))) (leanVmSeeds.seed x') ds ∧
        (leanVmSeeds.seed x').fin ds = x := by
      rintro ⟨x', ds, hans, hfin⟩
      exact hk' ⟨x', ds, answered_mono hmono hans, hfin⟩
    rw [dite_eq_right_of_eq_false (eq_false hk'), dite_eq_right_of_eq_false (eq_false hi')]

/-- **The words of the roots the issued input completes are the ones at its issue.** -/
theorem consume_issue {T : Tables} {L : SplitLog} (hc : Consistent T L) (hf : ¬ Flags L)
    {i : ℕ} (hi : i < L.length) {x a : KeccakState} (hei : L[i] = (.fwd .u x, a)) (cut : ℕ)
    (iv : Bytes) {k : ℕ} (hik : i ≤ k) (hk : k ≤ L.length) {h : List Ev} {pos : Pos}
    (hinfo : (decode leanVmSeeds anyProgram (derivedLog cut iv (L.take i))).info (capOf x) =
      some (h, pos)) :
    consume (extract (lookH (derivedLog cut iv (L.take i)))) h pos (parsePending x) =
      consume (extract (lookH (derivedLog cut iv (L.take k)))) h pos (parsePending x) := by
  refine consume_congr _ _ _ fun r hr ht w ↦ ?_
  have hptr : r ∈ ptrs (L.take i) x := by
    rcases roots_of_pending hr with ⟨i', hi', hpr⟩ | ⟨ht', w', k', x₀, rfl, htag, hdr⟩
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_filterMap.mpr ⟨i', List.mem_range.mpr hi', hpr⟩)))
    · have hst := straddleRoot_of_half hc hf hinfo htag hdr
      refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ ?_))
      rw [show (dstates 0 [] (L.take i)).log = derivedLog 0 [] (L.take i) from rfl,
        straddleRoot_congr (rightOf_derivedLog_indep (hc.take i) 0 cut [] iv), hst]
      exact List.mem_singleton_self _
  have hfk := noFail_derivedLog (hc.take k) (flags_take hf k) cut iv
  have := extract_take_eq hfk (hEntriesBefore_issue hc hf hi hei cut iv hptr k hik hk) ht w
  rwa [derivedLog_take_length hik] at this

/-- **The record at the issue is the record at any later point**, off the flags: leanVM's decoder
reads the issued input the same on the derived log before the query and on any longer one. -/
theorem stepF_issue {T : Tables} {L : SplitLog} (hc : Consistent T L) (hf : ¬ Flags L)
    {i : ℕ} (hi : i < L.length) {x a : KeccakState} (hei : L[i] = (.fwd .u x, a)) (cut : ℕ)
    (iv : Bytes) {k : ℕ} (hik : i ≤ k) (hk : k ≤ L.length) :
    stepF leanVmSeeds anyProgram (derivedLog cut iv (L.take k))
        (decode leanVmSeeds anyProgram (derivedLog cut iv (L.take k))) x =
      stepF leanVmSeeds anyProgram (derivedLog cut iv (L.take i))
        (decode leanVmSeeds anyProgram (derivedLog cut iv (L.take i))) x := by
  unfold stepF
  rw [rootAt_issue hc hf hi hei cut iv hik hk, info_issue hc hf hi hei cut iv k hik hk]
  split
  · rfl
  · split
    · rename_i h pos hinfo
      rw [consume_issue hc hf hi hei cut iv hik hk hinfo]
    · rfl

end Recursion.Split
