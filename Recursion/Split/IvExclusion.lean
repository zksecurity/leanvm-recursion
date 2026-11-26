/-
  Recursion.Split.IvExclusion

  No record of a group that can leave a statement's doom is at a block input of the IV's string.
-/

import Recursion.Split.Stable
import Recursion.Split.Fuel

/-!
# The IV's calls charge no trial

The referee hashes the IV's string `s₀` over `V ∘ U` before it seeds the transcript: for leanVM's
verifier the program's IV input, for the salted verifier the salt's string, whose digest is the
seed. Its calls are the block inputs `x c` of `s₀` (`absorbCalls`), a chain from the zero state.
Off the flags no record of term at least one, for a doom that holds only past the roots of
statements seeded by the IV, is at one of them (`ivCall_term_zero`):

* the decoder reads a block input only through the chain: the first block has zero capacity, so
  no permutation entry sets its decoding; each later block continues the capacity of the previous
  block's output only (`ivCall_desc`). So any decoding of the chain descends from the first block
  read as a seed, and its histories extend that statement's root;
* a record of term at least one has a history past the root of a statement, so the first block is
  the seed input of that statement. Its first four lanes are then the IV, the digest the derived
  log records for `s₀`, the output of the chain's last block; but they are a pointer at the issue
  of the first block, which comes before the last block's answer, and the flags compare them.
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom LeanVM.Rpm LeanVM.Protocol.EndToEnd.Sound
open scoped ENNReal

attribute [local irreducible] instFintypeDigest instFintypeKState

variable {X : Type} {σ : Seeds X} {P : VerifierProgram Bool}

/-! ## Histories only grow in the decoder -/

theorem settle_prefix : ∀ {h : List Ev} {p : VerifierProgram Bool} {h' : List Ev}
    {p' : VerifierProgram Bool}, settle h p = some (h', p') → h <+: h'
  | h, .query i ps k, h', p', hs => by
    simp only [settle] at hs
    split at hs
    · exact (List.prefix_append _ _).trans (settle_prefix hs)
    · cases hs
  | h, .ret _, _, _, hs | h, .fail, _, _, hs | h, .read _, _, _, hs | h, .sample _, _, _, hs
  | h, .grind _ _, _, _, hs | h, .commit _ _ _, _, _, hs => by
    simp only [settle, Option.some.injEq, Prod.mk.injEq] at hs
    rw [← hs.1]

theorem consume_prefix {W : Digest → ℕ → ℕ → Word} :
    ∀ (ps : List (E × ℕ)) (h : List Ev) (pos : Pos),
      (∀ h' pos', consume W h pos ps = .done h' pos' → h <+: h') ∧
        ∀ h' b k n, consume W h pos ps = .grd h' b k n → h <+: h'
  | [], h, pos => ⟨fun h' pos' hc ↦ (by simp [consume] at hc; rw [hc.1]),
      fun _ _ _ _ hc ↦ (by simp [consume] at hc)⟩
  | (x, tag) :: rest, h, .node p => by
    simp only [consume]
    split
    · rename_i h1 k hs
      split
      · obtain ⟨h1', h2'⟩ := consume_prefix rest (h1 ++ [Ev.read x]) (.node (k x))
        exact ⟨fun h' pos' hc ↦ ((settle_prefix hs).trans (List.prefix_append _ _)).trans
          (h1' h' pos' hc), fun h' b k n hc ↦ ((settle_prefix hs).trans
          (List.prefix_append _ _)).trans (h2' h' b k n hc)⟩
      · exact ⟨fun _ _ hc ↦ (by cases hc), fun _ _ _ _ hc ↦ (by cases hc)⟩
    · rename_i h1 ht w k hs
      split
      · obtain ⟨h1', h2'⟩ := consume_prefix rest h1 (.half ht w k x)
        exact ⟨fun h' pos' hc ↦ (settle_prefix hs).trans (h1' h' pos' hc),
          fun h' b k n hc ↦ (settle_prefix hs).trans (h2' h' b k n hc)⟩
      · exact ⟨fun _ _ hc ↦ (by cases hc), fun _ _ _ _ hc ↦ (by cases hc)⟩
    · rename_i h1 b k hs
      split
      · refine ⟨fun _ _ hc ↦ (by cases hc), fun h' b' k' n hc ↦ ?_⟩
        simp only [Cons.grd.injEq] at hc
        rw [← hc.1]; exact settle_prefix hs
      · exact ⟨fun _ _ hc ↦ (by cases hc), fun _ _ _ _ hc ↦ (by cases hc)⟩
    · exact ⟨fun _ _ hc ↦ (by cases hc), fun _ _ _ _ hc ↦ (by cases hc)⟩
  | (x, tag) :: rest, h, .half ht w k x₀ => by
    simp only [consume]
    split
    · split
      · rename_i r _
        obtain ⟨h1', h2'⟩ := consume_prefix rest (h ++ [Ev.commit ht w (W r ht w)]) (.node k)
        exact ⟨fun h' pos' hc ↦ (List.prefix_append _ _).trans (h1' h' pos' hc),
          fun h' b k n hc ↦ (List.prefix_append _ _).trans (h2' h' b k n hc)⟩
      · exact ⟨fun _ _ hc ↦ (by cases hc), fun _ _ _ _ hc ↦ (by cases hc)⟩
    · exact ⟨fun _ _ hc ↦ (by cases hc), fun _ _ _ _ hc ↦ (by cases hc)⟩

/-- The history of a shape, if it has one. -/
def shapeHist : Compile.Rom.Shape → Option (List Ev)
  | .none => none
  | .st h _ _ => some h
  | .sq h _ => some h

/-- **What the decoder reads from a decoding extends its history**: the record and the decoding
of the output. -/
theorem decodeAt_prefix {W : Digest → ℕ → ℕ → Word} {h₀ : List Ev} {pos₀ : Pos}
    {ps : List (E × ℕ)} :
    (∀ h, shapeHist (decodeAt (consume W h₀ pos₀ ps) ps).1 = some h → h₀ <+: h) ∧
      ∀ u inf, (decodeAt (consume W h₀ pos₀ ps) ps).2 u = some inf → h₀ <+: inf.1 := by
  obtain ⟨hd, hg⟩ := consume_prefix (W := W) ps h₀ pos₀
  generalize hc : consume W h₀ pos₀ ps = cs
  rcases cs with ⟨h₁, pos₁⟩ | ⟨h₁, b, k, n⟩ | _
  · have h01 := hd h₁ pos₁ hc
    rcases pos₁ with p | ⟨ht, w, k, x₀⟩
    · simp only [decodeAt]
      rcases hs : settle h₁ p with _ | ⟨h2, q⟩
      · simp [shapeHist]
      · have h12 := settle_prefix hs
        have hforced : ∀ q' : VerifierProgram Bool,
            (∀ h, shapeHist (forced h2 q' ps).1 = some h → h₀ <+: h) ∧
              ∀ u inf, (forced h2 q' ps).2 u = some inf → h₀ <+: inf.1 := by
          intro q'
          unfold forced
          split
          · exact ⟨fun h he ↦ by simp [shapeHist] at he,
              fun u inf hi ↦ by simp only [Option.some.injEq] at hi; rw [← hi]; exact h01.trans h12⟩
          · exact ⟨fun h he ↦ by simp [shapeHist] at he, fun u inf hi ↦ by simp at hi⟩
        cases q with
        | sample k2 =>
          refine ⟨fun h he ↦ ?_, fun u inf hi ↦ ?_⟩
          · by_cases hps : ps = []
            · simp [hps, shapeHist] at he
            · simp only [hps, ↓reduceIte, shapeHist, Option.some.injEq] at he
              rw [← he]; exact h01
          · simp only [Option.some.injEq] at hi; rw [← hi]
            exact (h01.trans h12).trans (List.prefix_append _ _)
        | read k2 => exact hforced _
        | commit ht w k2 => exact hforced _
        | grind b k2 => exact hforced _
        | ret a => exact ⟨fun h he ↦ by simp [shapeHist] at he, fun u inf hi ↦ by simp at hi⟩
        | fail => exact ⟨fun h he ↦ by simp [shapeHist] at he, fun u inf hi ↦ by simp at hi⟩
        | query i ps' k2 =>
          exact ⟨fun h he ↦ by simp [shapeHist] at he, fun u inf hi ↦ by simp at hi⟩
    · simp only [decodeAt]
      refine ⟨fun h he ↦ by split at he <;> simp [shapeHist] at he, fun u inf hi ↦ ?_⟩
      split at hi
      · simp only [Option.some.injEq] at hi; rw [← hi]; exact h01
      · simp at hi
  · have h01 := hg h₁ b k n hc
    simp only [decodeAt, shapeHist, Option.some.injEq]
    exact ⟨fun h he ↦ by rw [← he]; exact h01.trans (List.prefix_append _ _),
      fun u inf hi ↦ by rw [← hi]; exact h01.trans (List.prefix_append _ _)⟩
  · simp [decodeAt, shapeHist]

/-! ## The decodings along the IV's chain -/

/-- **Who set a decoding**: the forward completion of an edge whose output has the capacity, with
the decoder's reading of its input at that completion. -/
theorem info_step_setter (σ : Seeds X) (P : VerifierProgram Bool) {T : PermutationPair}
    {L : SplitLog}
    (hc : Consistent T L) (rd : Reading) {c : Fin 9 → UInt64} {inf : Info} :
    ∀ (m : ℕ) (hm : m ≤ L.length),
      (decode σ P (derivedLog rd (L.take m))).info c = some inf →
        ∃ (k : ℕ) (hk : k < m) (x : KeccakState),
          edgeSem T (L.take k) (L[k]'(by omega)) = some (.forward x, T.perm x) ∧
          capOf (T.perm x) = c ∧
          (stepF σ P (derivedLog rd (L.take k))
            (decode σ P (derivedLog rd (L.take k))) x).2 (T.perm x) =
              some inf := by
  intro m
  induction m with
  | zero => intro _ h; simp [derivedLog, DState.init, decode, decodeAux, Dec.init] at h
  | succ m ih =>
    intro hm h
    have hml : m < L.length := by omega
    rcases derivedLog_step hc rd hml with he | ⟨x, hed, he | ⟨s', bs', m', x', -, -, -, he⟩⟩
    · rw [he] at h
      obtain ⟨k, hk, x, h1, h2, h3⟩ := ih (by omega) h
      exact ⟨k, by omega, x, h1, h2, h3⟩
    all_goals
      first
        | (rw [he, info_decode_append_inr] at h)
        | (rw [he, show ∀ (A : Log) (b c : Entry), A ++ [b, c] = (A ++ [b]) ++ [c] from
            fun _ _ _ ↦ by simp, decode_append_inl, info_decode_append_inr] at h)
      by_cases hcu : c = capOf (T.perm x)
      · subst hcu
        rcases ho : (stepF σ P (derivedLog rd (L.take m))
            (decode σ P (derivedLog rd (L.take m))) x).2 (T.perm x) with _ | j
        · rw [ho] at h
          obtain ⟨k, hk, x', h1, h2, h3⟩ := ih (by omega) h
          exact ⟨k, by omega, x', h1, h2, h3⟩
        · rw [ho, setInfo_self, Option.some.injEq] at h
          subst h
          exact ⟨m, by omega, x, hed, rfl, ho⟩
      · rw [setInfo_of_ne _ hcu] at h
        obtain ⟨k, hk, x', h1, h2, h3⟩ := ih (by omega) h
        exact ⟨k, by omega, x', h1, h2, h3⟩

theorem rootAt_spec {X : Type} {σ : Seeds X} {ℓ : Log} {t : KeccakState} {x : X}
    (h : rootAt σ ℓ t = some x) : ∃ ds, Answered (lookH ℓ) (σ.seed x) ds ∧ (σ.seed x).fin ds = t := by
  classical
  unfold rootAt at h
  split at h
  · rename_i hx
    simp only [Option.some.injEq] at h
    subst h
    exact hx.choose_spec
  · cases h

theorem cap8_seed_fin {x : X} {ds : List Digest} : cap8 ((σ.seed x).fin ds) = zero8 :=
  cap8_of_capOf_zero (σ.cap0 x ds)

variable (σ) in
/-- A history descends from the first block read as the seed of a statement. -/
def Rooted (ℓ : Log) (x0 : KeccakState) (h : List Ev) : Prop :=
  ∃ x'' ds, Answered (lookH ℓ) (σ.seed x'') ds ∧ (σ.seed x'').fin ds = x0 ∧ σ.root x'' <+: h

theorem Rooted.mono {ℓ ℓ' : Log} (hp : ℓ <+: ℓ') {x0 : KeccakState} {h h' : List Ev}
    (hr : Rooted σ ℓ x0 h) (hh : h <+: h') : Rooted σ ℓ' x0 h' := by
  obtain ⟨x'', ds, ha, hf, hs⟩ := hr
  exact ⟨x'', ds, ⟨ha.1, fun i hi ↦ by
    obtain ⟨f, hf', hv⟩ := ha.2 i hi
    exact ⟨f, hf', lookH_of_prefix hp hv⟩⟩, hf, hs.trans hh⟩

/-- The completions along a chain of forward edges: each block's `V` answer, new. -/
theorem chain_completion {T : PermutationPair} {L : SplitLog} (hc : Consistent T L)
    {x : KeccakState}
    (h : FwdEdge T L x) : ∃ (k : ℕ) (hk : k < L.length),
      edgeSem T (L.take k) L[k] = some (.forward x, T.perm x) ∧
      L[k] = (.fwd .v (T.1 x), T.perm x) ∧ T.1 x ∉ vDom (L.take k) := by
  obtain ⟨k, hk, hek, hnk, -, hed⟩ := fwdEdge_step hc h
  exact ⟨k, hk, hed, hek, hnk⟩

/-- **Decodings along the IV's chain descend from its first block.** Off the flags, every
record and every decoding the decoder reads from a block input of a chain from the zero state
has a history past the root of a statement whose seed input is the first block. -/
theorem ivCall_desc (σ : Seeds X) (P : VerifierProgram Bool) {T : PermutationPair} {L : SplitLog}
    (rd : Reading) (hc : Consistent T L) (hf : ¬ Flags rd.named L)
    (s x : ℕ → KeccakState) (n : ℕ) (hs0 : s 0 = Vector.replicate 25 0)
    (hs : ∀ c < n, s (c + 1) = T.perm (x c)) (hcap : ∀ c ≤ n, cap8 (x c) = cap8 (s c))
    (hfe : ∀ c ≤ n, FwdEdge T L (x c)) :
    ∀ c ≤ n, ∀ m ≤ L.length,
      (∀ h, shapeHist (stepF σ P (derivedLog rd (L.take m))
          (decode σ P (derivedLog rd (L.take m))) (x c)).1 = some h →
        Rooted σ (derivedLog rd (L.take m)) (x 0) h) ∧
      ∀ u inf, (stepF σ P (derivedLog rd (L.take m))
          (decode σ P (derivedLog rd (L.take m))) (x c)).2 u = some inf →
        Rooted σ (derivedLog rd (L.take m)) (x 0) inf.1 := by
  have hzero : cap8 (x 0) = zero8 := by rw [hcap 0 (by omega), hs0]; rfl
  -- no permutation entry has the capacity of a chain's later input or of zero
  have hnoset : ∀ {m inf} {c₀ : Fin 9 → UInt64} (hm : m ≤ L.length),
      (decode σ P (derivedLog rd (L.take m))).info c₀ = some inf →
        ∃ (k : ℕ) (hk : k < m) (x' : KeccakState),
          edgeSem T (L.take k) (L[k]'(by omega)) = some (.forward x', T.perm x') ∧
          capOf (T.perm x') = c₀ ∧ cap8 (T.perm x') ≠ zero8 ∧
          (stepF σ P (derivedLog rd (L.take k))
            (decode σ P (derivedLog rd (L.take k))) x').2 (T.perm x') =
              some inf := by
    intro m inf c₀ hm hi
    obtain ⟨k, hk, x', h1, h2, h3⟩ := info_step_setter σ P hc rd m hm hi
    have hA := atCompletion hc hf (by omega) h1
    exact ⟨k, hk, x', h1, h2, fwdV_cap8_ne_zero hf hA.hk hA.query hA.new, h3⟩
  intro c
  induction c with
  | zero =>
    intro _ m hm
    unfold stepF
    split
    · rename_i x'' hr
      obtain ⟨ds, hans, hfin⟩ := rootAt_spec hr
      unfold rootStep
      split
      · exact ⟨fun h he ↦ by
          simp only [shapeHist, Option.some.injEq] at he
          exact ⟨x'', ds, hans, hfin, by rw [← he]⟩,
          fun u inf hi ↦ by
          simp only [Option.some.injEq] at hi
          exact ⟨x'', ds, hans, hfin, by rw [← hi]⟩⟩
      · exact ⟨fun h he ↦ by simp [shapeHist] at he, fun u inf hi ↦ by simp at hi⟩
    · split
      · rename_i h₀ pos₀ hinfo
        exfalso
        obtain ⟨k, hk, x', -, h2, h3, -⟩ := hnoset hm hinfo
        exact h3 ((cap8_of_capOf h2).trans hzero)
      · exact ⟨fun h he ↦ by simp [shapeHist] at he, fun u inf hi ↦ by simp at hi⟩
  | succ c ih =>
    intro hcn m hm
    have hcap1 : cap8 (x (c + 1)) = cap8 (T.perm (x c)) := by rw [hcap _ hcn, hs _ (by omega)]
    obtain ⟨kc, hkc, hedc, hekc, hnkc⟩ := chain_completion hc (hfe c (by omega))
    unfold stepF
    split
    · rename_i x'' hr
      exfalso
      obtain ⟨ds, -, hfin⟩ := rootAt_spec hr
      have h0 : cap8 (x (c + 1)) = zero8 := by rw [← hfin]; exact cap8_seed_fin
      exact fwdV_cap8_ne_zero hf hkc hekc hnkc (hcap1 ▸ h0)
    · split
      · rename_i h₀ pos₀ hinfo
        obtain ⟨k, hk, x', h1, h2, -, h3⟩ := hnoset hm hinfo
        -- the setter is the previous block
        have hA' := atCompletion hc hf (by omega) h1
        have hkk : k = kc := fwdV_cap8_inj hf hA'.hk hkc hA'.query hekc hA'.new hnkc
          ((cap8_of_capOf h2).trans hcap1)
        subst hkk
        rw [hA'.query] at hekc
        simp only [Prod.mk.injEq, HalfQuery.fwd.injEq, true_and] at hekc
        have hxx : x' = x c := T.1.injective hekc.1
        subst hxx
        have hroot := (ih (by omega) k (by omega)).2 _ _ h3
        have hroot' : Rooted σ (derivedLog rd (L.take m)) (x 0) h₀ :=
          hroot.mono (derivedLog_prefix rd (List.take_prefix_take_left (by omega)))
            (List.prefix_refl _)
        obtain ⟨hA, hB⟩ := decodeAt_prefix (W := extract (lookH (derivedLog rd (L.take m))))
          (h₀ := h₀) (pos₀ := pos₀) (ps := parsePending (x (c + 1)))
        exact ⟨fun h he ↦ hroot'.mono (List.prefix_refl _) (hA h he),
          fun u inf hi ↦ hroot'.mono (List.prefix_refl _) (hB u inf hi)⟩
      · exact ⟨fun h he ↦ by simp [shapeHist] at he, fun u inf hi ↦ by simp at hi⟩

/-! ## No trial at the IV's calls -/

theorem one_le_term_hist {D : List Ev → Prop} {ℓ : Log} {κ : Compile.Rom.Shape} {u : KeccakState}
    (h : 1 ≤ term D ℓ (κ, u)) : ∃ h', shapeHist κ = some h' ∧ D h' := by
  rcases κ with _ | ⟨h', p, pw⟩ | ⟨h', p⟩
  · simp [term] at h
  · refine ⟨h', rfl, ?_⟩
    by_contra hD
    simp [term, ind_of_not hD] at h
  · refine ⟨h', rfl, ?_⟩
    by_contra hD
    simp [term, ind_of_not hD] at h

theorem mem_leftOf_of_lookH {ℓ : Log} {x : Bytes} {v : Digest} (h : lookH ℓ x = some v) :
    (x, v) ∈ leftOf ℓ := by
  obtain ⟨i, hi, hei, -⟩ := (lookH_eq_some_iff ℓ x v).mp h
  simp only [leftOf, List.mem_filterMap]
  exact ⟨_, List.getElem_mem hi, by rw [hei]⟩

theorem newV_unique {ℓ : SplitLog} {m : KeccakState} {j j' : ℕ} (hj : j < ℓ.length)
    (hj' : j' < ℓ.length) {y y' : KeccakState} (he : ℓ[j] = (.fwd .v m, y))
    (he' : ℓ[j'] = (.fwd .v m, y')) (hn : m ∉ vDom (ℓ.take j)) (hn' : m ∉ vDom (ℓ.take j')) :
    j = j' := by
  rcases lt_trichotomy j j' with h | h | h
  · exact absurd (mem_vDom_take_of_lt h hj (by rw [he]; rfl)) hn'
  · exact h
  · exact absurd (mem_vDom_take_of_lt h hj' (by rw [he']; rfl)) hn

/-- **The IV's calls charge no trial.** Off the flags, no record the decoder gives a block input of
the IV's string `s₀`, at any point of the log, has term at least one for a doom `D` that holds only
past the roots of statements whose seeding hashes the input `iv` and carries its answer in its
first four lanes, when the derived log reads `s₀`, and only `s₀`, at `iv`. -/
theorem ivCall_term_zero (σ : Seeds X) (P : VerifierProgram Bool) {T : PermutationPair}
    {L : SplitLog}
    (rd : Reading) (hc : Consistent T L) (hf : ¬ Flags rd.named L) {D : List Ev → Prop}
    (s₀ iv : Bytes) (hrdiv : ∀ j m, rd.read j m = some iv → m = s₀)
    (hrds : ∀ j, rd.read j s₀ = some iv)
    (hD : ∀ x'' h', D h' → σ.root x'' <+: h' →
      (σ.seed x'').hs = [fun _ ↦ iv] ∧ ∀ ds, laneDigest ((σ.seed x'').fin ds) = ds.getD 0 default)
    (hcalls : ∀ y ∈ absorbCalls T.perm (s₀.length / rate) (Vector.replicate 25 0) s₀,
      (.fwd .u y, T.1 y) ∈ L ∧ (.fwd .v (T.1 y), T.perm y) ∈ L)
    {c : ℕ} (hc' : c < s₀.length / rate + 1) {m : ℕ} (hm : m ≤ L.length)
    {ℓ' : Log} {u : KeccakState}
    (h1 : 1 ≤ term D ℓ'
      ((stepF σ P (derivedLog rd (L.take m)) (decode σ P (derivedLog rd (L.take m)))
        ((absorbCalls T.perm (s₀.length / rate) (Vector.replicate 25 0)
          s₀)[c]'(by rw [absorbCalls_length]; exact hc'))).1, u)) : False := by
  set n := s₀.length / rate
  let s := absSt T.perm n (Vector.replicate 25 0) s₀
  let x : ℕ → KeccakState := fun c ↦ blockInput (s c) (absBlk n s₀ c)
  have hxc : ∀ c' (hc' : c' ≤ n), (absorbCalls T.perm n (Vector.replicate 25 0) s₀)[c']'(by
      rw [absorbCalls_length]; omega) = x c' := fun c' hc' ↦
    absorbCalls_getElem T.perm n _ s₀ c' _
  have hmem : ∀ c' ≤ n, x c' ∈ absorbCalls T.perm n (Vector.replicate 25 0) s₀ := fun c' hc' ↦ by
    rw [← hxc c' hc']; exact List.getElem_mem _
  have hcap : ∀ c' ≤ n, cap8 (x c') = cap8 (s c') := fun c' _ ↦ cap8_blockInput _ _
  have hcp := chain_paths hc hf s x n rfl (fun c' _ ↦ rfl) hcap
    (fun c' hc' ↦ mem_uDom_of_mem (hcalls _ (hmem c' hc')).1)
    (fun c' hc' ↦ mem_vDom_of_mem (hcalls _ (hmem c' hc')).2)
  rw [hxc c (by omega)] at h1
  -- the record's history is past the root of a statement whose seeding hashes `iv`
  obtain ⟨h', hh', hDh⟩ := one_le_term_hist h1
  have hdesc := (ivCall_desc σ P rd hc hf s x n rfl (fun c' _ ↦ rfl) hcap
    (fun c' hc' ↦ (hcp c' hc').1) c (by omega) m hm).1 _ hh'
  obtain ⟨x'', ds, hans, hfin, hpre⟩ := hdesc
  obtain ⟨hhs, hlane0⟩ := hD x'' h' hDh hpre
  -- its seed input is the first block, carrying the IV
  have hds : ds.length = 1 := by rw [hans.1, hhs]; rfl
  obtain ⟨f, hf', hv⟩ := hans.2 0 (by omega)
  rw [hhs, List.getElem?_cons_zero, Option.some.injEq] at hf'
  subst hf'
  have hlane : laneDigest (x 0) = ds[0] := by
    rw [← hfin, hlane0, List.getD_eq_getElem _ _ (by omega)]
  have hsound : Id.run (keccak256With (fun s ↦ pure (T.perm s)) s₀) = ds[0] := by
    obtain ⟨j, m', -, hrd, hk⟩ := hEntry_sound (hc.take m) (mem_leftOf_of_lookH hv)
    rw [← hrdiv j m' hrd]; exact hk
  -- the IV is the last block's output
  obtain ⟨-, jn, hjn, hejn, hnjn, hnp⟩ := hcp n le_rfl
  have hbytes : chainBytes s x n = keccakPadded s₀ := by
    rw [← flatMap_absBlk]
    exact flatMap_congr' fun c _ ↦ blockBytes_blockInput _ (length_absBlk s₀ c)
  rw [hbytes] at hnp
  have hiv : Id.run (keccak256With (fun s ↦ pure (T.perm s)) s₀) =
      laneDigest (T.perm (x n)) := by
    obtain ⟨j, m', -, hrd, hk⟩ := hEntry_sound hc ((mem_leftOf_derivedLog hc rd).mpr
      ⟨jn, hjn, _, _, hnp, s₀, keccakUnpadded_padded s₀, hrds jn, rfl⟩)
    rw [← hrdiv j m' hrd]; exact hk
  have heq : laneDigest (T.perm (x n)) = laneDigest (x 0) := by
    rw [hlane, ← hsound, hiv]
  -- the first block's issue comes before the last block's answer
  obtain ⟨i₀, k₀, hik₀, hk₀, hei₀, -, hek₀, hnk₀⟩ := fwdEdge_issue hc (hcp 0 (Nat.zero_le _)).1
  have hord : ∀ c' ≤ n, ∀ j (hj : j < L.length), L[j] = (.fwd .v (T.1 (x c')), T.perm (x c')) →
      T.1 (x c') ∉ vDom (L.take j) → i₀ < j := by
    intro c'
    induction c' with
    | zero =>
      intro _ j hj hej hnj
      have := newV_unique hj hk₀ hej hek₀ hnj hnk₀
      omega
    | succ c' ih =>
      intro hcn j hj hej hnj
      obtain ⟨-, jc, hjc, hejc, hnjc, -⟩ := hcp c' (by omega)
      have hic := ih (by omega) jc hjc hejc hnjc
      obtain ⟨i', k', hik', hk', hei', -, hek', hnk'⟩ := fwdEdge_issue hc (hcp (c' + 1) hcn).1
      have hkj := newV_unique hj hk' hej hek' hnj hnk'
      have hlt := completion_lt_firstU (i := i') hf hjc (by omega) hejc hnjc (by rw [hei']; rfl)
        (by rw [hcap _ hcn]; rfl)
      omega
  have hi₀ := hord n le_rfl jn hjn hejn hnjn
  -- so the flags compare the IV with a pointer
  have hed : edgeSem T (L.take jn) L[jn] = some (.forward (x n), T.perm (x n)) := by
    obtain ⟨k, hk, hed', hek, hnk⟩ := chain_completion hc (hcp n le_rfl).1
    have := newV_unique hjn hk hejn hek hnjn hnk
    subst this
    exact hed'
  have hA := atCompletion hc hf hjn hed
  apply hA.noflag
  right
  simp only [digSet, List.mem_cons, List.mem_append]
  right; left
  rw [heq]
  exact ptrs_sub_allPtrs hi₀ hjn.le hei₀ _ (List.mem_append_right _ List.mem_cons_self)

end Recursion.Split
