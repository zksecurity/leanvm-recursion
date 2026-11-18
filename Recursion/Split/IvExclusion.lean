/-
  Recursion.Split.IvExclusion

  No record of a group that can leave a statement's doom is at a block input of the program's
  IV.
-/

import Recursion.Split.Stable
import Recursion.Split.Fuel

/-!
# The IV's calls charge no trial

The referee hashes the program's IV input over `V ∘ U` before it seeds the transcript. Its calls
are the IV's block inputs `x c` (`absorbCalls`), a chain from the zero state. Off the flags no
record of term at least one (for the test of every statement, `anyTest`) is at one of them
(`ivCall_term_zero`):

* the decoder reads a block input only through the chain: the first block has zero capacity, so
  no permutation entry sets its decoding; each later block continues the capacity of the previous
  block's output only (`ivCall_desc`). So any decoding of the chain descends from the first block
  read as a seed, and its histories extend that statement's root;
* a record of term at least one has a history past the root of a statement of the program, so the
  first block is the seed input of that statement. Its first four lanes are then the program's IV,
  the output of the chain's last block; but they are a pointer at the issue of the first block,
  which comes before the last block's answer, and the flags compare them.
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom LeanVM.Rpm LeanVM.Protocol.EndToEnd.Sound

attribute [local irreducible] instFintypeDigest instFintypeKState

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
theorem info_step_setter {T : Tables} {L : SplitLog} (hc : Consistent T L) (cut : ℕ) (iv : Bytes)
    {c : Fin 9 → UInt64} {inf : Info} :
    ∀ (m : ℕ) (hm : m ≤ L.length),
      (decode leanVmSeeds anyProgram (derivedLog cut iv (L.take m))).info c = some inf →
        ∃ (k : ℕ) (hk : k < m) (x : KeccakState),
          edgeSem T (L.take k) (L[k]'(by omega)) = some (.forward x, T.perm x) ∧
          capOf (T.perm x) = c ∧
          (stepF leanVmSeeds anyProgram (derivedLog cut iv (L.take k))
            (decode leanVmSeeds anyProgram (derivedLog cut iv (L.take k))) x).2 (T.perm x) =
              some inf := by
  intro m
  induction m with
  | zero => intro _ h; simp [derivedLog, DState.init, decode, decodeAux, Dec.init] at h
  | succ m ih =>
    intro hm h
    have hml : m < L.length := by omega
    rcases derivedLog_step hc cut iv hml with he | ⟨x, hed, he | ⟨s', bs', m', -, -, he⟩⟩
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
        rcases ho : (stepF leanVmSeeds anyProgram (derivedLog cut iv (L.take m))
            (decode leanVmSeeds anyProgram (derivedLog cut iv (L.take m))) x).2 (T.perm x) with _ | j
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

theorem cap8_seed_fin {x : Statement} {ds : List Digest} :
    cap8 ((leanVmSeeds.seed x).fin ds) = zero8 :=
  cap8_of_capOf_zero (leanVmSeeds.cap0 x ds)

/-- A history descends from the first block read as the seed of a statement. -/
def Rooted (ℓ : Log) (x0 : KeccakState) (h : List Ev) : Prop :=
  ∃ x'' ds, Answered (lookH ℓ) (leanVmSeeds.seed x'') ds ∧ (leanVmSeeds.seed x'').fin ds = x0 ∧
    stmtHistory x'' <+: h

theorem Rooted.mono {ℓ ℓ' : Log} (hp : ℓ <+: ℓ') {x0 : KeccakState} {h h' : List Ev}
    (hr : Rooted ℓ x0 h) (hh : h <+: h') : Rooted ℓ' x0 h' := by
  obtain ⟨x'', ds, ha, hf, hs⟩ := hr
  exact ⟨x'', ds, ⟨ha.1, fun i hi ↦ by
    obtain ⟨f, hf', hv⟩ := ha.2 i hi
    exact ⟨f, hf', lookH_of_prefix hp hv⟩⟩, hf, hs.trans hh⟩

/-- The completions along a chain of forward edges: each block's `V` answer, new. -/
theorem chain_completion {T : Tables} {L : SplitLog} (hc : Consistent T L) {x : KeccakState}
    (h : FwdEdge T L x) : ∃ (k : ℕ) (hk : k < L.length),
      edgeSem T (L.take k) L[k] = some (.forward x, T.perm x) ∧
      L[k] = (.fwd .v (T.1 x), T.perm x) ∧ T.1 x ∉ vDom (L.take k) := by
  obtain ⟨k, hk, hek, hnk, -, hed⟩ := fwdEdge_step hc h
  exact ⟨k, hk, hed, hek, hnk⟩

/-- **Decodings along the IV's chain descend from its first block.** Off the flags, every
record and every decoding the decoder reads from a block input of a chain from the zero state
has a history past the root of a statement whose seed input is the first block. -/
theorem ivCall_desc {T : Tables} {L : SplitLog} (hc : Consistent T L) (hf : ¬ Flags L) (cut : ℕ)
    (iv : Bytes) (s x : ℕ → KeccakState) (n : ℕ) (hs0 : s 0 = Vector.replicate 25 0)
    (hs : ∀ c < n, s (c + 1) = T.perm (x c)) (hcap : ∀ c ≤ n, cap8 (x c) = cap8 (s c))
    (hfe : ∀ c ≤ n, FwdEdge T L (x c)) :
    ∀ c ≤ n, ∀ m ≤ L.length,
      (∀ h, shapeHist (stepF leanVmSeeds anyProgram (derivedLog cut iv (L.take m))
          (decode leanVmSeeds anyProgram (derivedLog cut iv (L.take m))) (x c)).1 = some h →
        Rooted (derivedLog cut iv (L.take m)) (x 0) h) ∧
      ∀ u inf, (stepF leanVmSeeds anyProgram (derivedLog cut iv (L.take m))
          (decode leanVmSeeds anyProgram (derivedLog cut iv (L.take m))) (x c)).2 u = some inf →
        Rooted (derivedLog cut iv (L.take m)) (x 0) inf.1 := by
  have hzero : cap8 (x 0) = zero8 := by rw [hcap 0 (by omega), hs0]; rfl
  -- no permutation entry has the capacity of a chain's later input or of zero
  have hnoset : ∀ {m inf} {c₀ : Fin 9 → UInt64} (hm : m ≤ L.length),
      (decode leanVmSeeds anyProgram (derivedLog cut iv (L.take m))).info c₀ = some inf →
        ∃ (k : ℕ) (hk : k < m) (x' : KeccakState),
          edgeSem T (L.take k) (L[k]'(by omega)) = some (.forward x', T.perm x') ∧
          capOf (T.perm x') = c₀ ∧ cap8 (T.perm x') ≠ zero8 ∧
          (stepF leanVmSeeds anyProgram (derivedLog cut iv (L.take k))
            (decode leanVmSeeds anyProgram (derivedLog cut iv (L.take k))) x').2 (T.perm x') =
              some inf := by
    intro m inf c₀ hm hi
    obtain ⟨k, hk, x', h1, h2, h3⟩ := info_step_setter hc cut iv m hm hi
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
          exact ⟨x'', ds, hans, hfin, by rw [← he]; rfl⟩,
          fun u inf hi ↦ by
          simp only [Option.some.injEq] at hi
          exact ⟨x'', ds, hans, hfin, by rw [← hi]; rfl⟩⟩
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
        have hroot' : Rooted (derivedLog cut iv (L.take m)) (x 0) h₀ :=
          hroot.mono (derivedLog_prefix cut iv (List.take_prefix_take_left (by omega)))
            (List.prefix_refl _)
        obtain ⟨hA, hB⟩ := decodeAt_prefix (W := extract (lookH (derivedLog cut iv (L.take m))))
          (h₀ := h₀) (pos₀ := pos₀) (ps := parsePending (x (c + 1)))
        exact ⟨fun h he ↦ hroot'.mono (List.prefix_refl _) (hA h he),
          fun u inf hi ↦ hroot'.mono (List.prefix_refl _) (hB u inf hi)⟩
      · exact ⟨fun h he ↦ by simp [shapeHist] at he, fun u inf hi ↦ by simp at hi⟩

end Recursion.Split
