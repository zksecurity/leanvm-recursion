/-
  Recursion.Salted.Chain.Transfer

  The chains that start at the seed's root set avoid a list of preset edges when the edges are good
  for it, and the events of a proof read their answers only at the salt's string and at inputs
  starting with the seed.
-/

import Recursion.Salted.Chain.Log

/-!
# The seed's chains avoid the list

Let `V` be the adversary's queries with their answers, `T₁ ++ T₂` with `T₂` the queries of the
second stage, and `T = T₁ ++ T₂.filter (presetKept E₀)` the queries the simulation of the list
asks of `π`, whose forward queries are edges of `L`.

**A chain from the seed's root set** (`chain_kept`): its first query's input is in the seed's root
set, so reached (`Reach`), and every next input has the capacity of the answer before, an answer of
an edge of `L` with a reached input, so it is reached too. When `L` is good for `E₀` (`Good`), no
reached state is an input of the list, so every query of the chain is asked of `π`, is among
the queries of `T`, and its edge is in `L`. So the chain is a sublist of `T`.

**The chains of a message starting with the seed** (`chainEvaluations_transfer`): a chain whose
bytes are such a message's padding starts in the seed's root set (`first_inRoot`), so the message's
chains of `V` are chains of `T`.

**The events read the answers at few inputs** (`queriedEventsWith_congr`): the seed at the salt's
string, then answers at inputs starting with the seed.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.KeccakHash LeanVM.Node
open Recursion.Split (cap8 zero8 blockInput blockBytes)
open Common (PermutationEdges PermutationQuery forwardLookup inverseLookup)

/-! ## The first block of a chain -/

theorem foldl_chainStep_none :
    ∀ c : PermutationTranscript, c.foldl chainStep none = none
  | [] => rfl
  | _ :: c => by
    rw [List.foldl_cons]
    exact foldl_chainStep_none c

theorem foldl_chainStep_prefix :
    ∀ (c : PermutationTranscript) {q p : KeccakState × Bytes},
      c.foldl chainStep (some q) = some p → q.2 <+: p.2
  | [], q, p, h => by
    simp only [List.foldl_nil, Option.some.injEq] at h
    rw [h]
  | e :: c, q, p, h => by
    rw [List.foldl_cons] at h
    rcases hs : chainStep (some q) e with _ | q'
    · rw [hs, foldl_chainStep_none] at h
      cases h
    · rw [hs] at h
      obtain ⟨q₀, x, hq₀, -, -, rfl⟩ := chainStep_eq_some hs
      cases hq₀
      exact (List.prefix_append _ _).trans (foldl_chainStep_prefix c h)

/-- **A chain's first query** absorbs the first block from the zero state. -/
theorem chainEnd_cons {e : Common.PermutationQuery KeccakState × KeccakState}
    {c : PermutationTranscript} {p : KeccakState × Bytes} (h : chainEnd (e :: c) = some p) :
    ∃ x y, e = (.forward x, y) ∧ cap8 (Vector.replicate 25 0) = cap8 x ∧
      blockBytes (Vector.replicate 25 0) x <+: p.2 := by
  rw [chainEnd, List.foldl_cons] at h
  rcases hs : chainStep (some (Vector.replicate 25 0, [])) e with _ | q
  · rw [hs, foldl_chainStep_none] at h
    cases h
  · rw [hs] at h
    obtain ⟨q₀, x, hq₀, he, hc, rfl⟩ := chainStep_eq_some hs
    cases hq₀
    rcases e with ⟨_, y⟩
    simp only at he
    subst he
    refine ⟨x, y, rfl, hc, ?_⟩
    have := foldl_chainStep_prefix c h
    simpa using this

theorem getD_keccakPadded_lt {m : Bytes} {j : ℕ} (hj : j < m.length) (h135 : j < 135) :
    (keccakPadded m).getD j 0 = m.getD j 0 := by
  by_cases hm : 136 ≤ m.length
  · rw [← getD_take_lt (n := 136) (by omega), keccakPadded_take hm, getD_take_lt (by omega)]
  · have h0 : m.length / rate = 0 := Nat.div_eq_of_lt (by simp only [rate]; omega)
    simp only [keccakPadded, h0, Nat.mul_zero, List.take_zero, List.drop_zero, List.nil_append]
    exact getD_padBlock_lt hj h135

theorem getD_of_prefix {a b : Bytes} (h : a <+: b) {j : ℕ} (hj : j < a.length) :
    a.getD j 0 = b.getD j 0 := by
  obtain ⟨t, rfl⟩ := h
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

/-- **A chain of a message starting with the seed starts in the seed's root set.** -/
theorem first_inRoot {σ : Digest} {m : Bytes} (hm : digestBytes σ <+: m)
    {e : Common.PermutationQuery KeccakState × KeccakState} {c : PermutationTranscript}
    {p : KeccakState × Bytes} (h : chainEnd (e :: c) = some p) (hp : p.2 = keccakPadded m) :
    ∃ x y, e = (.forward x, y) ∧ InRoot σ x := by
  obtain ⟨x, y, rfl, hc, hpre⟩ := chainEnd_cons h
  refine ⟨x, y, rfl, ?_⟩
  have hl := hm.length_le
  rw [digestBytes_length] at hl
  rw [← blockInput_blockBytes hc]
  refine blockInput_inRoot fun j hj ↦ ?_
  rw [getD_of_prefix hpre (by rw [length_blockBytes]; omega), hp,
    getD_keccakPadded_lt (by omega) (by omega), ← getD_of_prefix hm (by rw [digestBytes_length]; exact hj)]

/-! ## The chains from the seed's root set -/

variable {salt σ : Digest} {E₀ L : PermutationEdges KeccakState}

/-- **A chain from the seed's root set is kept by the simulation**, when the edges are good: every
query is a forward query the list does not answer, and the chain's end is the answer of an edge
with a reached input. -/
theorem chain_kept (hg : Good salt (some σ) E₀ L) {V T : PermutationTranscript}
    (hVT : ∀ x y, (.forward x, y) ∈ V → forwardLookup E₀ x = none → (.forward x, y) ∈ T)
    (hfw : ∀ x y, (.forward x, y) ∈ T → (x, y) ∈ L) :
    ∀ c : PermutationTranscript, c.Sublist V → ∀ {p}, chainEnd c = some p →
      (∀ x y, c.head? = some (.forward x, y) → InRoot σ x) →
      (∀ e ∈ c, presetKept E₀ e = true) ∧
        (c = [] ∨ ∃ x, (x, p.1) ∈ L ∧ Reach salt (some σ) L x) := by
  intro c
  induction c using List.reverseRecOn with
  | nil => exact fun _ _ _ _ ↦ ⟨fun e he ↦ by simp at he, Or.inl rfl⟩
  | append_singleton d e ih =>
    intro hc p hp hhead
    rw [chainEnd_append] at hp
    obtain ⟨q, x, hq, he, hcap, rfl⟩ := chainStep_eq_some hp
    have hd := ih ((List.sublist_append_left _ _).trans hc) hq fun x y h ↦ hhead x y (by
      rcases d with _ | ⟨d₀, d⟩
      · simp at h
      · simpa using h)
    rcases e with ⟨_, y⟩
    simp only at he
    subst he
    have hx : Reach salt (some σ) L x := by
      rcases hd.2 with rfl | ⟨x', hx', hr⟩
      · rw [chainEnd_nil, Option.some.injEq] at hq
        subst hq
        exact .root (Or.inr ⟨σ, rfl, hhead x y rfl⟩)
      · exact .step hx' hr hcap.symm
    have hx0 : forwardLookup E₀ x = none :=
      Common.fwdLookup_eq_none_iff.mpr (hg.not_mem_fst hx)
    have hkept : presetKept E₀ (.forward x, y) = true := by
      simp [presetKept, hx0]
    have hT := hVT x y (hc.subset (List.mem_append_right _ (List.mem_singleton_self _))) hx0
    refine ⟨fun e he ↦ ?_, Or.inr ⟨x, hfw x y hT, hx⟩⟩
    rcases List.mem_append.mp he with he | he
    · exact hd.1 e he
    · rw [List.mem_singleton] at he
      subst he
      exact hkept

/-- **The chains of a message starting with the seed are kept by the simulation.** -/
theorem chainEvaluations_transfer (hg : Good salt (some σ) E₀ L) {T₁ T₂ : PermutationTranscript}
    (hfw : ∀ x y, (.forward x, y) ∈ T₁ ++ T₂.filter (presetKept E₀) → (x, y) ∈ L)
    {m : Bytes} {d : Digest} (hm : digestBytes σ <+: m)
    (h : (m, d) ∈ chainEvaluations (T₁ ++ T₂)) :
    (m, d) ∈ chainEvaluations (T₁ ++ T₂.filter (presetKept E₀)) := by
  simp only [chainEvaluations, List.mem_filterMap, List.mem_sublists] at h ⊢
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, ?_, h⟩
  rcases he : chainEnd c with _ | p
  · rw [he] at h
    cases h
  rw [he, Option.bind_some, Option.map_eq_some_iff] at h
  obtain ⟨m', hm', hmd⟩ := h
  simp only [Prod.mk.injEq] at hmd
  obtain ⟨rfl, -⟩ := hmd
  have hp : p.2 = keccakPadded m' := (padded_of_unpadded hm').symm
  have hVT : ∀ x y, (.forward x, y) ∈ T₁ ++ T₂ → forwardLookup E₀ x = none →
      (.forward x, y) ∈ T₁ ++ T₂.filter (presetKept E₀) := by
    intro x y hxy hx
    rcases List.mem_append.mp hxy with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨h, by simp [presetKept, hx]⟩)
  have hhead : ∀ x y, c.head? = some (.forward x, y) → InRoot σ x := by
    intro x y hxy
    rcases c with _ | ⟨e, c⟩
    · simp at hxy
    · simp only [List.head?_cons, Option.some.injEq] at hxy
      subst hxy
      obtain ⟨x', y', he', hr⟩ := first_inRoot hm he hp
      simp only [Prod.mk.injEq, PermutationQuery.forward.injEq] at he'
      rw [he'.1]
      exact hr
  have hk := (chain_kept hg hVT hfw c hc he hhead).1
  obtain ⟨c₁, c₂, rfl, h₁, h₂⟩ := List.sublist_append_iff.mp hc
  refine h₁.append ?_
  have : c₂.filter (presetKept E₀) = c₂ :=
    List.filter_eq_self.mpr fun e he ↦ hk e (List.mem_append_right _ he)
  rw [← this]
  exact h₂.filter _

/-! ## The inputs the events read -/

theorem keyedAnswersWith_congr {H₁ H₂ : Bytes → Option Digest} {G : SaltedGuest} {σ : Digest}
    (hk : ∀ x, digestBytes σ <+: x → H₁ x = H₂ x) :
    keyedAnswersWith H₁ G σ = keyedAnswersWith H₂ G σ := by
  funext x
  simp only [keyedAnswersWith, keyedHashWith]
  split
  · rfl
  · exact hk _ (prefix_keyedInput σ x)

theorem statementDigestWith_congr {H₁ H₂ : Bytes → Option Digest} {σ : Digest}
    (hk : ∀ x, digestBytes σ <+: x → H₁ x = H₂ x) (s : NodeStatement) (n : ℕ) :
    statementDigestWith H₁ σ s n = statementDigestWith H₂ σ s n := by
  simp only [statementDigestWith, statementPreimageWith, keyedHashWith,
    hk _ (prefix_keyedInput σ _)]
  rcases H₂ (keyedInput σ (claimListPreimage xmssPublicKeyBytes s.claims.xmss)) with _ | a
  · rfl
  rcases H₂ (keyedInput σ (claimListPreimage Sphincs.PublicKey.toBytes s.claims.sphincs)) with _ | b
  · rfl
  simp only [Option.pure_def]
  refine hk _ ?_
  simp only [statementPreimageFrom, List.append_assoc]
  exact List.prefix_append _ _

theorem climbInputsWith_congr {H₁ H₂ : Bytes → Option Digest} {σ' : Digest}
    (hk : ∀ x, digestBytes σ' <+: x → H₁ x = H₂ x) :
    ∀ (node : Digest) (q : ℕ) (path : List Digest),
      climbInputsWith H₁ σ' node q path = climbInputsWith H₂ σ' node q path
  | _, _, [] => rfl
  | node, q, s :: ss => by
    simp only [climbInputsWith, keyedHashWith]
    have hpre : digestBytes σ' <+:
        keyedInput σ' (if q % 2 = 0 then digestBytes node ++ digestBytes s
          else digestBytes s ++ digestBytes node) := by
      simp only [keyedInput, List.append_assoc]
      exact List.prefix_append _ _
    rw [hk _ hpre]
    cases H₂ _ with
    | none => rfl
    | some parent =>
      congr 1
      exact climbInputsWith_congr hk parent (q / 2) ss

theorem openingInputsWith_congr {H₁ H₂ : Bytes → Option Digest} {σ' : Digest}
    (hk : ∀ x, digestBytes σ' <+: x → H₁ x = H₂ x) (o : Opening) :
    openingInputsWith H₁ σ' o = openingInputsWith H₂ σ' o := by
  simp only [openingInputsWith, keyedHashWith]
  have hpre : digestBytes σ' <+: keyedInput σ' (o.leaf.flatMap K.toBytes) := by
    simp only [keyedInput, List.append_assoc]
    exact List.prefix_append _ _
  rw [hk _ hpre]
  cases H₂ _ with
  | none => rfl
  | some leafDigest =>
    congr 1
    exact climbInputsWith_congr hk leafDigest o.leafIndex o.path

theorem proofInputsWith_congr {H₁ H₂ : Bytes → Option Digest} {σ' : Digest}
    (hk : ∀ x, digestBytes σ' <+: x → H₁ x = H₂ x) (π : Proof) :
    proofInputsWith H₁ σ' π = proofInputsWith H₂ σ' π := by
  unfold proofInputsWith
  split
  · refine List.flatMap_congr fun ph _ ↦ List.flatMap_congr fun o _ ↦ ?_
    exact openingInputsWith_congr hk o
  · rfl

/-- **The events of a proof read the answers at the salt's string and at inputs starting with the
seed.** -/
theorem queriedEventsWith_congr {H₁ H₂ : Bytes → Option Digest}
    {F : KeccakState → Option KeccakState} {G : SaltedGuest} {salt' : Salt}
    {list : Digest → List Bytes} {records : ProofRecords} {σ' : Digest}
    (hs₁ : H₁ (digestBytes salt' ++ ivInput G.program) = some σ')
    (hs₂ : H₂ (digestBytes salt' ++ ivInput G.program) = some σ')
    (hk : ∀ x, digestBytes σ' <+: x → H₁ x = H₂ x)
    (h : QueriedEventsWith H₁ F G salt' list records) :
    QueriedEventsWith H₂ F G salt' list records := by
  obtain ⟨seed, hseed, r, hr, d, hd, hev⟩ := h
  have : seed = σ' := by
    rw [seedWith, hs₁] at hseed
    exact (Option.some_inj.mp hseed).symm
  subst this
  refine ⟨seed, by rw [seedWith, hs₂], r, hr, d, ?_, ?_⟩
  · rw [← statementDigestWith_congr hk]
    exact hd
  · rw [← keyedAnswersWith_congr hk, ← proofInputsWith_congr hk]
    exact hev

end Recursion.Salted
