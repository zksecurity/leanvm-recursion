/-
  Recursion.Split.PresetSalted

  The proof game's events for the salted verifier against two halves from preset edges: the
  adversary reads the preset edges off them, the challenger's calls meet them only after a preset
  step, and the bound.
-/

import Recursion.Split.Salted
import Recursion.Split.PresetChain

/-!
# The salted proof game from preset edges

The tables are uniform among the completions of a log `ℓ₀` of preset edges, of which the adversary
knows every edge. The adversary is replaced by its simulation of the preset edges
(`presetSim`), which asks no half query the preset edges answer; the experiment's events are
those of the log `M` after `ℓ₀`: the seed's calls, the simulation's half queries, the listing calls
and the referee's calls.

**A preset hit** (`PresetHit`) is a half query of `M` new after the entries of `M` before it that
the preset edges answer. The simulation makes none; the challenger's calls are rooted
(`Recursion/Split/PresetChain.lean`): the seed's at the salt, the listing calls at the seed, the
referee's at the salt and the seed. At the first preset hit, off the flags of `M` before it, the
salt is a preset input's digest, or an earlier new half query of `M` is a **preset step**
(`PresetBad`): a forward `V` answer with the `cap8` of a preset input of `U` (the hit continues a
chain), or, among the seed's calls, with its digest (the hit is at a root of the seed), or a forward
`U` answer that is a preset input of `V` (`presetHit_salted`).

Without a preset hit, every half query new in `M` is new after `ℓ₀`, and the inclusion of
`Recursion/Split/Salted.lean` carries over to the log after `ℓ₀` (`presetSalted_inclusion`).
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom LeanVM.Rpm
open Recursion.Salted
open Recursion.SecondDigest
open OracleComp OracleSpec
open scoped ENNReal

attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## New queries and preset hits -/

theorem isNew_append (ℓ₁ ℓ₂ : SplitLog) (q : HalfQuery) :
    IsNew (ℓ₁ ++ ℓ₂) q ↔ IsNew ℓ₁ q ∧ IsNew ℓ₂ q := by
  rcases q with ⟨_ | _, x⟩ | ⟨_ | _, y⟩ <;>
    simp [IsNew, uDom, uRan, vDom, vRan, uEdges, vEdges, List.filterMap_append, not_or]

/-- **A preset hit** at position `j` of `M`: a half query new after the entries of `M` before it
that the preset edges `ℓ₀` answer. -/
def PresetHit (ℓ₀ M : SplitLog) (j : ℕ) : Prop :=
  ∃ e, M[j]? = some e ∧ IsNew (M.take j) e.1 ∧ ¬ IsNew ℓ₀ e.1

theorem PresetBad.mono {ℓ₀ : SplitLog} {s s' : Prop} (h : s → s')
    {e : HalfQuery × KeccakState} (he : PresetBad ℓ₀ s e) : PresetBad ℓ₀ s' e := by
  rcases he with ⟨m, hm, h1 | ⟨hs, h2⟩⟩ | h
  · exact Or.inl ⟨m, hm, Or.inl h1⟩
  · exact Or.inl ⟨m, hm, Or.inr ⟨h hs, h2⟩⟩
  · exact Or.inr h

/-- **A preset hit along rooted calls.** At a preset hit at a half of a call of a list rooted at a
set of capacity zero and laid out in `M`, off the flags of `M` before it, the call is a root and a
preset input of `U`, or an earlier new half query of `M` is a preset step. -/
theorem presetHit_rooted {named : Bytes → Bytes} {T : Tables} {ℓ₀ M : SplitLog}
    (hc : Consistent T M) {R : KeccakState → Prop} (hR : ∀ x, R x → cap8 x = zero8) {s : ℕ}
    {cs : List KeccakState} (hr : RootedCalls R T cs) (hl : LaidOut T M s cs)
    (hlen : s + 2 * cs.length ≤ M.length) {i : ℕ} (hi : i < cs.length) {j : ℕ}
    (hj : j = s + 2 * i ∨ j = s + 2 * i + 1) (hhit : PresetHit ℓ₀ M j)
    (hf : ¬ Flags named (M.take j)) :
    (R cs[i] ∧ cs[i] ∈ uDom ℓ₀) ∨
      ∃ i' < j, ∃ e, M[i']? = some e ∧ IsNew (M.take i') e.1 ∧ PresetBad ℓ₀ False e := by
  have hji : s + 2 * i ≤ j := by rcases hj with h | h <;> omega
  have hjM : j < M.length := by rcases hj with h | h <;> omega
  have hℓlen : (M.take j).length = j := by rw [List.length_take]; omega
  have hcℓ := hc.take j
  have hlℓ := hl.take j
  have hfwd : ∀ i' (hi' : i' < cs.length), i' < i → FwdEdge T (M.take j) cs[i'] :=
    fun i' hi' hlt ↦ fwdEdge_of_rooted hcℓ hf hR hr hlℓ i' hi' (by omega)
  have hcont : ∀ x', FwdEdge T (M.take j) x' → ∃ k < j, ∃ e, M[k]? = some e ∧
      IsNew (M.take k) e.1 ∧ e = (.fwd .v (T.1 x'), T.perm x') := fun x' hx' ↦ by
    obtain ⟨k, hk, hek, hfk⟩ := hx'.entry hcℓ
    obtain ⟨m, hm, hm1, -⟩ := hfk
    rw [hek] at hm
    simp only [HalfQuery.fwd.injEq, true_and] at hm
    rw [← hm, List.take_take, Nat.min_eq_left (by omega)] at hm1
    refine ⟨k, by omega, _, ?_, hm1, rfl⟩
    rw [← hek, ← List.getElem?_eq_getElem hk, List.getElem?_take_of_lt (by omega)]
  obtain ⟨e, hej, hnew, hnot⟩ := hhit
  obtain ⟨hU, hV⟩ := hl i hi (by omega)
  rcases hj with rfl | rfl
  · -- the `U` half
    rw [hU] at hej
    cases hej
    have hx : cs[i] ∈ uDom ℓ₀ := not_not.mp hnot
    rcases hr i hi with h | ⟨i', hi', hc'⟩
    · exact Or.inl ⟨h, hx⟩
    · right
      obtain ⟨k, hk, e', he', hn', rfl⟩ := hcont _ (hfwd i' (lt_trans hi' hi) hi')
      exact ⟨k, hk, _, he', hn', Or.inl ⟨_, rfl, Or.inl (List.mem_map.mpr ⟨cs[i], hx, hc'⟩)⟩⟩
  · -- the `V` half
    rw [hV] at hej
    cases hej
    have hm : T.1 cs[i] ∈ vDom ℓ₀ := not_not.mp hnot
    have hu : cs[i] ∈ uDom (M.take (s + 2 * i + 1)) := by
      have h1 : (M.take (s + 2 * i + 1))[s + 2 * i]? = some (.fwd .u cs[i], T.1 cs[i]) := by
        rw [List.getElem?_take_of_lt (by omega), hU]
      exact mem_uDom_of_mem (List.mem_of_getElem? h1)
    have hcap : cap8 cs[i] = zero8 ∨
        ∃ x', FwdEdge T (M.take (s + 2 * i + 1)) x' ∧ cap8 cs[i] = cap8 (T.perm x') := by
      rcases hr i hi with h | ⟨i', hi', hc'⟩
      · exact Or.inl (hR _ h)
      · exact Or.inr ⟨_, hfwd i' (lt_trans hi' hi) hi', hc'⟩
    obtain ⟨k, hk, hek, hnk⟩ := first_fwdU_of_chain hcℓ hf hu hcap
    rw [List.take_take, Nat.min_eq_left (by omega)] at hnk
    right
    refine ⟨k, by omega, (.fwd .u cs[i], T.1 cs[i]), ?_, hnk, Or.inr ⟨cs[i], rfl, hm⟩⟩
    rw [← hek, ← List.getElem?_eq_getElem hk, List.getElem?_take_of_lt (by omega)]

/-! ## The salted challenger's calls -/

theorem absorbCalls_ne_nil (f : KeccakState → KeccakState) :
    ∀ (n : ℕ) (s : KeccakState) (data : Bytes), absorbCalls f n s data ≠ []
  | 0, _, _ => by simp [absorbCalls]
  | _ + 1, _, _ => by simp [absorbCalls]

/-- **An absorption ends at its last call's answer.** -/
theorem absorbWith_eq_getLast (f : KeccakState → KeccakState) :
    ∀ (n : ℕ) (s : KeccakState) (data : Bytes),
      Id.run (absorbWith (fun s ↦ pure (f s)) n s data) =
        f ((absorbCalls f n s data).getLast (absorbCalls_ne_nil f n s data))
  | 0, s, data => rfl
  | n + 1, s, data => by
    have := absorbWith_eq_getLast f n (f (blockInput s (data.take rate))) (data.drop rate)
    simp only [absorbCalls]
    rw [List.getLast_cons (absorbCalls_ne_nil f n _ _), ← this]
    rfl

/-- **The seed is the digest of the seed's last call's answer.** -/
theorem splitSeed_eq (G : SaltedGuest) (T : Tables) (salt : Salt) :
    splitSeed G T salt = laneDigest (T.perm ((absorbCalls T.perm
      ((saltString G salt).length / rate) (Vector.replicate 25 0) (saltString G salt)).getLast
        (absorbCalls_ne_nil _ _ _ _))) := by
  rw [← absorbWith_eq_getLast T.perm _ (Vector.replicate 25 0) (saltString G salt)]
  rfl

theorem rate_le_saltString (G : SaltedGuest) (salt : Salt) : rate ≤ (saltString G salt).length := by
  rw [saltString, List.length_append, digestBytes_length, length_ivInput]
  have : 1 ≤ 2 ^ G.program.logSize := Nat.one_le_two_pow
  unfold rate
  omega

theorem rate_le_keyedInput (seed : Digest) (x : Bytes) : rate ≤ (keyedInput seed x).length := by
  rw [length_keyedInput]
  unfold rate
  omega

/-- **The salted challenger's calls are rooted**: the seed's at the salt, the listing calls at the
seed, the referee's at the salt and the seed. -/
theorem rootedCalls_salted (G : SaltedGuest) (T : Tables) (salt : Salt) (out : SaltedOutput)
    (L : SplitLog) :
    RootedCalls (InRoot salt) T (absorbCalls T.perm ((saltString G salt).length / rate)
        (Vector.replicate 25 0) (saltString G salt)) ∧
      RootedCalls (InRoot (splitSeed G T salt)) T (out.1.flatMap fun x ↦
        absorbCalls T.perm ((keyedInput (splitSeed G T salt) x).length / rate)
          (Vector.replicate 25 0) (keyedInput (splitSeed G T salt) x)) ∧
      RootedCalls (fun x ↦ InRoot salt x ∨ InRoot (splitSeed G T salt) x) T
        (refereeCalls T (saltedReferee G salt out L)) := by
  set seed := splitSeed G T salt
  have h₁ := rootedCalls_absorb T salt (data := saltString G salt) (List.prefix_append _ _)
    (rate_le_saltString G salt)
  refine ⟨h₁, rootedCalls_flatMap _ _ (fun x _ ↦ rootedCalls_absorb T seed
    (Recursion.Salted.prefix_keyedInput seed x) (rate_le_keyedInput seed x)), ?_⟩
  rw [saltedReferee, refereeCalls_eq]
  refine (h₁.mono fun _ h ↦ Or.inl h).append (rootedCalls_flatMap _ _ fun v hv ↦ ?_)
  obtain ⟨z, -, rfl⟩ := List.mem_map.mp hv
  refine (rootedCalls_verify₂ _ T G.program _ _ _ z.2 ?_).mono fun _ h ↦ Or.inr h
  simp only [dictOf, ↓reduceIte]
  rfl

/-- A step before the first preset hit that is new in `M` is new after the preset edges. -/
theorem isNew_of_not_presetHit {ℓ₀ M : SplitLog} {i : ℕ} (h : ¬ PresetHit ℓ₀ M i)
    {e : HalfQuery × KeccakState} (he : M[i]? = some e) (hn : IsNew (M.take i) e.1) :
    IsNew (ℓ₀ ++ M.take i) e.1 :=
  (isNew_append _ _ _).mpr ⟨by_contra fun hn' ↦ h ⟨e, he, hn, hn'⟩, hn⟩

/-- **The salted challenger's first preset hit.** In the log of the seed's calls, the adversary's
half queries `r`, none of which the preset edges answer, the listing calls and the referee's
calls, at the first preset hit, off the flags before it, the salt is the digest of a preset input
of `U`, or an earlier half query new after the preset edges is a preset step. -/
theorem presetHit_salted {named : Bytes → Bytes} (G : SaltedGuest) {T : Tables} {ℓ₀ : SplitLog}
    (salt : Salt) (out : SaltedOutput) (r : SplitLog) {L : SplitLog}
    (hL : L = seedLog G T salt ++ r ++ listingLog T (splitSeed G T salt) out.1)
    (hc : Consistent T (mainLog T (saltedReferee G salt out L) L)) (hr : ∀ e ∈ r, IsNew ℓ₀ e.1)
    {j : ℕ} (hj : PresetHit ℓ₀ (mainLog T (saltedReferee G salt out L) L) j)
    (hmin : ∀ i < j, ¬ PresetHit ℓ₀ (mainLog T (saltedReferee G salt out L) L) i)
    (hf : ¬ Flags named ((mainLog T (saltedReferee G salt out L) L).take j)) :
    salt ∈ (uDom ℓ₀).map laneDigest ∨ ∃ i < j, ∃ e,
      (mainLog T (saltedReferee G salt out L) L)[i]? = some e ∧
        IsNew (ℓ₀ ++ (mainLog T (saltedReferee G salt out L) L).take i) e.1 ∧
        PresetBad ℓ₀ (i < 2 * saltBlocks G) e := by
  obtain ⟨hR₁, hR₂, hR₃⟩ := rootedCalls_salted G T salt out L
  set seed := splitSeed G T salt
  set M := mainLog T (saltedReferee G salt out L) L
  set cs₁ := absorbCalls T.perm ((saltString G salt).length / rate) (Vector.replicate 25 0)
    (saltString G salt)
  set cs₂ := out.1.flatMap fun x ↦ absorbCalls T.perm ((keyedInput seed x).length / rate)
    (Vector.replicate 25 0) (keyedInput seed x)
  set cs₃ := refereeCalls T (saltedReferee G salt out L)
  have hM : M = cs₁.flatMap (callHalves T) ++ r ++ cs₂.flatMap (callHalves T) ++
      cs₃.flatMap (callHalves T) := by
    have e : M = L ++ cs₃.flatMap (callHalves T) := rfl
    rw [e, hL]
    simp only [seedLog, keccakLog, listingLog, cs₂, List.flatMap_assoc]
    rfl
  have h₁ : (cs₁.flatMap (callHalves T)).length = 2 * saltBlocks G := length_seedLog G T salt
  have hk₁ : cs₁.length = saltBlocks G := by
    rw [length_flatMap_callHalves] at h₁; omega
  have hlen₂ := length_flatMap_callHalves T cs₂
  have hlen₃ := length_flatMap_callHalves T cs₃
  have hMlen : M.length = 2 * saltBlocks G + r.length + 2 * cs₂.length + 2 * cs₃.length := by
    rw [hM]; simp only [List.length_append]; omega
  have hk₁' : (absorbCalls T.perm ((saltString G salt).length / rate) (Vector.replicate 25 0)
      (saltString G salt)).length = saltBlocks G := hk₁
  -- the conversion of a step before the hit
  have hconvF : (∃ i' < j, ∃ e, M[i']? = some e ∧ IsNew (M.take i') e.1 ∧
      PresetBad ℓ₀ False e) → ∃ i < j, ∃ e, M[i]? = some e ∧ IsNew (ℓ₀ ++ M.take i) e.1 ∧
        PresetBad ℓ₀ (i < 2 * saltBlocks G) e := fun h ↦ by
    obtain ⟨i', hi', e, he, hn, hb⟩ := h
    exact ⟨i', hi', e, he, isNew_of_not_presetHit (hmin i' hi') he hn, hb.mono fun h ↦ h.elim⟩
  have hlay₁ : LaidOut T M 0 cs₁ := by
    have := laidOut_flatMap T [] (r ++ cs₂.flatMap (callHalves T) ++ cs₃.flatMap (callHalves T))
      cs₁
    rw [hM]
    simpa only [List.nil_append, List.length_nil, List.append_assoc] using this
  -- the seed's root: the seed's last call completed forward among the seed's calls
  have hseed : 2 * saltBlocks G ≤ j → seed ∈ (uDom ℓ₀).map laneDigest →
      ∃ i < j, ∃ e, M[i]? = some e ∧ IsNew (ℓ₀ ++ M.take i) e.1 ∧
        PresetBad ℓ₀ (i < 2 * saltBlocks G) e := fun hj₁ hs ↦ by
    have hne : cs₁ ≠ [] := absorbCalls_ne_nil _ _ _ _
    have hpos : 0 < cs₁.length := List.length_pos_of_ne_nil hne
    set idx := cs₁.length - 1
    have hidx : idx < cs₁.length := by omega
    have hfe := fwdEdge_of_rooted (hc.take j) hf (R := InRoot salt) (fun _ h ↦ h.1) hR₁
      (hlay₁.take j) idx hidx (by rw [List.length_take]; omega)
    obtain ⟨k, hk, hek, hfk⟩ := hfe.entry (hc.take j)
    obtain ⟨m, hm, hm1, -⟩ := hfk
    rw [hek] at hm
    simp only [HalfQuery.fwd.injEq, true_and] at hm
    rw [← hm] at hm1
    have hklt : k < 2 * saltBlocks G := by
      by_contra hge
      push Not at hge
      obtain ⟨-, hV⟩ := hlay₁ idx hidx (by omega)
      apply hm1
      have hp : (M.take j)[2 * idx + 1]? = some (.fwd .v (T.1 cs₁[idx]), T.perm cs₁[idx]) := by
        rw [List.getElem?_take_of_lt (by omega)]
        simpa using hV
      have hp' := List.getElem?_eq_some_iff.mp hp
      refine mem_vDom_take_of_lt (i := 2 * idx + 1) (by omega) hp'.1 ?_
      rw [hp'.2]
      rfl
    have hkj : k < j := by rw [List.length_take] at hk; omega
    have hMk : M[k]? = some (.fwd .v (T.1 cs₁[idx]), T.perm cs₁[idx]) := by
      rw [← hek, ← List.getElem?_eq_getElem hk, List.getElem?_take_of_lt hkj]
    have hnk : IsNew (M.take k) (.fwd .v (T.1 cs₁[idx])) := by
      show T.1 cs₁[idx] ∉ vDom (M.take k)
      rw [List.take_take, Nat.min_eq_left hkj.le] at hm1
      exact hm1
    refine ⟨k, hkj, _, hMk, isNew_of_not_presetHit (hmin k hkj) hMk hnk,
      Or.inl ⟨_, rfl, Or.inr ⟨hklt, ?_⟩⟩⟩
    have hseed' : seed = laneDigest (T.perm cs₁[idx]) := by
      show splitSeed G T salt = _
      rw [splitSeed_eq, List.getLast_eq_getElem]
    rw [← hseed']
    exact hs
  obtain ⟨e, hej, hnew, hnot⟩ := hj
  have hjM : j < M.length := by
    rcases (List.getElem?_eq_some_iff.mp hej) with ⟨h, -⟩; exact h
  have hsplit : ∀ s : ℕ, s ≤ j → j < s + 2 * ((j - s) / 2 + 1) →
      j = s + 2 * ((j - s) / 2) ∨ j = s + 2 * ((j - s) / 2) + 1 := fun s h₁ _ ↦ by omega
  rcases Nat.lt_or_ge j (2 * saltBlocks G) with hb₁ | hb₁
  · -- the seed's calls
    have hi : j / 2 < cs₁.length := by omega
    rcases presetHit_rooted hc (fun _ h ↦ h.1) hR₁ hlay₁ (by omega) hi
        (by have := hsplit 0 (by omega) (by omega); simpa using this) ⟨e, hej, hnew, hnot⟩ hf with
      ⟨hroot, hx⟩ | h
    · left
      exact List.mem_map.mpr ⟨_, hx, hroot.2⟩
    · exact Or.inr (hconvF h)
  rcases Nat.lt_or_ge j (2 * saltBlocks G + r.length) with hb₂ | hb₂
  · -- the adversary's half queries
    exfalso
    apply hnot
    apply hr
    have : M[j]? = r[j - 2 * saltBlocks G]? := by
      rw [hM, List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega), h₁,
        List.getElem?_append_left (by omega)]
    rw [this] at hej
    exact List.mem_of_getElem? hej
  rcases Nat.lt_or_ge j (2 * saltBlocks G + r.length + 2 * cs₂.length) with hb₃ | hb₃
  · -- the listing calls
    have hlay₂ : LaidOut T M (2 * saltBlocks G + r.length) cs₂ := by
      have := laidOut_flatMap T (cs₁.flatMap (callHalves T) ++ r) (cs₃.flatMap (callHalves T)) cs₂
      rw [hM]
      simpa only [List.length_append, h₁] using this
    have hi : (j - (2 * saltBlocks G + r.length)) / 2 < cs₂.length := by omega
    rcases presetHit_rooted hc (fun _ h ↦ h.1) hR₂ hlay₂ (by omega) hi
        (hsplit _ hb₂ (by omega)) ⟨e, hej, hnew, hnot⟩ hf with ⟨hroot, hx⟩ | h
    · right
      exact hseed hb₁ (List.mem_map.mpr ⟨_, hx, hroot.2⟩)
    · exact Or.inr (hconvF h)
  · -- the referee's calls
    have hlay₃ : LaidOut T M (2 * saltBlocks G + r.length + 2 * cs₂.length) cs₃ := by
      have := laidOut_flatMap T (cs₁.flatMap (callHalves T) ++ r ++ cs₂.flatMap (callHalves T))
        [] cs₃
      rw [hM]
      simpa only [List.length_append, h₁, hlen₂, List.append_nil] using this
    have hi : (j - (2 * saltBlocks G + r.length + 2 * cs₂.length)) / 2 < cs₃.length := by omega
    rcases presetHit_rooted hc (fun _ h ↦ h.elim (fun h ↦ h.1) fun h ↦ h.1) hR₃ hlay₃ (by omega) hi
        (hsplit _ hb₃ (by omega)) ⟨e, hej, hnew, hnot⟩ hf with ⟨hroot | hroot, hx⟩ | h
    · left
      exact List.mem_map.mpr ⟨_, hx, hroot.2⟩
    · right
      exact hseed hb₁ (List.mem_map.mpr ⟨_, hx, hroot.2⟩)
    · exact Or.inr (hconvF h)

/-! ## The steps after the preset edges -/

/-- **A flag or a preset step** after the preset edges `ℓ₀`: a new half query bad on the log after
`ℓ₀`, or a preset step, the seed's phase the first `K` entries after `ℓ₀`. -/
def FPStep (ℓ₀ : SplitLog) (named : Bytes → Bytes) (K : ℕ) (ℓ : SplitLog)
    (e : HalfQuery × KeccakState) (_ : Tables) : Prop :=
  IsNew ℓ e.1 ∧ (BadStep named (ℓ.drop ℓ₀.length) e ∨ PresetBad ℓ₀ (ℓ.length < ℓ₀.length + K) e)

/-- A step at position `j` of a log after the preset edges. -/
theorem stepEv_after {Step : SplitLog → HalfQuery × KeccakState → Tables → Prop} {T : Tables}
    (ℓ₀ L : SplitLog) {start j : ℕ} (hj : start ≤ j) {e : HalfQuery × KeccakState}
    (he : L[j]? = some e) (h : Step (ℓ₀ ++ L.take j) e T) :
    StepEv Step T (ℓ₀.length + start) (ℓ₀ ++ L) := by
  refine ⟨ℓ₀.length + j, e, by omega, ?_, ?_⟩
  · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact he
  · rw [List.take_length_add_append]; exact h

/-- **A flag after no preset hit is a step after the preset edges.** -/
theorem stepEv_flags_after (named : Bytes → Bytes) (T : Tables) (ℓ₀ L : SplitLog) (K : ℕ)
    (hnew : ∀ i e, L[i]? = some e → IsNew (L.take i) e.1 → IsNew ℓ₀ e.1) (h : Flags named L) :
    StepEv (FPStep ℓ₀ named K) T ℓ₀.length (ℓ₀ ++ L) := by
  obtain ⟨i, hi, hb⟩ := h
  have he : L[i]? = some L[i] := List.getElem?_eq_getElem hi
  have h0 := stepEv_after (Step := FPStep ℓ₀ named K) (T := T) ℓ₀ L (Nat.zero_le i) he
    ⟨(isNew_append _ _ _).mpr ⟨hnew i _ he hb.1, hb.1⟩, Or.inl (by rw [List.drop_left]; exact hb)⟩
  simpa using h0

/-- **A trial after no preset hit is a trial after the preset edges**, its records read off the
log after them. -/
theorem stepEv_trialSteps_after {P : VerifierProgram Bool} {w : ℕ} {δ : ℝ≥0∞}
    (Gt : GroupTest P w δ) (rec : SplitLog → KeccakState → Compile.Rom.Shape) (T : Tables)
    (ℓ₀ L : SplitLog) (start : ℕ)
    (hnew : ∀ i e, L[i]? = some e → IsNew (L.take i) e.1 → IsNew ℓ₀ e.1)
    (h : StepEv (TrialSteps Gt rec) T start L) :
    StepEv (TrialSteps Gt fun ℓ ↦ rec (ℓ.drop ℓ₀.length)) T (ℓ₀.length + start) (ℓ₀ ++ L) := by
  obtain ⟨j, e, hj, hej, hstep⟩ := h
  refine stepEv_after ℓ₀ L hj hej ?_
  have hjL : j < L.length := (List.getElem?_eq_some_iff.mp hej).1
  rcases hstep with ⟨x, hx, hn, hv⟩ | ⟨m, hm, hn, i, x, hi, hni, hmv, hhit⟩
  · left
    have hn' := hnew j e hej (by rw [hx]; exact hn)
    rw [hx] at hn'
    refine ⟨x, hx, (isNew_append _ _ _).mpr ⟨hn', hn⟩, ?_⟩
    simp only [List.drop_left, List.append_assoc, vDom_append_log, List.mem_append]
    exact Or.inr (by simpa only [vDom_append_log, List.mem_append] using hv)
  · right
    have hn' := hnew j e hej (by rw [hm]; exact hn)
    rw [hm] at hn'
    have hij : i < j := by
      have := (List.getElem?_eq_some_iff.mp hi).1
      rw [List.length_take] at this
      omega
    have hLi : L[i]? = some (.fwd .u x, m) := by
      rw [← hi, List.getElem?_take_of_lt hij]
    have hti : (L.take j).take i = L.take i := by
      rw [List.take_take, Nat.min_eq_left hij.le]
    rw [hti] at hni hmv hhit
    have hu := hnew i _ hLi hni
    refine ⟨m, hm, (isNew_append _ _ _).mpr ⟨hn', hn⟩, ℓ₀.length + i, x, ?_, ?_, ?_, ?_⟩
    · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact hi
    · rw [List.take_length_add_append, hti]
      exact (isNew_append _ _ _).mpr ⟨hu, hni⟩
    · simp only [List.take_length_add_append, List.drop_left, hti]
      exact hmv
    · simp only [List.take_length_add_append, List.drop_left, hti]
      exact hhit

/-! ## The inclusion -/

/-- The adversary's records after `k` preset entries: the salted record of the log after them. -/
noncomputable def presetRecA (G : SaltedGuest) (salt : Salt) (k : ℕ) :
    SplitLog → KeccakState → Compile.Rom.Shape :=
  fun ℓ ↦ saltedRec G salt (ℓ.drop k).length (ℓ.drop k) (ℓ.drop k)

/-- The referee's records after `k` preset entries, the adversary's log `ℓA`. -/
noncomputable def presetRecR (G : SaltedGuest) (salt : Salt) (k : ℕ) (ℓA : SplitLog) :
    SplitLog → KeccakState → Compile.Rom.Shape :=
  fun ℓ ↦ saltedRec G salt (ℓA.drop k).length (ℓA.drop k) (ℓ.drop k)

/-- **A salted proof escape from preset edges** is a salt in the preset inputs' digests, a flag or a
preset step after the preset edges, or a trial's hit after them. -/
theorem presetSalted_inclusion (G : SaltedGuest) {T : Tables} {ℓ₀ : SplitLog} (salt : Salt)
    (out : SaltedOutput) (r : SplitLog) {L : SplitLog}
    (hL : L = seedLog G T salt ++ r ++ listingLog T (splitSeed G T salt) out.1)
    (hcr : Consistent T r) (hr : ∀ e ∈ r, IsNew ℓ₀ e.1) (hesc : SaltedProofEscape G salt T out) :
    salt ∈ (uDom ℓ₀).map laneDigest ∨
      StepEv (FPStep ℓ₀ (saltedNamed G salt) (2 * saltBlocks G)) T ℓ₀.length
        (ℓ₀ ++ mainLog T (saltedReferee G salt out L) L) ∨
      StepEv (TrialSteps (anyTest (saltedStmts G.program) (saltedTest G))
        (presetRecA G salt ℓ₀.length)) T ℓ₀.length (ℓ₀ ++ L) ∨
      StepEv (TrialSteps (anyTest (saltedStmts G.program) (saltedTest G))
        (presetRecR G salt ℓ₀.length (ℓ₀ ++ L))) T (ℓ₀ ++ L).length
        (ℓ₀ ++ mainLog T (saltedReferee G salt out L) L) := by
  classical
  set M := mainLog T (saltedReferee G salt out L) L
  have hcA : Consistent T L := fun e he ↦ by
    rw [hL] at he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact consistent_seedLog G T salt e he
      · exact hcr e he
    · exact consistent_listingLog T _ _ e he
  have hc : Consistent T M := consistent_mainLog hcA _
  have hpre : seedLog G T salt <+: L := by
    rw [hL, List.append_assoc]; exact List.prefix_append _ _
  have hlist : ∀ e ∈ listingLog T (splitSeed G T salt) out.1, e ∈ L := fun e he ↦ by
    rw [hL]; exact List.mem_append_right _ he
  by_cases H : ∃ j, PresetHit ℓ₀ M j
  · set j := Nat.find H
    have hj : PresetHit ℓ₀ M j := Nat.find_spec H
    have hmin : ∀ i < j, ¬ PresetHit ℓ₀ M i := fun i hi ↦ Nat.find_min H hi
    by_cases hf : Flags (saltedNamed G salt) (M.take j)
    · right; left
      obtain ⟨i, hi, hb⟩ := hf
      have hij : i < j := by rw [List.length_take] at hi; omega
      have he : M[i]? = some (M.take j)[i] := by
        rw [← List.getElem?_take_of_lt hij]; exact List.getElem?_eq_getElem hi
      rw [List.take_take, Nat.min_eq_left hij.le] at hb
      have h0 := stepEv_after (Step := FPStep ℓ₀ (saltedNamed G salt) (2 * saltBlocks G)) (T := T)
        ℓ₀ M (Nat.zero_le i) he
        ⟨isNew_of_not_presetHit (hmin i hij) he hb.1, Or.inl (by rw [List.drop_left]; exact hb)⟩
      simpa using h0
    · rcases presetHit_salted G salt out r hL hc hr hj hmin hf with hs | ⟨i, hi, e, he, hn, hb⟩
      · exact Or.inl hs
      · right; left
        have hiM : i < M.length := (List.getElem?_eq_some_iff.mp he).1
        have h0 := stepEv_after (Step := FPStep ℓ₀ (saltedNamed G salt) (2 * saltBlocks G)) (T := T)
          ℓ₀ M (Nat.zero_le i) he ⟨hn, Or.inr (hb.mono fun h ↦ by
            rw [List.length_append, List.length_take, Nat.min_eq_left hiM.le]; omega)⟩
        simpa using h0
  · push Not at H
    have hnew : ∀ i e, M[i]? = some e → IsNew (M.take i) e.1 → IsNew ℓ₀ e.1 :=
      fun i e he hn ↦ by_contra fun h ↦ H i ⟨e, he, hn, h⟩
    by_cases hf : Flags (saltedNamed G salt) M
    · exact Or.inr (Or.inl (stepEv_flags_after _ T ℓ₀ M _ hnew hf))
    rcases recover_salted G T salt hcA hpre hlist hesc hf with h | h
    · right; right; left
      have hnewL : ∀ i e, L[i]? = some e → IsNew (L.take i) e.1 → IsNew ℓ₀ e.1 := by
        intro i e he hn
        have hiL : i < L.length := (List.getElem?_eq_some_iff.mp he).1
        refine hnew i e ?_ ?_
        · rw [show M = L ++ refereeLog T (saltedReferee G salt out L) from rfl,
            List.getElem?_append_left hiL]; exact he
        · rw [show M = L ++ refereeLog T (saltedReferee G salt out L) from rfl,
            List.take_append_of_le_length hiL.le]; exact hn
      have h0 := stepEv_trialSteps_after _ _ T ℓ₀ L 0 hnewL h
      rw [Nat.add_zero] at h0
      exact h0
    · right; right; right
      have e1 : presetRecR G salt ℓ₀.length (ℓ₀ ++ L) =
          fun ℓ ↦ saltedRec G salt L.length L (ℓ.drop ℓ₀.length) := by
        unfold presetRecR
        rw [List.drop_left]
      rw [e1, List.length_append]
      exact stepEv_trialSteps_after _ _ T ℓ₀ M L.length hnew h

/-! ## The bound from preset edges -/

/-- **A flag or a preset step** is raised on at most the two costs of the completions of `ℓ`. -/
theorem sum_ext_fpStep_le (ℓ₀ ℓ : SplitLog) (named : Bytes → Bytes) (K : ℕ) (q : HalfQuery) :
    ∑ T ∈ ext ℓ, ind (FPStep ℓ₀ named K ℓ (q, T.ans q) T) ≤
      (pFlagAt (ℓ.drop ℓ₀.length).length ℓ.length +
        pPreset ℓ₀.length ℓ.length (ℓ.length < ℓ₀.length + K)) * (ext ℓ).card := by
  calc ∑ T ∈ ext ℓ, ind (FPStep ℓ₀ named K ℓ (q, T.ans q) T)
      ≤ ∑ T ∈ ext ℓ, (ind (IsNew ℓ q ∧ BadStep named (ℓ.drop ℓ₀.length) (q, T.ans q)) +
          ind (IsNew ℓ q ∧ PresetBad ℓ₀ (ℓ.length < ℓ₀.length + K) (q, T.ans q))) :=
        Finset.sum_le_sum fun T _ ↦ (ind_mono fun h ↦ h.2.imp (⟨h.1, ·⟩) (⟨h.1, ·⟩)).trans
          (ind_or_le _ _)
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, add_mul]
        exact add_le_add (sum_ext_badStep_le named _ ℓ q) (sum_ext_presetBad_le ℓ₀ ℓ _ q)

/-- The cost of a preset step's root of the seed after `p` preset edges and `n` half queries. -/
noncomputable def pSeedRoot (p n : ℕ) : ℝ≥0∞ :=
  p * 2 ^ 1344 / (2 ^ 1600 - ((p + n : ℕ) : ℝ≥0∞))

/-- The cost of a flag or a preset step off the seed's root after `p` preset edges and `n` half
queries. -/
noncomputable def pFlagPreset (p n : ℕ) : ℝ≥0∞ :=
  pFlagAt n (p + n) + p * (2 ^ 1088 + 1) / (2 ^ 1600 - ((p + n : ℕ) : ℝ≥0∞))

/-- **The bound from preset edges**: the salt a digest of one of `p` preset inputs, the flags and
the preset steps of `n` half queries, the roots of the seed among the `2k` calls of the seed, the
aliases and the trials. -/
noncomputable def presetProofBound (k n p : ℕ) : ℝ≥0∞ :=
  p * 2⁻¹ ^ 256 + n * pFlagPreset p n + 2 * k * pSeedRoot p n +
    n * (aDisc (p + n + 2 ^ 37) +
      ((2 : ℝ≥0∞)⁻¹ ^ 128 + eCouple groupStates (p + n + 2 ^ 37 + 2 * groupStates + 2)) / 2)

theorem pPreset_mono {p m m' : ℕ} (h : m ≤ m') (seedPhase : Prop) [Decidable seedPhase] :
    pPreset p m seedPhase ≤ pPreset p m' seedPhase := by
  unfold pPreset
  have h' : (m : ℝ≥0∞) ≤ m' := by exact_mod_cast h
  exact ENNReal.div_le_div le_rfl (tsub_le_tsub_left h' _)

/-- **The salted proof escape from preset edges, for one salt**, the adversary simulating the
preset edges and run after them: the salt a preset input's digest, and the flags, the preset
steps and the trials of the engine. -/
theorem sum_ext_presetSalted_le (G : SaltedGuest) (B : SaltedSplitAdversary) {Q : ℕ}
    (hB : ∀ salt seed, QueryCostThenAtMost (B salt seed) halfCost outputCost Q) (salt : Salt)
    (ℓ₀ : SplitLog)
    (hnew : ∀ (T : Tables) (seed : Digest) (ℓ : SplitLog) {y : SaltedOutput × SplitLog},
      y ∈ support ((simulateQ (loggedSplit T) (B salt seed)).run ℓ) →
        ∃ r, y.2 = ℓ ++ r ∧ ∀ e ∈ r, IsNew ℓ₀ e.1) :
    ∑ T ∈ ext ℓ₀, Pr{let z ← (simulateQ (loggedSplit T) (seededSplit G B salt)).run ℓ₀}[
          SaltedProofEscape G salt T z.1] ≤
      (ind (salt ∈ (uDom ℓ₀).map laneDigest) +
        ((Q + 4 * saltBlocks G : ℕ) * pFlagPreset ℓ₀.length (Q + 4 * saltBlocks G) +
          ((ℓ₀.length + 2 * saltBlocks G - ℓ₀.length : ℕ) : ℝ≥0∞) *
            pSeedRoot ℓ₀.length (Q + 4 * saltBlocks G)) +
        ((Q + 4 * saltBlocks G : ℕ) * (aDisc (ℓ₀.length + (Q + 4 * saltBlocks G) + 2 ^ 37) +
          ((2 : ℝ≥0∞)⁻¹ ^ 128 + eCouple groupStates
            (ℓ₀.length + (Q + 4 * saltBlocks G) + 2 ^ 37 + 2 * groupStates + 2)) / 2) +
          (openU ℓ₀ : ℝ≥0∞) * (((2 : ℝ≥0∞)⁻¹ ^ 128 + eCouple groupStates
            (ℓ₀.length + (Q + 4 * saltBlocks G) + 2 ^ 37 + 2 * groupStates + 2)) / 2))) *
        (ext ℓ₀).card := by
  classical
  have hA := queryCost_seededSplit G B hB salt
  have hR : ∀ (z : SaltedOutput) (ℓA : SplitLog),
      IsTotalQueryBound (saltedReferee G salt z (ℓA.drop ℓ₀.length))
        (saltBlocks G + z.2.length * verifierQueries) :=
    fun z ℓA ↦ isTotalQueryBound_saltedReferee G salt z _
  -- the inclusion on every run
  have hinc : ∀ T ∈ ext ℓ₀,
      Pr{let z ← (simulateQ (loggedSplit T) (seededSplit G B salt)).run ℓ₀}[
          SaltedProofEscape G salt T z.1] ≤
        ind (salt ∈ (uDom ℓ₀).map laneDigest) +
          (Pr{let z ← (simulateQ (loggedSplit T) (seededSplit G B salt)).run ℓ₀}[
              StepEv (FPStep ℓ₀ (saltedNamed G salt) (2 * saltBlocks G)) T ℓ₀.length z.2 ∨
                StepEv (FPStep ℓ₀ (saltedNamed G salt) (2 * saltBlocks G)) T z.2.length
                  (mainLog T (saltedReferee G salt z.1 (z.2.drop ℓ₀.length)) z.2)] +
            Pr{let z ← (simulateQ (loggedSplit T) (seededSplit G B salt)).run ℓ₀}[
              StepEv (TrialSteps (anyTest (saltedStmts G.program) (saltedTest G))
                (presetRecA G salt ℓ₀.length)) T ℓ₀.length z.2 ∨
                StepEv (TrialSteps (anyTest (saltedStmts G.program) (saltedTest G))
                  (presetRecR G salt ℓ₀.length z.2)) T z.2.length
                  (mainLog T (saltedReferee G salt z.1 (z.2.drop ℓ₀.length)) z.2)]) := by
    intro T hT
    refine (prEvent_mono_of_support _ _ _ fun z hz hE ↦ ?_).trans
      ((prEvent_const_or_le _ _ _).trans (add_le_add le_rfl (prEvent_or_le _ _ _)))
    rw [run_seededSplit, support_map, Set.mem_image] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨r, hr, hnewr⟩ := hnew T _ _ hy
    obtain ⟨r', hr', hcr', -⟩ := log_of_mem_support T (B salt (splitSeed G T salt)) Q
      (hB _ _).queryCostAtMost _ hy
    rw [hr] at hr'
    have hrr : r = r' := List.append_cancel_left hr'
    subst hrr
    obtain ⟨L, hL⟩ : ∃ L, L = seedLog G T salt ++ r ++ listingLog T (splitSeed G T salt) y.1.1 :=
      ⟨_, rfl⟩
    have hz2 : y.2 ++ listingLog T (splitSeed G T salt) y.1.1 = ℓ₀ ++ L := by
      rw [hr, hL]; simp only [List.append_assoc]
    have hdrop : (ℓ₀ ++ L).drop ℓ₀.length = L := List.drop_left
    have hmain : mainLog T (saltedReferee G salt y.1 ((ℓ₀ ++ L).drop ℓ₀.length)) (ℓ₀ ++ L) =
        ℓ₀ ++ mainLog T (saltedReferee G salt y.1 L) L := by
      simp only [mainLog, hdrop, List.append_assoc]
    simp only [hz2, hmain]
    rcases presetSalted_inclusion G salt y.1 r hL hcr' hnewr hE with h | h | h | h
    · exact Or.inl h
    · right; left
      refine (stepEv_append_imp (ℓA := ℓ₀ ++ L) (R := refereeLog T (saltedReferee G salt y.1 L))
        (by rw [List.append_assoc]; exact h)).imp id fun h' ↦ ?_
      rw [List.append_assoc] at h'
      exact h'
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  set k := ℓ₀.length
  set n := Q + 4 * saltBlocks G
  set K := 2 * saltBlocks G
  set c : SplitLog → HalfQuery → ℝ≥0∞ :=
    fun ℓ _ ↦ pFlagAt n (k + n) + pPreset k (k + n) (ℓ.length < k + K)
  set Φ : SplitLog → ℝ≥0∞ := fun ℓ ↦ ((k + K - ℓ.length : ℕ) : ℝ≥0∞) * pSeedRoot k n
  have hS : ∀ (ℓ : SplitLog) (q : HalfQuery), ℓ.length < k + n →
      ∑ T ∈ ext ℓ, ind (FPStep ℓ₀ (saltedNamed G salt) K ℓ (q, T.ans q) T) ≤ c ℓ q * (ext ℓ).card :=
    fun ℓ q hℓ ↦ (sum_ext_fpStep_le ℓ₀ ℓ _ K q).trans (mul_le_mul_left
      (add_le_add (pFlagAt_mono (by rw [List.length_drop]; omega) hℓ.le)
        (pPreset_mono hℓ.le _)) _)
  have hΦ : ∀ (ℓ : SplitLog) (q : HalfQuery) (y : KeccakState), ℓ.length < k + n →
      c ℓ q + Φ (ℓ ++ [(q, y)]) ≤ Φ ℓ + pFlagPreset k n := by
    intro ℓ q y _
    simp only [c, Φ, pPreset, pFlagPreset, pSeedRoot, List.length_append, List.length_singleton]
    by_cases hs : ℓ.length < k + K
    · have e1 : k + K - ℓ.length = (k + K - (ℓ.length + 1)) + 1 := by omega
      simp only [hs, ↓reduceIte]
      rw [e1, ENNReal.add_div]
      push_cast
      exact le_of_eq (by ring)
    · have e0 : k + K - ℓ.length = 0 := by omega
      have e0' : k + K - (ℓ.length + 1) = 0 := by omega
      simp only [hs, ↓reduceIte, add_zero, e0, e0', Nat.cast_zero, zero_mul, zero_add]
      exact le_rfl
  have hF := sum_ext_mainLog_le (seededSplit G B salt) n
    (fun z ↦ saltBlocks G + z.2.length * verifierQueries) hA
    (fun out ℓA ↦ saltedReferee G salt out (ℓA.drop k)) hR ℓ₀
    (FPStep ℓ₀ (saltedNamed G salt) K) (fun _ ↦ FPStep ℓ₀ (saltedNamed G salt) K) c Φ
    (pFlagPreset k n) hS (fun _ ↦ hS) hΦ
  have hT := sum_ext_mainLog_trials_le (seededSplit G B salt) n
    (fun z ↦ saltBlocks G + z.2.length * verifierQueries) hA
    (fun out ℓA ↦ saltedReferee G salt out (ℓA.drop k)) hR ℓ₀
    (anyTest (saltedStmts G.program) (saltedTest G)) (presetRecA G salt k) (presetRecR G salt k)
    (fun ℓ x ↦ recAt_shapeOk _ _ _ _ x) (fun ℓA ℓ x ↦ recAt_shapeOk _ _ _ _ x)
  calc _ ≤ ∑ T ∈ ext ℓ₀, (ind (salt ∈ (uDom ℓ₀).map laneDigest) +
        (Pr{let z ← (simulateQ (loggedSplit T) (seededSplit G B salt)).run ℓ₀}[
            StepEv (FPStep ℓ₀ (saltedNamed G salt) K) T k z.2 ∨
              StepEv (FPStep ℓ₀ (saltedNamed G salt) K) T z.2.length
                (mainLog T (saltedReferee G salt z.1 (z.2.drop k)) z.2)] +
          Pr{let z ← (simulateQ (loggedSplit T) (seededSplit G B salt)).run ℓ₀}[
            StepEv (TrialSteps (anyTest (saltedStmts G.program) (saltedTest G))
              (presetRecA G salt k)) T k z.2 ∨
              StepEv (TrialSteps (anyTest (saltedStmts G.program) (saltedTest G))
                (presetRecR G salt k z.2)) T z.2.length
                (mainLog T (saltedReferee G salt z.1 (z.2.drop k)) z.2)])) :=
        Finset.sum_le_sum hinc
    _ = ind (salt ∈ (uDom ℓ₀).map laneDigest) * (ext ℓ₀).card +
          (∑ T ∈ ext ℓ₀, Pr{let z ← (simulateQ (loggedSplit T) (seededSplit G B salt)).run ℓ₀}[
            StepEv (FPStep ℓ₀ (saltedNamed G salt) K) T k z.2 ∨
              StepEv (FPStep ℓ₀ (saltedNamed G salt) K) T z.2.length
                (mainLog T (saltedReferee G salt z.1 (z.2.drop k)) z.2)] +
          ∑ T ∈ ext ℓ₀, Pr{let z ← (simulateQ (loggedSplit T) (seededSplit G B salt)).run ℓ₀}[
            StepEv (TrialSteps (anyTest (saltedStmts G.program) (saltedTest G))
              (presetRecA G salt k)) T k z.2 ∨
              StepEv (TrialSteps (anyTest (saltedStmts G.program) (saltedTest G))
                (presetRecR G salt k z.2)) T z.2.length
                (mainLog T (saltedReferee G salt z.1 (z.2.drop k)) z.2)]) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_comm]
    _ ≤ _ := add_le_add le_rfl (add_le_add hF hT)
    _ = _ := by ring

end Recursion.Split
