/-
  Recursion.Split.Listing

  The listed hash of a consistent split log: its Keccak-256 evaluations are Keccak-256 over the
  transcript's permutation.
-/

import Recursion.Split.Referee
import Recursion.Split.Replay
import LeanVM.Protocol.Rpm.Paths
import Common.Transfer

/-!
# The listing is Keccak-256 over `V ∘ U`

The whole-edge transcript of a log consistent with the tables (`projectLog`) is consistent with the
transcript's permutation `V ∘ U` (`projectLog_consistent`). Each of its Keccak-256 evaluations is
therefore the Keccak-256 of its message over `V ∘ U` (`eval_sound`): leanVM's replay on lanes is
`common`'s replay on bytes (`Rpm.transcriptPaths_eq`), whose paths are the sponge's
(`Common.pathsOf_sound`), and Keccak-256 over a permutation is `common`'s sponge over it
(`Rpm.keccak256With_rpm`). So the referee's hash (`dictOf`) at the true IV is the listed hash
(`dictOf_eq_listedTable`).

This file is not a `module`: leanVM's byte replay (`LeanVM.Protocol.Rpm.Paths`) is not.
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom LeanVM.Rpm

attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## The whole-edge transcript is consistent -/

/-- A whole-edge transcript consistent with a permutation `P`: every edge is `P`'s. -/
def EdgesOf (P : KeccakState → KeccakState) (TT : PermutationTranscript) : Prop :=
  ∀ e ∈ TT, match e with
    | (.forward x, y) => P x = y
    | (.inverse y, x) => P x = y

theorem edgeSem_consistent {T : Tables} {ℓ : SplitLog} {e : HalfQuery × KeccakState}
    {ed : Common.PermutationQuery KeccakState × KeccakState} (h : edgeSem T ℓ e = some ed) :
    EdgesOf T.perm [ed] := by
  classical
  intro ed' hed'
  rw [List.mem_singleton] at hed'
  subst hed'
  obtain ⟨q, a⟩ := e
  rcases q with ⟨_ | _, x⟩ | ⟨_ | _, y⟩ <;> simp only [edgeSem] at h <;> split at h <;>
    try simp at h
  all_goals (obtain rfl := h; (try split_ifs) <;> simp [Tables.perm])

/-- **The whole-edge transcript of a consistent log is consistent with `V ∘ U`.** -/
theorem projectLog_consistent {T : Tables} {ℓ : SplitLog} (hc : Consistent T ℓ) :
    EdgesOf T.perm (projectLog ℓ) := by
  induction ℓ using List.reverseRecOn with
  | nil => simp [EdgesOf, projectLog, ProjState.init]
  | append_singleton ℓ e ih =>
    rw [projectLog_append]
    intro ed hed
    rcases List.mem_append.mp hed with hed | hed
    · exact ih hc.of_append_left ed hed
    · rw [← dstates_proj 0 [], edge_dstates hc] at hed
      rcases h : edgeSem T ℓ e with _ | ed'
      · rw [h] at hed; simp at hed
      · rw [h] at hed
        simp only [Option.toList_some, List.mem_singleton] at hed
        subst hed
        exact edgeSem_consistent h ed (List.mem_singleton_self _)

/-! ## The evaluations are true hashes -/

/-- The permutation on byte states. -/
def bytePerm (P : KeccakState → KeccakState) : Common.KState → Common.KState :=
  fun x ↦ KState.toRpm (P (KState.ofRpm x))

theorem lanePerm_bytePerm (P : KeccakState → KeccakState) :
    lanePerm (m := Id) (fun x ↦ pure (bytePerm P x)) = fun s ↦ pure (P s) := by
  funext s
  show KState.ofRpm (KState.toRpm (P (KState.ofRpm (KState.toRpm s)))) = P s
  rw [ofRpm_toRpm, ofRpm_toRpm]

/-- **Every evaluation of a consistent whole-edge transcript is Keccak-256 over the
permutation.** -/
theorem eval_sound {P : KeccakState → KeccakState} {TT : PermutationTranscript}
    (h : EdgesOf P TT) {m : Bytes} {d : Digest} (hmd : (m, d) ∈ keccakEvaluationsOfTranscript TT) :
    Id.run (keccak256With (fun s ↦ pure (P s)) m) = d := by
  rw [transcriptPaths_eq, List.mem_map] at hmd
  obtain ⟨⟨m', dB⟩, hp, he⟩ := hmd
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hcons : Common.Consistent (bytePerm P)
      (TT.map fun e ↦ (permQueryToRpm e.1, KState.toRpm e.2)) := by
    intro e he
    simp only [List.mem_map] at he
    obtain ⟨⟨q, a⟩, hq, rfl⟩ := he
    have := h _ hq
    rcases q with x | y <;> simp only [permQueryToRpm] at this ⊢ <;>
      simp [bytePerm, ofRpm_toRpm, this]
  have hs := Common.pathsOf_sound Common.keccakPadding Common.KState.zero (bytePerm P) _ hcons hp
  rw [← lanePerm_bytePerm P, keccak256With_rpm]
  show Digest.ofRpm (Common.keccak256With (m := Id) (fun x ↦ pure (bytePerm P x)) m') = _
  rw [Common.keccak256With, hs]

/-! ## The referee's hash is the listed hash -/

/-- **The referee's hash at the true IV is the listed hash.** -/
theorem dictOf_eq_listedTable {T : Tables} {ℓA : SplitLog} (hc : Consistent T ℓA)
    (prog : LeanIsaProgram) :
    dictOf (ivInput prog) (Id.run (keccak256With (fun s ↦ pure (T.perm s)) (ivInput prog))) ℓA =
      listedTable prog (splitHash T) (splitListed ℓA) := by
  funext x
  simp only [dictOf, listedTable, listedAnswers, splitListed, splitHash, List.mem_cons]
  by_cases hx : x = ivInput prog
  · subst hx; simp
  · simp only [hx, ↓reduceIte, false_or]
    rcases hl : lookupEvaluation (keccakEvaluationsOfTranscript (projectLog ℓA)) x with _ | d
    · simp only [lookupEvaluation, Option.map_eq_none_iff, List.find?_eq_none] at hl
      have : x ∉ (keccakEvaluationsOfTranscript (projectLog ℓA)).map (·.1) := by
        simp only [List.mem_map, not_exists, not_and]
        intro p hp hpx
        exact hl p hp (by simp [hpx])
      simp [this]
    · simp only [lookupEvaluation, Option.map_eq_some_iff] at hl
      obtain ⟨p, hp, rfl⟩ := hl
      have hpx : p.1 = x := by simpa using List.find?_some hp
      have hmem := List.mem_of_find?_eq_some hp
      have : x ∈ (keccakEvaluationsOfTranscript (projectLog ℓA)).map (·.1) :=
        List.mem_map.mpr ⟨p, hmem, hpx⟩
      simp only [this, ↓reduceIte, Option.some.injEq]
      have := eval_sound (projectLog_consistent hc) (m := p.1) (d := p.2) (by simpa using hmem)
      rw [← hpx, this]

/-! ## The IV's chain -/

/-- The `c`-th block of an absorption of `n` whole blocks and the padded rest. -/
def absBlk (n : ℕ) (data : Bytes) (c : ℕ) : Bytes :=
  if c < n then (data.drop (rate * c)).take rate else padBlock (data.drop (rate * n))

/-- The state before the `c`-th block of an absorption from `s`. -/
def absSt (f : KeccakState → KeccakState) (n : ℕ) (s : KeccakState) (data : Bytes) :
    ℕ → KeccakState
  | 0 => s
  | c + 1 => f (blockInput (absSt f n s data c) (absBlk n data c))

theorem absSt_succ_shift (f : KeccakState → KeccakState) (n : ℕ) (s : KeccakState) (data : Bytes) :
    ∀ c, absSt f (n + 1) s data (c + 1) =
      absSt f n (f (blockInput s (data.take rate))) (data.drop rate) c
  | 0 => by simp [absSt, absBlk]
  | c + 1 => by
    rw [absSt, absSt_succ_shift f n s data c, absSt]
    congr 2
    simp only [absBlk, Nat.add_lt_add_iff_right]
    split
    · rw [List.drop_drop]; congr 2; ring
    · rw [List.drop_drop]; congr 2; ring

theorem absorbCalls_length (f : KeccakState → KeccakState) :
    ∀ (n : ℕ) (s : KeccakState) (data : Bytes), (absorbCalls f n s data).length = n + 1
  | 0, _, _ => rfl
  | n + 1, s, data => by simp [absorbCalls, absorbCalls_length f n]

theorem absorbCalls_getElem (f : KeccakState → KeccakState) :
    ∀ (n : ℕ) (s : KeccakState) (data : Bytes) (c : ℕ) (hc : c < (absorbCalls f n s data).length),
      (absorbCalls f n s data)[c] = blockInput (absSt f n s data c) (absBlk n data c)
  | 0, s, data, c, hc => by
    have : c = 0 := by simp [absorbCalls] at hc; omega
    subst this; simp [absorbCalls, absSt, absBlk]
  | n + 1, s, data, 0, _ => by simp [absorbCalls, absSt, absBlk]
  | n + 1, s, data, c + 1, hc => by
    simp only [absorbCalls, List.getElem_cons_succ]
    rw [absorbCalls_getElem f n _ _ c, absSt_succ_shift]
    congr 1
    simp only [absBlk, Nat.add_lt_add_iff_right]
    split
    · rw [List.drop_drop]; congr 2; ring
    · rw [List.drop_drop]; congr 2; ring

theorem lane_blockInput_ge {s : KeccakState} {b : List UInt8} {i : ℕ} (hi : 17 ≤ i) (h25 : i < 25) :
    Keccak.lane (blockInput s b) i = Keccak.lane s i := by
  rw [blockInput, lane_ofFn _ _ h25]
  simp [show ¬ i < 17 by omega]

theorem cap8_blockInput (s : KeccakState) (b : List UInt8) : cap8 (blockInput s b) = cap8 s := by
  simp only [cap8]
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_drop, Vector.getElem_toList]
  have hn : 17 + n < 25 := by simp at h1; omega
  rw [← lane_eq_getElem _ _ hn, ← lane_eq_getElem _ _ hn, lane_blockInput_ge (by omega) hn]

theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp), ih fun a' ha' ↦ h a' (by simp [ha'])]

theorem blockBytes_blockInput (s : KeccakState) {b : List UInt8} (hb : b.length = rate) :
    blockBytes s (blockInput s b) = b := by
  have hl : ∀ i < 17, Keccak.lane s i ^^^ Keccak.lane (blockInput s b) i = littleEndianLane b i := by
    intro i hi
    rw [blockInput, lane_ofFn _ _ (by omega)]
    simp only [show i < 17 from hi, ↓reduceIte, ← UInt64.xor_assoc, UInt64.xor_self,
      UInt64.zero_xor]
  have : blockBytes s (blockInput s b) = lanesBytes ((List.range 17).map (littleEndianLane b)) := by
    simp only [blockBytes, lanesBytes, List.flatMap_map]
    exact flatMap_congr' fun i hi ↦ by rw [hl i (List.mem_range.mp hi)]
  have hofn : (List.range 17).map (littleEndianLane b) =
      List.ofFn fun i : Fin 17 ↦ littleEndianLane b i :=
    List.ext_getElem (by simp) fun n h1 h2 ↦ by
      rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [this, hofn, lanesBytes_ofFn_leLane b 17 (by rw [hb]; rfl)]

theorem flatMap_take_drop (data : Bytes) :
    ∀ n, rate * n ≤ data.length →
      (List.range n).flatMap (fun c ↦ (data.drop (rate * c)).take rate) = data.take (rate * n)
  | 0, _ => by simp
  | n + 1, h => by
    have hle : rate * n ≤ rate * (n + 1) := Nat.mul_le_mul_left _ (by omega)
    rw [List.range_succ, List.flatMap_append, flatMap_take_drop data n (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show rate * (n + 1) = rate * n + rate by ring, List.take_add]

/-- **The IV chain absorbs the padded message.** -/
theorem flatMap_absBlk (data : Bytes) :
    (List.range (data.length / rate + 1)).flatMap (absBlk (data.length / rate) data) =
      keccakPadded data := by
  rw [List.range_succ, List.flatMap_append]
  have h1 : (List.range (data.length / rate)).flatMap (absBlk (data.length / rate) data) =
      (List.range (data.length / rate)).flatMap fun c ↦ (data.drop (rate * c)).take rate :=
    flatMap_congr' fun c hc ↦ by simp [absBlk, List.mem_range.mp hc]
  rw [h1, flatMap_take_drop data _ (Nat.mul_div_le _ _)]
  simp [absBlk, keccakPadded]

/-! ## The hash entries of the derived log -/

theorem leftOf_edgeEntries (cut : ℕ) (iv : Bytes) (j : ℕ) (R R' : TranscriptReplay) :
    ∀ ed : Common.PermutationQuery KeccakState × KeccakState,
      leftOf (edgeEntries cut iv j R R' ed) =
        match ed with
        | (.forward _, _) => match newPath R R' with
          | some (s, bs) => match keccakUnpadded bs with
            | some m => if j < cut ∨ m = iv then [(m, laneDigest s)] else []
            | none => []
          | none => []
        | (.inverse _, _) => []
  | (.forward x, y) => by
    rcases h1 : newPath R R' with _ | ⟨s, bs⟩
    · simp [edgeEntries, h1, leftOf]
    · rcases h2 : keccakUnpadded bs with _ | m
      · simp [edgeEntries, h1, h2, leftOf]
      · by_cases h3 : j < cut ∨ m = iv <;> simp [edgeEntries, h1, h2, h3, leftOf]
  | (.inverse _, _) => by simp [edgeEntries, leftOf]

/-- **The hash entries of the derived log**: the messages of the paths its forward completions add,
with their digests, at queries among the first `cut` or at the message `iv`. -/
theorem mem_leftOf_derivedLog {T : Tables} {ℓ : SplitLog} (hc : Consistent T ℓ) (cut : ℕ)
    (iv : Bytes) {m : Bytes} {u : Digest} :
    (m, u) ∈ leftOf (derivedLog cut iv ℓ) ↔ ∃ (j : ℕ) (_ : j < ℓ.length) (s : KeccakState)
      (bs : Bytes), newPath (replayAt ℓ j) (replayAt ℓ (j + 1)) = some (s, bs) ∧
        keccakUnpadded bs = some m ∧ u = laneDigest s ∧ (j < cut ∨ m = iv) := by
  induction ℓ using List.reverseRecOn with
  | nil => simp [derivedLog, DState.init, leftOf]
  | append_singleton ℓ e ih =>
    have hcl := hc.of_append_left
    have hlen : ℓ.length < (ℓ ++ [e]).length := by simp
    have hre : ∀ j ≤ ℓ.length, replayAt (ℓ ++ [e]) j = replayAt ℓ j := fun j hj ↦ by
      rw [replayAt, replayAt, List.take_append_of_le_length hj]
    have hlast : replayAt (ℓ ++ [e]) (ℓ.length + 1) = match edgeSem T ℓ e with
        | some ed => (replayAt ℓ ℓ.length).step ed
        | none => replayAt ℓ ℓ.length := by
      rw [replayAt_succ hc hlen]
      simp only [List.take_left', List.getElem_concat_length, hre ℓ.length le_rfl]
      cases edgeSem T ℓ e <;> rfl
    have hR : (dstates cut iv ℓ).replay = replayAt ℓ ℓ.length := by
      rw [← replayAt_eq cut iv, List.take_length]
    rw [derivedLog_append, leftOf_append, List.mem_append, ih hcl, edge_dstates hc, hR]
    constructor
    · rintro (⟨j, hj, s, bs, hn, hu, rfl, hcut⟩ | h)
      · refine ⟨j, by simp; omega, s, bs, ?_, hu, rfl, hcut⟩
        rw [hre _ hj.le, hre _ (by omega)]; exact hn
      · rcases hed : edgeSem T ℓ e with _ | ⟨q, y⟩
        · rw [hed] at h; simp at h
        · rw [hed, leftOf_edgeEntries] at h
          rcases q with x | y'
          · simp only at h
            rcases hnp : newPath (replayAt ℓ ℓ.length)
                ((replayAt ℓ ℓ.length).step (.forward x, y)) with _ | ⟨s, bs⟩
            · rw [hnp] at h; simp at h
            · rw [hnp] at h
              simp only at h
              rcases hun : keccakUnpadded bs with _ | m'
              · rw [hun] at h; simp at h
              · rw [hun] at h
                simp only at h
                split at h
                · rename_i hcut
                  simp only [List.mem_singleton, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  refine ⟨ℓ.length, hlen, s, bs, ?_, hun, rfl, hcut⟩
                  rw [hre _ le_rfl, hlast, hed]; exact hnp
                · simp at h
          · simp at h
    · rintro ⟨j, hj, s, bs, hn, hu, rfl, hcut⟩
      rcases Nat.lt_or_ge j ℓ.length with hl | hl
      · left
        refine ⟨j, hl, s, bs, ?_, hu, rfl, hcut⟩
        rw [← hre _ hl.le, ← hre _ (by omega)]; exact hn
      · right
        have hjl : j = ℓ.length := by simp at hj; omega
        subst hjl
        rw [hre _ le_rfl, hlast] at hn
        rcases hed : edgeSem T ℓ e with _ | ⟨q, y⟩
        · rw [hed] at hn; simp [newPath] at hn
        · rw [hed] at hn
          simp only at hn
          rw [leftOf_edgeEntries]
          rcases q with x | y'
          · simp only [hn, hu, hcut, ↓reduceIte, List.mem_singleton]
          · simp only [TranscriptReplay.step] at hn
            split at hn <;> simp [newPath] at hn

theorem laneDigest_eq (s : KeccakState) : laneDigest s = #v[s[0], s[1], s[2], s[3]] := by
  simp only [laneDigest, lane_eq_getElem s _ (by omega : 0 < 25), lane_eq_getElem s _ (by omega : 1 < 25),
    lane_eq_getElem s _ (by omega : 2 < 25), lane_eq_getElem s _ (by omega : 3 < 25)]

/-- A path of the replay after a log, with a padded message, is an evaluation of its transcript. -/
theorem mem_evals_of_path {ℓ : SplitLog} {s : KeccakState} {bs m : Bytes}
    (hp : (s, bs) ∈ (replayAt ℓ ℓ.length).spongePaths) (hm : keccakUnpadded bs = some m) :
    (m, laneDigest s) ∈ keccakEvaluationsOfTranscript (projectLog ℓ) := by
  rw [replayAt, List.take_length, dstates_replay] at hp
  simp only [keccakEvaluationsOfTranscript, List.mem_filterMap, Option.map_eq_some_iff,
    Prod.mk.injEq]
  exact ⟨(s, bs), hp, m, hm, rfl, (laneDigest_eq s).symm⟩

/-- **Every hash entry of the derived log is Keccak-256 over `V ∘ U`.** -/
theorem hEntry_sound {T : Tables} {ℓ : SplitLog} (hc : Consistent T ℓ) {cut : ℕ} {iv : Bytes}
    {m : Bytes} {u : Digest} (h : (m, u) ∈ leftOf (derivedLog cut iv ℓ)) :
    Id.run (keccak256With (fun s ↦ pure (T.perm s)) m) = u := by
  obtain ⟨j, hj, s, bs, hn, hu, rfl, -⟩ := (mem_leftOf_derivedLog hc cut iv).mp h
  have hp := (replayAt_suffix ℓ (by omega : j + 1 ≤ ℓ.length)).subset (newPath_mem hn)
  exact eval_sound (projectLog_consistent hc) (mem_evals_of_path hp hu)

end Recursion.Split
