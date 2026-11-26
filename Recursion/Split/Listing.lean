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

The whole-edge transcript of a log consistent with the pair (`projectLog`) is consistent with the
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

theorem edgeSem_consistent {T : PermutationPair} {ℓ : SplitLog} {e : HalfQuery × KeccakState}
    {ed : Common.PermutationQuery KeccakState × KeccakState} (h : edgeSem T ℓ e = some ed) :
    EdgesOf T.perm [ed] := by
  classical
  intro ed' hed'
  rw [List.mem_singleton] at hed'
  subst hed'
  obtain ⟨q, a⟩ := e
  rcases q with ⟨_ | _, x⟩ | ⟨_ | _, y⟩ <;> simp only [edgeSem] at h <;> split at h <;>
    try simp at h
  all_goals (obtain rfl := h; (try split_ifs) <;> simp [PermutationPair.perm])

/-- **The whole-edge transcript of a consistent log is consistent with `V ∘ U`.** -/
theorem projectLog_consistent {T : PermutationPair} {ℓ : SplitLog} (hc : Consistent T ℓ) :
    EdgesOf T.perm (projectLog ℓ) := by
  induction ℓ using List.reverseRecOn with
  | nil => simp [EdgesOf, projectLog, ProjState.init]
  | append_singleton ℓ e ih =>
    rw [projectLog_append]
    intro ed hed
    rcases List.mem_append.mp hed with hed | hed
    · exact ih hc.of_append_left ed hed
    · rw [← dstates_proj Reading.empty, edge_dstates hc] at hed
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
theorem dictOf_eq_listedTable {T : PermutationPair} {ℓA : SplitLog} (hc : Consistent T ℓA)
    (prog : LeanIsaProgram) :
    dictOf (ivInput prog) (fun _ x ↦ x) (Id.run (keccak256With (fun s ↦ pure (T.perm s))
      (ivInput prog))) ℓA =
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

theorem leftOf_edgeEntries (rd : Reading) (j : ℕ) (R R' : TranscriptReplay) :
    ∀ ed : Common.PermutationQuery KeccakState × KeccakState,
      leftOf (edgeEntries rd j R R' ed) =
        match ed with
        | (.forward _, _) => match newPath R R' with
          | some (s, bs) => match keccakUnpadded bs with
            | some m => match rd.read j m with
              | some x => [(x, laneDigest s)]
              | none => []
            | none => []
          | none => []
        | (.inverse _, _) => []
  | (.forward x, y) => by
    rcases h1 : newPath R R' with _ | ⟨s, bs⟩
    · simp [edgeEntries, h1, leftOf]
    · rcases h2 : keccakUnpadded bs with _ | m
      · simp [edgeEntries, h1, h2, leftOf]
      · rcases h3 : rd.read j m with _ | x' <;> simp [edgeEntries, h1, h2, h3, leftOf]
  | (.inverse _, _) => by simp [edgeEntries, leftOf]

/-- **The hash entries of the derived log**: the inputs the reading records for the messages of
the paths its forward completions add, with their digests. -/
theorem mem_leftOf_derivedLog {T : PermutationPair} {ℓ : SplitLog} (hc : Consistent T ℓ)
    (rd : Reading)
    {x : Bytes} {u : Digest} :
    (x, u) ∈ leftOf (derivedLog rd ℓ) ↔ ∃ (j : ℕ) (_ : j < ℓ.length) (s : KeccakState)
      (bs : Bytes), newPath (replayAt ℓ j) (replayAt ℓ (j + 1)) = some (s, bs) ∧
        ∃ m, keccakUnpadded bs = some m ∧ rd.read j m = some x ∧ u = laneDigest s := by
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
    have hR : (dstates rd ℓ).replay = replayAt ℓ ℓ.length := by
      rw [← replayAt_eq rd, List.take_length]
    rw [derivedLog_append, leftOf_append, List.mem_append, ih hcl, edge_dstates hc, hR]
    constructor
    · rintro (⟨j, hj, s, bs, hn, m, hu, hrd, rfl⟩ | h)
      · refine ⟨j, by simp; omega, s, bs, ?_, m, hu, hrd, rfl⟩
        rw [hre _ hj.le, hre _ (by omega)]; exact hn
      · rcases hed : edgeSem T ℓ e with _ | ⟨q, y⟩
        · rw [hed] at h; simp at h
        · rw [hed, leftOf_edgeEntries] at h
          rcases q with x₁ | y'
          · simp only at h
            rcases hnp : newPath (replayAt ℓ ℓ.length)
                ((replayAt ℓ ℓ.length).step (.forward x₁, y)) with _ | ⟨s, bs⟩
            · rw [hnp] at h; simp at h
            · rw [hnp] at h
              simp only at h
              rcases hun : keccakUnpadded bs with _ | m'
              · rw [hun] at h; simp at h
              · rw [hun] at h
                simp only at h
                rcases hrd : rd.read ℓ.length m' with _ | x'
                · rw [hrd] at h; simp at h
                · rw [hrd] at h
                  simp only [List.mem_singleton, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  refine ⟨ℓ.length, hlen, s, bs, ?_, m', hun, hrd, rfl⟩
                  rw [hre _ le_rfl, hlast, hed]; exact hnp
          · simp at h
    · rintro ⟨j, hj, s, bs, hn, m, hu, hrd, rfl⟩
      rcases Nat.lt_or_ge j ℓ.length with hl | hl
      · left
        refine ⟨j, hl, s, bs, ?_, m, hu, hrd, rfl⟩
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
          rcases q with x₁ | y'
          · simp only [hn, hu, hrd, List.mem_singleton]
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

/-- **Every hash entry of the derived log is Keccak-256 over `V ∘ U`** of the message read at its
input. -/
theorem hEntry_sound {T : PermutationPair} {ℓ : SplitLog} (hc : Consistent T ℓ) {rd : Reading}
    {x : Bytes} {u : Digest} (h : (x, u) ∈ leftOf (derivedLog rd ℓ)) :
    ∃ (j : ℕ) (m : Bytes), j < ℓ.length ∧ rd.read j m = some x ∧
      Id.run (keccak256With (fun s ↦ pure (T.perm s)) m) = u := by
  obtain ⟨j, hj, s, bs, hn, m, hu, hrd, rfl⟩ := (mem_leftOf_derivedLog hc rd).mp h
  have hp := (replayAt_suffix ℓ (by omega : j + 1 ≤ ℓ.length)).subset (newPath_mem hn)
  exact ⟨j, m, hj, hrd, eval_sound (projectLog_consistent hc) (mem_evals_of_path hp hu)⟩

/-! ## The IV's hash entry -/

theorem mem_uDom_of_mem {ℓ : SplitLog} {x a : KeccakState} (h : (.fwd .u x, a) ∈ ℓ) :
    x ∈ uDom ℓ := by
  simp only [uDom, uEdges, List.mem_map, List.mem_filterMap]
  exact ⟨(x, a), ⟨_, h, rfl⟩, rfl⟩

theorem mem_vDom_of_mem {ℓ : SplitLog} {m a : KeccakState} (h : (.fwd .v m, a) ∈ ℓ) :
    m ∈ vDom ℓ := by
  simp only [vDom, vEdges, List.mem_map, List.mem_filterMap]
  exact ⟨(m, a), ⟨_, h, rfl⟩, rfl⟩

theorem length_absBlk (data : Bytes) (c : ℕ) :
    (absBlk (data.length / rate) data c).length = rate := by
  have hr : rate = 136 := rfl
  have hdiv : rate * (data.length / rate) ≤ data.length := Nat.mul_div_le _ _
  unfold absBlk
  split
  · rename_i hlt
    have : rate * c + rate ≤ data.length := by
      have : rate * (c + 1) ≤ rate * (data.length / rate) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at this; omega
    simp only [List.length_take, List.length_drop]; omega
  · rw [length_padBlock _ ?_]
    · rfl
    · simp only [List.length_drop]
      have := Nat.mod_lt data.length (show 0 < rate by rw [hr]; norm_num)
      rw [Nat.mod_eq_sub_mul_div] at this
      rw [hr] at this ⊢
      omega

theorem keccakUnpadded_padded (m : Bytes) : keccakUnpadded (keccakPadded m) = some m :=
  (unpad_eq_some_iff _ _).mpr rfl

/-- **What the reading of a hashing records**: `iv` for `s₀`, and for another message below the cut
the input other than `iv` it encodes. -/
theorem read_hashReading {s₀ iv : Bytes} {enc named : Bytes → Bytes} {h₀ : named s₀ = iv}
    (henc : ∀ x, x ≠ iv → named (enc x) = x) {cut j : ℕ} {m x : Bytes} :
    (hashReading s₀ iv enc named h₀ cut).read j m = some x ↔
      (m = s₀ ∧ x = iv) ∨ (m ≠ s₀ ∧ j < cut ∧ x ≠ iv ∧ enc x = m) := by
  simp only [hashReading]
  by_cases hm : m = s₀
  · simp only [hm, ↓reduceIte, Option.some.injEq, true_and, ne_eq, not_true_eq_false,
      false_and, or_false]
    exact eq_comm
  · simp only [hm, ↓reduceIte, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    split
    · rename_i h
      obtain ⟨hj, y, hy, rfl⟩ := h
      simp only [Option.some.injEq, henc y hy]
      constructor
      · rintro rfl; exact ⟨hj, hy, rfl⟩
      · rintro ⟨-, hx, he⟩
        have := henc x hx
        rw [he, henc y hy] at this
        exact this
    · rename_i h
      simp only [reduceCtorEq, false_iff, not_and]
      intro hj hx he
      exact h ⟨hj, x, hx, he⟩

/-- **An absorbed message's path.** Off the flags, if a log holds both halves of every call of the
absorption of `s₀` over `V ∘ U`, one of its steps finds the sponge path of `s₀`'s padding. -/
theorem absorb_newPath {T : PermutationPair} {ℓ : SplitLog} {named : Bytes → Bytes}
    (hc : Consistent T ℓ)
    (hf : ¬ Flags named ℓ) (s₀ : Bytes)
    (hcalls : ∀ x ∈ absorbCalls T.perm (s₀.length / rate) (Vector.replicate 25 0) s₀,
      (.fwd .u x, T.1 x) ∈ ℓ ∧ (.fwd .v (T.1 x), T.perm x) ∈ ℓ) :
    ∃ (j : ℕ) (_ : j < ℓ.length) (s : KeccakState),
      newPath (replayAt ℓ j) (replayAt ℓ (j + 1)) = some (s, keccakPadded s₀) := by
  set n := s₀.length / rate
  let s := absSt T.perm n (Vector.replicate 25 0) s₀
  let x : ℕ → KeccakState := fun c ↦ blockInput (s c) (absBlk n s₀ c)
  have hxc : ∀ c ≤ n, x c ∈ absorbCalls T.perm n (Vector.replicate 25 0) s₀ := by
    intro c hc
    have hlen : c < (absorbCalls T.perm n (Vector.replicate 25 0) s₀).length := by
      rw [absorbCalls_length]; omega
    have he := absorbCalls_getElem T.perm n (Vector.replicate 25 0) s₀ c hlen
    rw [show x c = _ from he.symm]
    exact List.getElem_mem hlen
  obtain ⟨-, j, hj, -, -, hn⟩ := chain_paths hc hf s x n rfl (fun c _ ↦ rfl)
    (fun c _ ↦ cap8_blockInput _ _) (fun c hc ↦ mem_uDom_of_mem (hcalls _ (hxc c hc)).1)
    (fun c hc ↦ mem_vDom_of_mem (hcalls _ (hxc c hc)).2) n le_rfl
  have hbytes : chainBytes s x n = keccakPadded s₀ := by
    rw [← flatMap_absBlk]
    exact flatMap_congr' fun c _ ↦ blockBytes_blockInput _ (length_absBlk s₀ c)
  rw [hbytes] at hn
  exact ⟨j, hj, _, hn⟩

/-- **The IV's hash entry.** Off the flags, if a log holds both halves of every call of the
absorption of `s₀` over `V ∘ U`, its derived log under the reading of a hashing has a hash entry
at `iv`. -/
theorem iv_hEntry {T : PermutationPair} {ℓ : SplitLog} {named : Bytes → Bytes} (hc : Consistent T ℓ)
    (hf : ¬ Flags named ℓ) {s₀ iv : Bytes} {enc : Bytes → Bytes} (h₀ : named s₀ = iv) (cut : ℕ)
    (hcalls : ∀ x ∈ absorbCalls T.perm (s₀.length / rate) (Vector.replicate 25 0) s₀,
      (.fwd .u x, T.1 x) ∈ ℓ ∧ (.fwd .v (T.1 x), T.perm x) ∈ ℓ) :
    ∃ u, (iv, u) ∈ leftOf (derivedLog (hashReading s₀ iv enc named h₀ cut) ℓ) := by
  obtain ⟨j, hj, _, hn⟩ := absorb_newPath hc hf s₀ hcalls
  exact ⟨_, (mem_leftOf_derivedLog hc _).mpr
    ⟨j, hj, _, _, hn, s₀, keccakUnpadded_padded s₀, by simp [hashReading], rfl⟩⟩

/-- **An absorbed message is evaluated.** Off the flags, if a log holds both halves of every call
of the absorption of `s₀` over `V ∘ U`, the Keccak-256 evaluations of its whole-edge transcript
hold `s₀` with its digest over `V ∘ U`. -/
theorem mem_evals_of_calls {T : PermutationPair} {ℓ : SplitLog} {named : Bytes → Bytes}
    (hc : Consistent T ℓ) (hf : ¬ Flags named ℓ) (s₀ : Bytes)
    (hcalls : ∀ x ∈ absorbCalls T.perm (s₀.length / rate) (Vector.replicate 25 0) s₀,
      (.fwd .u x, T.1 x) ∈ ℓ ∧ (.fwd .v (T.1 x), T.perm x) ∈ ℓ) :
    (s₀, Id.run (keccak256With (fun s ↦ pure (T.perm s)) s₀)) ∈
      keccakEvaluationsOfTranscript (projectLog ℓ) := by
  obtain ⟨j, hj, _, hn⟩ := absorb_newPath hc hf s₀ hcalls
  have hp := (replayAt_suffix ℓ (by omega : j + 1 ≤ ℓ.length)).subset (newPath_mem hn)
  have hd := mem_evals_of_path hp (keccakUnpadded_padded s₀)
  rw [eval_sound (projectLog_consistent hc) hd]
  exact hd

/-! ## The derived log's hash is the listed hash -/

theorem consistent_refereeLog (T : PermutationPair) (r : OracleComp PSpec Unit) :
    Consistent T (refereeLog T r) := by
  intro e he
  simp only [refereeLog, List.mem_flatMap, callHalves, List.mem_cons, List.not_mem_nil,
    or_false] at he
  obtain ⟨x, -, rfl | rfl⟩ := he <;> simp [PermutationPair.ans, PermutationPair.perm]

theorem consistent_mainLog {T : PermutationPair} {ℓA : SplitLog} (h : Consistent T ℓA)
    (r : OracleComp PSpec Unit) : Consistent T (mainLog T r ℓA) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact h e he
  · exact consistent_refereeLog T r e he

/-- Both halves of every referee call are in the main log. -/
theorem halves_mem_mainLog (T : PermutationPair) (r : OracleComp PSpec Unit) (ℓA : SplitLog)
    {x : KeccakState} (hx : x ∈ refereeCalls T r) :
    (.fwd .u x, T.1 x) ∈ mainLog T r ℓA ∧ (.fwd .v (T.1 x), T.perm x) ∈ mainLog T r ℓA := by
  constructor <;> refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, hx, ?_⟩) <;>
    simp [callHalves]

theorem lookH_of_sound {ℓ' : Log} {hash : Bytes → Digest}
    (h : ∀ m u, (m, u) ∈ leftOf ℓ' → hash m = u) (x : Bytes) :
    lookH ℓ' x = if x ∈ (leftOf ℓ').map Prod.fst then some (hash x) else none := by
  split
  · rename_i hx
    rcases hl : lookH ℓ' x with _ | u
    · exact absurd hx ((pairLookup_eq_none_iff _ x).mp hl)
    · obtain ⟨i, hi, hei, -⟩ := (pairLookup_eq_some_iff _ x u).mp hl
      rw [h x u (by rw [← hei]; exact List.getElem_mem hi)]
  · exact (pairLookup_eq_none_iff _ x).mpr (by assumption)

theorem keccakUnpadded_nil : keccakUnpadded [] = none := by
  rcases h : keccakUnpadded [] with _ | m
  · rfl
  · have := congrArg List.length ((unpad_eq_some_iff _ _).mp h)
    rw [length_padded] at this
    simp at this

/-- **The derived log of the main log answers the hash as the referee's hash does**, off the
flags: `iv` by the digest of `s₀`, every other input `x` by the evaluation of its encoding `enc x`
in the adversary's whole-edge transcript, when the referee's calls absorb `s₀` and no encoding
of another input is `s₀`. -/
theorem lookH_derivedLog_main {T : PermutationPair} {ℓA : SplitLog} (hcA : Consistent T ℓA)
    {r : OracleComp PSpec Unit} {s₀ iv : Bytes} {enc named : Bytes → Bytes} (h₀ : named s₀ = iv)
    (henc : ∀ x, x ≠ iv → named (enc x) = x) (hs₀ : ∀ x, x ≠ iv → enc x ≠ s₀)
    (hf : ¬ Flags named (mainLog T r ℓA))
    (hcalls : ∀ y ∈ absorbCalls T.perm (s₀.length / rate) (Vector.replicate 25 0) s₀,
      y ∈ refereeCalls T r) :
    lookH (derivedLog (hashReading s₀ iv enc named h₀ ℓA.length) (mainLog T r ℓA)) =
      dictOf iv (fun _ ↦ enc) (Id.run (keccak256With (fun s ↦ pure (T.perm s)) s₀)) ℓA := by
  have hc := consistent_mainLog hcA r
  set ℓ := mainLog T r ℓA with hℓ
  set d := Id.run (keccak256With (fun s ↦ pure (T.perm s)) s₀)
  set rd := hashReading s₀ iv enc named h₀ ℓA.length
  have hre : ∀ j ≤ ℓA.length, replayAt ℓ j = replayAt ℓA j := fun j hj ↦ by
    rw [replayAt, replayAt, hℓ, mainLog, List.take_append_of_le_length hj]
  funext x
  rw [lookH_of_sound (hash := fun y ↦ if y = iv then d else
      Id.run (keccak256With (fun s ↦ pure (T.perm s)) (enc y))) (fun y u h ↦ by
    obtain ⟨j, m, -, hrd, hu⟩ := hEntry_sound hc h
    rcases (read_hashReading henc).mp hrd with ⟨hm, hy⟩ | ⟨-, -, hy, hm⟩
    · split_ifs
      rw [← hu, hm]
    · simp only [hy, ↓reduceIte]
      rw [← hu, hm])]
  simp only [dictOf]
  by_cases hx : x = iv
  · subst hx
    obtain ⟨u, hu⟩ := iv_hEntry hc hf h₀ ℓA.length (enc := enc) fun y hy ↦
      halves_mem_mainLog T r ℓA (hcalls y hy)
    have hmem : x ∈ (leftOf (derivedLog rd ℓ)).map Prod.fst := List.mem_map.mpr ⟨_, hu, rfl⟩
    simp only [hmem, ↓reduceIte]
  · simp only [hx, ↓reduceIte]
    have hiff : x ∈ (leftOf (derivedLog rd ℓ)).map Prod.fst ↔
        enc x ∈ (keccakEvaluationsOfTranscript (projectLog ℓA)).map Prod.fst := by
      constructor
      · rintro hm
        obtain ⟨⟨x', u⟩, hmu, hx'⟩ := List.mem_map.mp hm
        simp only at hx'
        subst hx'
        obtain ⟨j, hj, s', bs, hn, m, hu, hrd, -⟩ := (mem_leftOf_derivedLog hc rd).mp hmu
        rcases (read_hashReading henc).mp hrd with ⟨-, hiv⟩ | ⟨-, hcut, -, hm⟩
        · exact absurd hiv hx
        · subst hm
          rw [hre _ hcut.le, hre _ hcut] at hn
          have hp := (replayAt_suffix ℓA (by omega : j + 1 ≤ ℓA.length)).subset (newPath_mem hn)
          exact List.mem_map.mpr ⟨_, mem_evals_of_path hp hu, rfl⟩
      · intro hm
        obtain ⟨⟨m, d'⟩, hmd, hm'⟩ := List.mem_map.mp hm
        simp only at hm'
        subst hm'
        simp only [keccakEvaluationsOfTranscript, List.mem_filterMap, Option.map_eq_some_iff,
          Prod.mk.injEq] at hmd
        obtain ⟨⟨s', bs⟩, hp, m', hm', rfl, -⟩ := hmd
        have hp' : (s', bs) ∈ (replayAt ℓA ℓA.length).spongePaths := by
          rw [replayAt, List.take_length, dstates_replay]; exact hp
        rcases mem_replayAt hcA _ hp' with h0 | ⟨j, hj, -, hn⟩
        · simp only [Prod.mk.injEq] at h0
          rw [h0.2, keccakUnpadded_nil] at hm'
          cases hm'
        · rw [← hre _ hj.le, ← hre _ hj] at hn
          refine List.mem_map.mpr ⟨_, (mem_leftOf_derivedLog hc rd).mpr ⟨j, ?_, _, _, hn, _, hm',
            (read_hashReading henc).mpr (.inr ⟨hs₀ x hx, hj, hx, rfl⟩), rfl⟩, rfl⟩
          simp only [hℓ, mainLog, List.length_append]; omega
    rcases hl : lookupEvaluation (keccakEvaluationsOfTranscript (projectLog ℓA)) (enc x) with _ | d'
    · simp only [lookupEvaluation, Option.map_eq_none_iff, List.find?_eq_none] at hl
      have : enc x ∉ (keccakEvaluationsOfTranscript (projectLog ℓA)).map (·.1) := by
        simp only [List.mem_map, not_exists, not_and]
        intro p hp hpx
        exact hl p hp (by simp [hpx])
      rw [← hiff] at this
      simp [this]
    · simp only [lookupEvaluation, Option.map_eq_some_iff] at hl
      obtain ⟨p, hp, rfl⟩ := hl
      have hpx : p.1 = enc x := by simpa using List.find?_some hp
      have hmem := List.mem_of_find?_eq_some hp
      have : enc x ∈ (keccakEvaluationsOfTranscript (projectLog ℓA)).map (·.1) :=
        List.mem_map.mpr ⟨p, hmem, hpx⟩
      rw [← hiff] at this
      simp only [this, ↓reduceIte, Option.some.injEq]
      have := eval_sound (projectLog_consistent hcA) (m := p.1) (d := p.2) (by simpa using hmem)
      rw [← hpx, this]

end Recursion.Split
