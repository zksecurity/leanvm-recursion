/-
  Recursion.Salted.Ideal.Shadow

  A shadowing query empties the list read off a transcript: `ReplayShadowed`, proved.
-/

import Recursion.Salted.Ideal.Awareness

/-!
# A shadowing query

The transcript's evaluations (`keccakEvaluationsOfTranscript`) replay the transcript: a forward
query that fixes a new edge extends the newest sponge path whose state has the query's capacity.
Let `x` have capacity zero and `y` capacity zero. The forward query at `x` answered by `y`, first
in the transcript, extends the path at the zero state to a path at `y` whose bytes are the rate of
`x`. From then on (`shadowInv_foldl`) the path at `y` or a newer path of capacity zero precedes the
path at the zero state, so every new path extends a path whose bytes start with the rate of `x`.
So every evaluation's padded message starts with the rate of `x` (`padded_of_mem_inputs`), and for
`x = shadowState`, whose lane `16` is one, that is no keyed input's first block, whose bytes `32`
to `135` are zero (`not_keyed_of_shadow`).
-/

namespace Recursion.Salted

open LeanVM LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-- The zero state. -/
abbrev zeroState : KeccakState := Vector.replicate 25 0

/-- **The shadowing state**: lane `16` is one, every other lane zero. -/
def shadowState : KeccakState := Vector.ofFn fun i ↦ if (i : ℕ) = 16 then 1 else 0

/-- The bytes the forward query at `x` absorbs from the zero state: the rate of `x`. -/
def rateFromZero (x : KeccakState) : List UInt8 :=
  (List.range 17).flatMap fun i ↦ wordBytes (Keccak.lane zeroState i ^^^ Keccak.lane x i)

theorem cap_zeroState : zeroState.toList.drop 17 = List.replicate 8 0 := by decide

theorem cap_shadowState : shadowState.toList.drop 17 = List.replicate 8 0 := by decide

/-- **The invariant after the shadowing query**: the paths are some paths and then the one at the
zero state; each of the former has bytes starting with `b`, and one has capacity zero. -/
def ShadowInv (b : List UInt8) (st : TranscriptReplay) : Prop :=
  ∃ ps, st.spongePaths = ps ++ [(zeroState, [])] ∧ (∀ p ∈ ps, b <+: p.2) ∧
    ∃ p ∈ ps, p.1.toList.drop 17 = List.replicate 8 0

theorem shadowInv_step {b : List UInt8} {st : TranscriptReplay} (h : ShadowInv b st)
    (q : Common.PermutationQuery KeccakState × KeccakState) : ShadowInv b (st.step q) := by
  obtain ⟨ps, hps, hb, p₀, hp₀, hc₀⟩ := h
  rcases q with ⟨x | y, u⟩
  · simp only [TranscriptReplay.step]
    split
    · exact ⟨ps, hps, hb, p₀, hp₀, hc₀⟩
    · split
      · rename_i s bs hfind
        have hmem : (s, bs) ∈ ps := by
          rw [hps, List.find?_append] at hfind
          rcases hq : ps.find? (fun p ↦ decide (p.1.toList.drop 17 = x.toList.drop 17)) with _ | q
          · rw [hq, Option.none_or] at hfind
            have hz := List.find?_some hfind
            have hx : x.toList.drop 17 = List.replicate 8 0 := by
              simp only [List.find?_cons, List.find?_nil] at hfind
              split at hfind
              · rename_i hz'
                rw [← of_decide_eq_true hz', cap_zeroState]
              · cases hfind
            have := List.find?_eq_none.1 hq p₀ hp₀
            simp [hc₀, hx] at this
          · rw [hq, Option.some_or] at hfind
            cases hfind
            exact List.mem_of_find?_eq_some hq
        refine ⟨_ :: ps, by rw [hps]; rfl, ?_, p₀, List.mem_cons_of_mem _ hp₀, hc₀⟩
        intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact (hb _ hmem).trans (List.prefix_append _ _)
        · exact hb p hp
      · exact ⟨ps, hps, hb, p₀, hp₀, hc₀⟩
  · simp only [TranscriptReplay.step]
    split <;> exact ⟨ps, hps, hb, p₀, hp₀, hc₀⟩

theorem shadowInv_foldl {b : List UInt8} :
    ∀ (T : PermutationTranscript) {st : TranscriptReplay}, ShadowInv b st →
      ShadowInv b (T.foldl TranscriptReplay.step st)
  | [], _, h => h
  | q :: T, _, h => by
    rw [List.foldl_cons]
    exact shadowInv_foldl T (shadowInv_step h q)

theorem shadowInv_first {x y : KeccakState} (hx : x.toList.drop 17 = List.replicate 8 0)
    (hy : y.toList.drop 17 = List.replicate 8 0) :
    ShadowInv (rateFromZero x)
      (TranscriptReplay.step ⟨[], [(zeroState, [])]⟩ (Common.PermutationQuery.forward x, y)) := by
  have hf : [(zeroState, ([] : List UInt8))].find?
      (fun p ↦ decide (p.1.toList.drop 17 = x.toList.drop 17)) = some (zeroState, []) := by
    simp [hx]
  simp only [TranscriptReplay.step, Common.forwardLookup, hf]
  refine ⟨[(y, [] ++ rateFromZero x)], rfl, ?_, _, List.mem_singleton_self _, hy⟩
  intro p hp
  rw [List.mem_singleton] at hp
  subst hp
  exact ⟨[], by simp⟩

/-! ## The evaluations -/

theorem padded_of_unpadded {bs m : List UInt8} (h : keccakUnpadded bs = some m) :
    keccakPadded m = bs := by
  unfold keccakUnpadded at h
  have := List.find?_some h
  simpa using this

theorem length_keccakPadded_pos (m : List UInt8) : 0 < (keccakPadded m).length := by
  simp only [keccakPadded, padBlock, List.length_append, List.length_modify, List.length_replicate,
    rate]
  omega

theorem keccakUnpadded_nil : keccakUnpadded [] = none := by
  rcases h : keccakUnpadded [] with _ | m
  · rfl
  · have := padded_of_unpadded h
    have := length_keccakPadded_pos m
    simp_all

/-- **After the shadowing query every evaluation's padded message starts with `b`.** -/
theorem padded_of_mem_inputs {b : List UInt8} {x y : KeccakState}
    (hx : x.toList.drop 17 = List.replicate 8 0) (hy : y.toList.drop 17 = List.replicate 8 0)
    (T : PermutationTranscript) {m : List UInt8}
    (hm : m ∈ transcriptInputs ((Common.PermutationQuery.forward x, y) :: T))
    (hb : b = rateFromZero x) : b <+: keccakPadded m := by
  subst hb
  obtain ⟨ps, hps, hpre, -⟩ := shadowInv_foldl T (shadowInv_first hx hy)
  simp only [transcriptInputs, keccakEvaluationsOfTranscript, List.foldl_cons, List.mem_map,
    List.mem_filterMap, Option.map_eq_some_iff] at hm
  obtain ⟨_, ⟨p, hp, m', hm', rfl⟩, rfl⟩ := hm
  rw [hps] at hp
  rcases List.mem_append.1 hp with hp | hp
  · rw [padded_of_unpadded hm']
    exact hpre p hp
  · rw [List.mem_singleton] at hp
    subst hp
    rw [keccakUnpadded_nil] at hm'
    cases hm'

theorem length_rateFromZero (x : KeccakState) : (rateFromZero x).length = 136 := by
  simp [rateFromZero, List.length_flatMap]

theorem drop_rateFromZero (x : KeccakState) :
    (rateFromZero x).drop 128 = wordBytes (Keccak.lane x 16) := by
  have hA : ((List.range 16).flatMap fun i ↦
      wordBytes (Keccak.lane zeroState i ^^^ Keccak.lane x i)).length = 128 := by
    simp [List.length_flatMap]
  rw [rateFromZero, List.range_succ, List.flatMap_append, List.drop_left' hA]
  simp

theorem keccakPadded_take {m : List UInt8} (hm : 136 ≤ m.length) :
    (keccakPadded m).take 136 = m.take 136 := by
  have hk : 136 ≤ 136 * (m.length / 136) := by
    have : 1 ≤ m.length / 136 := (Nat.one_le_div_iff (by norm_num)).2 hm
    omega
  rw [keccakPadded, rate, List.take_append_of_le_length (by simp; omega), List.take_take,
    Nat.min_eq_left hk]

/-- **No keyed input has a padded message starting with the shadowing state's rate.** -/
theorem not_keyed_of_shadow (seed : Digest) (m : List UInt8) :
    ¬ rateFromZero shadowState <+: keccakPadded (keyedInput seed m) := by
  intro h
  have hlen : 136 ≤ (keyedInput seed m).length := by
    rw [length_keyedInput]; omega
  have hb := List.prefix_iff_eq_take.1 h
  rw [length_rateFromZero, keccakPadded_take hlen] at hb
  have h1 := congrArg (List.drop 128) hb
  rw [drop_rateFromZero] at h1
  have h2 : ((keyedInput seed m).take 136).drop 128 = List.replicate 8 0 := by
    rw [List.drop_take, keyedInput, List.append_assoc, List.drop_append,
      List.drop_eq_nil_of_le (by rw [digestBytes_length]; omega), List.nil_append,
      digestBytes_length, List.drop_append_of_le_length (by rw [List.length_replicate]; omega),
      List.drop_replicate, List.take_append_of_le_length (by rw [List.length_replicate]; omega),
      List.take_replicate]
    rfl
  rw [h2] at h1
  exact absurd h1 (by decide)

/-- **A shadowing query empties the list read off a transcript.** -/
theorem replayShadowed : ReplayShadowed := by
  refine ⟨shadowState, cap_shadowState, fun y hy seed T ↦ ?_⟩
  refine List.eq_nil_iff_forall_not_mem.2 fun m hm ↦ ?_
  rw [mem_queriedList] at hm
  exact not_keyed_of_shadow seed m (padded_of_mem_inputs cap_shadowState hy T hm rfl)

end Recursion.Salted
