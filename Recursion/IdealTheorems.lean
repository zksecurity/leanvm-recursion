/-
  Recursion.IdealTheorems

  The end file of the ideal-model statements: their proofs against `RecursionStatement.Ideal`,
  the numbers, and their axioms.
-/

import Recursion.Rpm.Core
import Recursion.Rpm.Batching
import Recursion.Rpm.DigestCollision
import Recursion.Rpm.DaClaimCollision
import Recursion.Rpm.Membership
import Recursion.Rom.Numbers
import Recursion.BatchingNode
import Recursion.Split.CertTest
import Recursion.Split.SegTest
import RecursionStatement.SplitGuest
import Recursion.Salted.Ideal.Rpm
import Recursion.Salted.Ideal.Keccak
import Recursion.Salted.Preset.Final
import Recursion.Salted.Advice
import Recursion.Salted.Ideal.Shadow
import Recursion.Salted.Chain.Ideal
import Recursion.Salted.Chain.Advice

/-!
# The ideal-model theorems

`idealTheorems` proves the end statements of `RecursionStatement.Ideal`: one bound per game of
`RecursionStatement.Games` in leanVM's random-permutation model, awareness and witness correlation
intractability as one. This file is not a
`module`: it imports leanVM's transfer to the random-permutation model, whose files are not
modules. `coreEvents_rpm_closed` is the awareness and witness-CI bound in closed form,
`Q · 2^-128 + 9 Q² · 2^-256 + Q'² · 2^-508` for `Q = QA + 12674 N` and
`Q' = QA + 12674 · 2^30 · N`; `membership_rpm_closed` is the membership bound in closed form,
`Q · 2^-178 + 65 Q² · 2^-256 + Q'² · 2^-508` for `Q = QA + 263171 N` and `Q' = QA + 2229251 N`.
`Split.splitGroupEscape` is the split-permutation bound on group escapes, `SplitGroupEscape` of `RecursionStatement.Split`, `Split.guestSplitGroupEscape` its form for leanVM's guest with a test of `w = 2^37` and `δ = 2^-128`, and `Split.certSplitGroupEscape` and `Split.witnessEscape_split` its form for leanVM's own doom, a test that reads no table. `Split.guestHalvesSplitEscape` is its form for the doom at the two halves (`Seg.leanVmSplitTest`), a test that reads at most `2^37` half queries per group.

`saltedIdealTheorems` proves the end statements of `RecursionStatement.Salted.Ideal`: the salted collision, batching, membership and proof games against an ideal permutation, for adversaries without advice, the comparison of their bounds with the hypothesis's (`IdealBoundsWithinHypothesis`), the hypothesis of `SaltedAggregationSoundness` at the four games (`SaltedLocalGamesRpm`), and that the games with answers, whose events these statements bound, are at the deployed Keccak the games of `RecursionStatement.Salted.Games` (`SaltedGamesWithAnswersAtKeccak`). The axioms are Lean's three.

`saltedPresetTheorems` proves the end statements of `RecursionStatement.Salted.Preset`: lemma S1
(`PresetEdgesSimulated`), the collision, batching, membership and proof games against an ideal
permutation of which the adversary has fixed a list of edges in advance (`SaltedLocalGamesPreset`),
and the comparison of their bounds, transferred to advice, with the hypothesis's
(`PresetBoundsWithinHypothesis`), and that the seed call's input of the verifier with a second public digest is in the root set of its IV (`inRoot_seedInput₂`), so the proof game at that verifier's seeding is among the preset games. The axioms are Lean's three.

`adviceTheorems` proves the end statements of `RecursionStatement.Advice` and
`RecursionStatement.Salted.Advice`: the agreement of leanVM's lazily sampled permutation started
from a consistent list with a permutation drawn up front among those containing the list
(`LazyEagerAgree`), the transfer from preset edges to advice of Coretti, Dodis and Guo
(`AdviceTransfer`), and the collision, batching, membership and proof games against an ideal
permutation of which the adversary holds `S` bits of advice, within the bounds of the hypothesis of
`SaltedAggregationSoundness` (`SaltedLocalGamesAdvice`). The axioms are Lean's three.

`saltedAwarenessTheorems` proves the end statements of awareness against an ideal permutation in
`RecursionStatement.Salted.Ideal`, with the list read off the adversary's queries: awareness
(`SaltedAwarenessRpm`), and awareness with the events of the proof game at that list
(`SaltedQueriedEventsRpm`), and the same at the list read off the queries followed by the list the
adversary outputs (`SaltedJoinedListRpm`), each at most
`(Q + w)·2^-128 + 10(Q + w)²·2^-256 + (Q + w)²·2^-508`; and that one forward query at a state of capacity zero with an answer of capacity zero empties the
list read off a transcript under every seed (`ReplayShadowed`). The axioms are Lean's three.

`chainAwarenessTheorems` proves the end statements of `RecursionStatement.Salted.Awareness`, with
the list read off the chains of the adversary's forward queries (`chainList`): a chain of a
transcript is a chain of every transcript that holds it (`ChainListMonotone`), the chain reading
holds the extractor's (`QueriedListInChainList`), the two agree against the lazily sampled
permutation from no edge except with probability at most `8Q²·2^-512` (`ChainReadingAgrees`), and
awareness, alone and with the proof game's events, is broken at the chain reading without advice
with probability at most `(Q + w)·2^-128 + 10(Q + w)²·2^-256 + 2(Q + w)²·2^-508`
(`SaltedChainEventsRpm`, `SaltedChainAwarenessRpm`), and from a consistent list of at most `P₀`
preset edges with probability at most that bound plus `presetBadBound P₀ (Q + w)`
(`SaltedChainEventsPreset`, `SaltedChainAwarenessPreset`), and against `S` bits of advice about the
permutation with probability at most `zeroTestBound proofError S e + 6e²·2^-256 + 2e²·2^-508`,
`e = Q + w` (`SaltedChainEventsAdvice`, `SaltedChainAwarenessAdvice`), the bound from preset edges
transferred by Coretti, Dodis and Guo's theorem (`ChainBoundsWithinAdvice`). So for an ideal
permutation a prover that lists the keyed inputs it hashed after the salt was published is aware,
whatever it stored before. The axioms are Lean's three.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound Recursion.Rom Recursion.Rpm
open scoped ENNReal

/-- **The ideal-model theorems**: one bound per game. -/
theorem idealTheorems : AwarenessWitnessCIRpm ∧ BatchCIRpm ∧ CollisionRpm ∧ MembershipCIRpm :=
  ⟨fun B Q hB N ↦ coreEvents_rpm B Q hB N, ⟨fun _ _ hb hM B Q hB N ↦ batching_rpm hb hM B Q hB N, batchingAtNodes⟩,
    ⟨fun b B Q hB N ↦ listCollision_rpm b B Q hB N,
      fun b B Q hB N ↦ digestCollision_rpm b B Q hB N, fun B Q hB N ↦ daClaimCollision_rpm B Q hB N⟩,
    ⟨fun B Q hB N ↦ membership_rpm B Q hB N, membershipBad_of_node⟩⟩

/-- **Awareness and witness correlation intractability against an ideal permutation, in closed
form.** -/
theorem coreEvents_rpm_closed (QA N : ℕ) :
    (QA + N * leanVmQueryBound : ℕ) * (εLean + failBound leanVmSeeds (QA + N * leanVmQueryBound)) +
        (N * leanVmQueryBound : ℕ) * (((N * leanVmCost : ℕ) : ℝ≥0∞) / 2 ^ 256) +
        rpmError (QA + N * verifierPermCalls) ≤
      ((QA + N * leanVmQueryBound : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 +
        ((9 * (QA + N * leanVmQueryBound) ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 +
        ((QA + N * verifierPermCalls : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 508 := by
  exact add_le_add (coreBound_le QA N) (le_of_eq rfl)

/-- **Membership correlation intractability against an ideal permutation, in closed form.** -/
theorem membership_rpm_closed (QA N : ℕ) :
    (QA + N * membershipQueryBound : ℕ) *
          (membershipε + membershipFailBound (QA + N * membershipQueryBound)) +
        rpmError (QA + N * membershipPermCalls) ≤
      ((QA + 263171 * N : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 178 +
        ((65 * (QA + 263171 * N) ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 +
        ((QA + 2229251 * N : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 508 := by
  rw [membershipQueryBound_eq, membershipPermCalls_eq, Nat.mul_comm N, Nat.mul_comm N]
  exact add_le_add (membershipBound_le _) (le_of_eq rfl)

/-- **The salted games against an ideal permutation**: four end statements, the comparison of the
bounds, the hypothesis at the four games, and the games with answers at the deployed Keccak. -/
theorem saltedIdealTheorems :
    Salted.SaltedCollisionRpm ∧ Salted.SaltedBatchingRpm ∧
      Salted.SaltedMembershipRpm ∧ Salted.SaltedProofRpm ∧ Salted.IdealBoundsWithinHypothesis ∧
      Salted.SaltedLocalGamesRpm ∧ Salted.SaltedGamesWithAnswersAtKeccak :=
  ⟨Salted.saltedCollisionRpm, Salted.saltedBatchingRpm,
    Salted.saltedMembershipRpm, Salted.saltedProofRpm, Salted.idealBoundsWithinHypothesis,
    Salted.saltedLocalGamesRpm, Salted.saltedGamesWithAnswersAtKeccak⟩

/-- **The salted games from preset edges**: lemma S1, four games, the comparison with the
hypothesis, and the seed call's input for two digests in the root set of its IV. -/
theorem saltedPresetTheorems :
    Salted.PresetEdgesSimulated ∧ Salted.SaltedLocalGamesPreset ∧
      Salted.PresetBoundsWithinHypothesis ∧
      ∀ d pi sd : Digest, Salted.InRoot d (SecondDigest.seedInput₂ d pi sd) :=
  ⟨Salted.presetEdgesSimulated, Salted.saltedLocalGamesPreset,
    Salted.presetBoundsWithinHypothesis, Salted.inRoot_seedInput₂⟩

/-- **Random permutations with advice**: the lazy and the eager permutation agree, the transfer
from preset edges to advice, and the four salted games with advice within the hypothesis's bounds.
-/
theorem adviceTheorems :
    Advice.LazyEagerAgree ∧ Advice.AdviceTransfer ∧ Salted.SaltedLocalGamesAdvice :=
  ⟨Advice.lazyEagerAgree, Advice.adviceTransfer, Salted.saltedLocalGamesAdvice⟩

/-- **Awareness against an ideal permutation, with the list the adversary's queries**: awareness,
awareness with the events of the proof game at that list, the same at that list followed by the
adversary's own, and the shadowing query that empties the list. -/
theorem saltedAwarenessTheorems :
    Salted.SaltedAwarenessRpm ∧ Salted.SaltedQueriedEventsRpm ∧ Salted.SaltedJoinedListRpm ∧
      Salted.ReplayShadowed :=
  ⟨Salted.saltedAwarenessRpm, Salted.saltedQueriedEventsRpm, Salted.saltedJoinedListRpm,
    Salted.replayShadowed⟩

/-- **Awareness at the chain reading**: the reading is not hidden by other queries, holds the
extractor's and agrees with it without preset edges, and awareness at it against an ideal
permutation, alone and with the proof game's events, without advice, from preset edges, and with
advice, with the comparison of the transferred bound.

So for an ideal permutation, a prover that lists the keyed inputs whose chains of permutation calls
it made after the salt was published is aware, except with these probabilities, whatever it stored
about the permutation before. -/
theorem chainAwarenessTheorems :
    Salted.ChainListMonotone ∧ Salted.QueriedListInChainList ∧ Salted.ChainReadingAgrees ∧
      Salted.SaltedChainEventsRpm ∧ Salted.SaltedChainAwarenessRpm ∧
      Salted.SaltedChainEventsPreset ∧ Salted.SaltedChainAwarenessPreset ∧
      Salted.ChainBoundsWithinAdvice ∧ Salted.SaltedChainEventsAdvice ∧
      Salted.SaltedChainAwarenessAdvice :=
  ⟨Salted.chainListMonotone, Salted.queriedListInChainList, Salted.chainReadingAgrees,
    Salted.saltedChainEventsRpm, Salted.saltedChainAwarenessRpm, Salted.saltedChainEventsPreset,
    Salted.saltedChainAwarenessPreset, Salted.chainBoundsWithinAdvice,
    Salted.saltedChainEventsAdvice, Salted.saltedChainAwarenessAdvice⟩

/-- The split-permutation statements, checked against the statement library. -/
example : Split.SplitGroupEscape := Split.splitGroupEscape

example : Split.GuestSplitGroupEscape := fun G A Q hA ↦ Split.guestSplitGroupEscape G A Q hA

example : Split.CertSplitGroupEscape := Split.certSplitGroupEscape

example : Split.WitnessEscapeSplit := Split.witnessEscape_split

end Recursion

/-- info: 'Recursion.idealTheorems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.idealTheorems

/-- info: 'Recursion.coreEvents_rpm_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.coreEvents_rpm_closed

/-- info: 'Recursion.boundedBatchFalse_of_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.boundedBatchFalse_of_node

/-- info: 'Recursion.membership_rpm_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.membership_rpm_closed

/-- info: 'Recursion.Split.splitGroupEscape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Split.splitGroupEscape

/-- info: 'Recursion.Split.guestSplitGroupEscape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Split.guestSplitGroupEscape

/-- info: 'Recursion.Split.certSplitGroupEscape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Split.certSplitGroupEscape

/-- info: 'Recursion.Split.witnessEscape_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Split.witnessEscape_split

/-- info: 'Recursion.Split.guestHalvesSplitEscape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Split.guestHalvesSplitEscape

/-- info: 'Recursion.saltedIdealTheorems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.saltedIdealTheorems

/-- info: 'Recursion.saltedPresetTheorems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.saltedPresetTheorems

/-- info: 'Recursion.adviceTheorems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.adviceTheorems

/-- info: 'Recursion.saltedAwarenessTheorems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.saltedAwarenessTheorems

/-- info: 'Recursion.chainAwarenessTheorems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.chainAwarenessTheorems
