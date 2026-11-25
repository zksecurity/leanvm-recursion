/-
  Recursion.IdealTheorems

  The end file of the ideal-model statements: their proofs against their statements, and their
  axioms.
-/

import Recursion.Split.SegTest
import RecursionStatement.SplitGuest
import Recursion.Split.Salted
import Recursion.Split.PairStored
import RecursionStatement.SplitSaltedGuest
import Recursion.Salted.Ideal.Rpm
import Recursion.Salted.Ideal.Keccak
import Recursion.Salted.Preset.Final
import Recursion.Salted.Advice
import Recursion.Salted.Ideal.Shadow
import Recursion.Salted.Chain.Ideal
import Recursion.Salted.Chain.Advice
import Recursion.AggregationSoundness

/-!
# The ideal-model theorems and the end theorem

This file is not a `module`: it imports leanVM's transfer to the random-permutation model, whose
files are not modules.

The end theorem, `aggregationSoundness`, its exact form `aggregationSoundnessExact` and the figures
`aggregationFigures` (`Recursion/AggregationSoundness.lean`) rest on `adviceTheorems` through the
four games' ideal advantages (`Recursion/Bounded/IdealBounds.lean`), and are pinned here. They are
stated for the salted guest, without a hypothesis about it: they are the forms for a general
correct guest (`Recursion/Bounded/Soundness.lean`) at the salted guest, whose correctness is
`saltedGuest_correct`. The reduction adds at most `2^47` bits to the adversary's program
(`extractorBits_le`). Their axioms are Lean's three.

`saltedIdealTheorems` proves the end statements of `RecursionStatement.Salted.Ideal`: the salted
collision, batching, membership and proof games against an ideal permutation, for adversaries
without advice, the comparison of their bounds with the hypothesis's
(`IdealBoundsWithinHypothesis`), the four games within those bounds (`SaltedLocalGamesRpm`), and that the games with answers, whose events these statements bound, are
at the deployed Keccak the games of `RecursionStatement.Salted.Games`
(`SaltedGamesWithAnswersAtKeccak`). The axioms are Lean's three.

`saltedPresetTheorems` proves the end statements of `RecursionStatement.Salted.Preset`: lemma S1
(`PresetEdgesSimulated`), the collision, batching, membership and proof games against an ideal
permutation of which the adversary has fixed a list of edges in advance (`SaltedLocalGamesPreset`),
and the comparison of their bounds, transferred to advice, with the hypothesis's
(`PresetBoundsWithinHypothesis`), and that the seed call's input of the verifier with a second
public digest is in the root set of its IV (`inRoot_seedInput₂`), so the proof game at that
verifier's seeding is among the preset games. The axioms are Lean's three.

`adviceTheorems` proves the end statements of `RecursionStatement.Advice` and
`RecursionStatement.Salted.Advice`: the agreement of leanVM's lazily sampled permutation started
from a consistent list with a permutation drawn up front among those containing the list
(`LazyEagerAgree`), the transfer from preset edges to advice of Coretti, Dodis and Guo
(`AdviceTransfer`), and the collision, batching, membership and proof games against an ideal
permutation of which the adversary holds `S` bits of advice, within `collisionBound` and
`zeroTestBound` (`SaltedLocalGamesAdvice`). The axioms are Lean's three.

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

`Salted.replayShadowed` (`ReplayShadowed`): one forward query at a state of capacity zero with an
answer of capacity zero empties the list read off a transcript under every seed, the reason the
list is read off chains. Its axioms are Lean's three.

`Split.splitGroupEscape` is the split-permutation bound on group escapes, `SplitGroupEscape` of
`RecursionStatement.Split`, `Split.guestSplitGroupEscape` its form for leanVM's guest with a test of
`w = 2^37` and `δ = 2^-128` (`GuestSplitGroupEscape`), and `Split.guestHalvesSplitEscape` its form
for the doom at the two halves (`Seg.leanVmSplitTest`), a test that reads at most `2^37` half
queries per group. The axioms are Lean's three.

`Split.saltedSplitProofBound` is the split-permutation bound on the proof game's events for the
salted verifier with a second public digest, `SaltedSplitProofBound` of
`RecursionStatement.SplitSalted`: the seed and the keyed hash over `V ∘ U`, the adversary on a
uniform salt and its seed, doom at the two halves. `Split.guestSaltedSplitProofBound` is its form
for the salted guest (`GuestSaltedSplitProofBound`). `Split.saltedSplitStoredBound` is the bound
against data stored about the two halves before the salt is drawn (`SaltedSplitStoredBound`): the
transfer of Coretti, Dodis and Guo for a pair of permutations, at `γ = 2^-256`, to the bound from
preset edges of the halves. The axioms are Lean's three.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound Recursion.Rom Recursion.Rpm
open scoped ENNReal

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

/-- The shadowing query, checked against the statement library. -/
example : Salted.ReplayShadowed := Salted.replayShadowed

/-- The split-permutation statements, checked against the statement library. -/
example : Split.SplitGroupEscape := Split.splitGroupEscape

example : Split.GuestSplitGroupEscape := fun G A Q hA ↦ Split.guestSplitGroupEscape G A Q hA

example : Split.SaltedSplitProofBound := Split.saltedSplitProofBound

example : Split.GuestSaltedSplitProofBound := Split.guestSaltedSplitProofBound

example : Split.SaltedSplitStoredBound := Split.saltedSplitStoredBound

end Recursion

/-- info: 'Recursion.Split.splitGroupEscape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Split.splitGroupEscape

/-- info: 'Recursion.Split.guestSplitGroupEscape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Split.guestSplitGroupEscape

/-- info: 'Recursion.Split.guestHalvesSplitEscape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Split.guestHalvesSplitEscape

/-- info: 'Recursion.Split.saltedSplitProofBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Split.saltedSplitProofBound

/-- info: 'Recursion.Split.guestSaltedSplitProofBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Split.guestSaltedSplitProofBound

/-- info: 'Recursion.Split.saltedSplitStoredBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Split.saltedSplitStoredBound

/-- info: 'Recursion.saltedIdealTheorems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.saltedIdealTheorems

/-- info: 'Recursion.saltedPresetTheorems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.saltedPresetTheorems

/-- info: 'Recursion.adviceTheorems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.adviceTheorems

/-- info: 'Recursion.chainAwarenessTheorems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.chainAwarenessTheorems

/-- info: 'Recursion.Salted.replayShadowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Salted.replayShadowed

/-- info: 'Recursion.aggregationSoundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.aggregationSoundness

/-- info: 'Recursion.aggregationSoundnessExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.aggregationSoundnessExact

/-- info: 'Recursion.aggregationFigures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.aggregationFigures

/-- info: 'Recursion.extractorBits_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.extractorBits_le
