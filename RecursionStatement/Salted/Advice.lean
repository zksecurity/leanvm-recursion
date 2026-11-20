/-
  RecursionStatement.Salted.Advice

  The local games of the salted leanVM against an ideal permutation of which the adversary holds
  `S` bits of advice: the experiment, and the bounds of the hypothesis of salted aggregation's
  soundness at the collision, batching, membership and proof games.
-/

module

public import RecursionStatement.Salted.Preset
public import RecursionStatement.Advice

/-!
# The salted local games with advice

The model is that of Coretti, Dodis and Guo (CRYPTO 2018, pp. 7–8) for a random permutation of
Keccak states (`RecursionStatement.Advice`): `π` is drawn uniformly, as one object, and a first
stage that sees all of it writes `S` bits.

**The experiment** (`adviceExperiment G f A w check`), for a salted guest `G`, a first stage `f`
(any function of `π` into `S` bits), a second stage `A`, a number of evaluations `w` and a game's
check:

1. `π` is drawn uniformly, and the advice is `f π`;
2. the salt is drawn uniformly, independently of `π`;
3. the seed of the salt is computed, Keccak-256 over `π` of the salt's string, and the second stage
   runs on the advice, the salt and the seed, with coins and queries to `π` and `π⁻¹`
   (`seededAdversary G (A (f π))`);
4. records of at most `w` evaluations are checked by the game's check (`checkWithin`), with
   Keccak-256 the sponge over `π` and Keccak-f[1600] `π` (`keccakCallsOverPermutation π`), and the
   answers the check was given are kept.

**The bounds** (`SaltedLocalGamesAdvice`): with `e = Q + w` for a second stage of at most `Q`
calls of `π` and `π⁻¹` on every advice, salt and seed, and `6(S + 512)e + e ≤ 2^590`, the records
have at most `w` evaluations and win the collision game with probability at most
`collisionBound S e`, the batching game at most `zeroTestBound batchingError S e`, the membership
game at most `zeroTestBound membershipError S e`, and the game of a proof's challenge groups at most
`zeroTestBound proofError S e`. These are the bounds of the hypothesis of
`SaltedAggregationSoundness` at the four games. The seed-link game is not among them.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.KeccakHash LeanVM.Node
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/-! ## The experiment with advice -/

/-- **The verifier's calls over a fixed permutation**: Keccak-256 is the sponge over `π`,
Keccak-f[1600] is `π`. -/
def keccakCallsOverPermutation (π : Equiv.Perm KeccakState) : QueryImpl KeccakCalls ProbComp
  | .inl x => keccak256With (fun s ↦ pure (π s)) x
  | .inr s => pure (π s)

/-- **The salted experiment with advice**: `π` uniform; a uniform salt; the second stage on the
advice `f π`, the salt and its seed against `π`; then the check within `w` evaluations of its
records, with Keccak-256 the sponge over `π` and Keccak-f[1600] `π`. The salt, the records, and the
answers the check was given. -/
noncomputable def adviceExperiment (G : SaltedGuest) {S : ℕ}
    (f : Equiv.Perm KeccakState → BitVec S)
    (A : BitVec S → Salt × Digest → OracleComp Common.RandomPermutationOracles Records) (w : ℕ)
    (check : Salt → Records → OracleComp KeccakCalls Unit) :
    ProbComp (Salt × Records × Unit × Log) := do
  let π ← Advice.uniformPermutation KeccakState
  let salt ← $ᵗ Salt
  let r ← simulateQ (Advice.permutationAnswers π) (seededAdversary G (A (f π)) salt)
  let v ← simulateQ (keccakCallsOverPermutation π) (checkWithin G w (check salt) r)
  pure (salt, r, v)

/-! ## The four games with advice -/

/-- **Four local games with advice: the hypothesis of salted aggregation's soundness at these
games, for an ideal permutation against advice.** For every salted guest, number of bits `S`,
first stage `f` (any function of the permutation into `S` bits), second stage `A` of at most `Q`
calls of `π` and `π⁻¹` on every advice, salt and seed, and `w` with `6(S + 512)e + e ≤ 2^590` for
`e = Q + w`, the records have at most `w` evaluations and win the collision game with probability
at most `collisionBound S e`, the batching game at most `zeroTestBound batchingError S e`, the
membership game at most `zeroTestBound membershipError S e`, and the game of a proof's challenge
groups at most `zeroTestBound proofError S e`. These are the bounds that the hypothesis of
`SaltedAggregationSoundness` assumes at these four games, for a program of `S` bits and effort `e`:
here the advice is counted in bits and the effort in calls of `π` and `π⁻¹`, `Q` of the second
stage and at most `w` of checking its records. -/
def SaltedLocalGamesAdvice : Prop :=
  ∀ (G : SaltedGuest) (S : ℕ) (f : Equiv.Perm KeccakState → BitVec S)
    (A : BitVec S → Salt × Digest → OracleComp Common.RandomPermutationOracles Records) (Q : ℕ),
    (∀ a x, Common.QueryCostAtMost (A a x) Common.permutationCallCost Q) →
    ∀ w : ℕ, 6 * (S + 512) * (Q + w) + (Q + w) ≤ 2 ^ 590 →
      let e : ℝ≥0∞ := ((Q + w : ℕ) : ℝ≥0∞)
      Pr{let z ← adviceExperiment G f A w (collisionCheck G)}[
          z.2.1.evaluations G ≤ w ∧
            WinsCollisionWith (lookH z.2.2.2) (lookF z.2.2.2) G z.1 z.2.1.collisions] ≤
          collisionBound S e ∧
        Pr{let z ← adviceExperiment G f A w (batchingCheck G)}[
          z.2.1.evaluations G ≤ w ∧
            WinsBatchingWith (lookH z.2.2.2) (lookF z.2.2.2) G z.1 z.2.1.batchings] ≤
          zeroTestBound batchingError S e ∧
        Pr{let z ← adviceExperiment G f A w (matrixCheck G)}[
          z.2.1.evaluations G ≤ w ∧
            WinsMembershipWith (lookH z.2.2.2) (lookF z.2.2.2) G z.1 z.2.1.matrices] ≤
          zeroTestBound membershipError S e ∧
        Pr{let z ← adviceExperiment G f A w (proofCheck G)}[
          z.2.1.evaluations G ≤ w ∧
            WinsProofWith (lookH z.2.2.2) (lookF z.2.2.2) G z.1 z.2.1.proofs] ≤
          zeroTestBound proofError S e

end
end Recursion.Salted
