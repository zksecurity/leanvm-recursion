/-
  RecursionStatement.SplitSalted

  The split-permutation experiment for the salted verifier with a second public digest: the seed
  and the keyed hash over `V ∘ U`, and a bound on group escapes for tests that read both halves.
-/

module

public import RecursionStatement.Split
public import RecursionStatement.SecondDigest.Seeded
public import LeanVM.Salted.Hash
public import LeanVM.Salted.Node

/-!
# Group escapes of the salted verifier with two ideal halves

The split model of `RecursionStatement/Split.lean` for the salted protocol. For a salted guest `G`
and a salt, the seed is Keccak-256 over `V ∘ U` of the salt's string (`saltString`: the salt, then
the guest's IV input), computed by the experiment with half queries recorded in the adversary's
log before the adversary runs (`splitSeedCalls`). The adversary (`SaltedSplitAdversary`) receives
the salt and the seed, makes half queries and outputs a public input and a proof (`seededSplit`);
the salt is uniform (`saltedSplitExperiment`).

**The verifier** is the verifier with a second public digest at the public input of two digests
whose second is the seed (`saltedInput`), with the keyed hash over `V ∘ U`: the seed at the IV
input and Keccak-256 of the keyed input `σ ‖ 0^240 ‖ x` at every other input `x`
(`splitKeyedHash`).

**The listing.** The listed inputs (`saltedListed`) are the payloads `x` of the Keccak-256
evaluations leanVM's extractor reads off the whole-edge transcript of the log (`projectLog`) whose
message is a keyed input under the seed.

**The event and the bound.** `SaltedSplitEscape`: the verifier accepts the proof, and a group of
the listed history leaves the test's doom at the tables. `SaltedSplitGroupEscape`: for a guest, a
test family over the public inputs of two digests, and an adversary of at most `Q` half queries on
every salt and seed, its probability is at most

  `t δ + eOrd n + t · eCouple g M`,

capped at one, with `t = Q + v` trials, `n = Q + 4k + 2v` half queries of the seed's calls, the
adversary and the referee, `g = v + 1` states per group and `M = n + w + 2g + 2` entries per
private trial, where `v = verifierQueries` and `k = saltBlocks G` is the number of blocks of the
salt's string.
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open Recursion.Salted Recursion.SecondDigest
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

variable (G : SaltedGuest)

/-! ## The seed -/

/-- **The salt's string**: the salt, then the guest's IV input. Its Keccak-256 digest is the
seed. -/
def saltString (salt : Salt) : Bytes := digestBytes salt ++ ivInput G.program

/-- **The seed's calls**: Keccak-256 of the salt's string, each call of `V ∘ U` as half queries
(`halfCalls`). -/
def splitSeedCalls (salt : Salt) : OracleComp SplitOracles Digest :=
  simulateQ halfCalls (keccak256With (m := OracleComp (KeccakState →ₒ KeccakState))
    (fun s ↦ query (spec := KeccakState →ₒ KeccakState) s) (saltString G salt))

/-- **The seed over `V ∘ U`.** -/
def splitSeed (T : Tables) (salt : Salt) : Digest :=
  Id.run (keccak256With (fun s ↦ pure (T.perm s)) (saltString G salt))

/-! ## The experiment -/

/-- **A salted adversary**: on the salt and its seed, coins and half queries, then a public input
and a proof. -/
abbrev SaltedSplitAdversary : Type := Salt → Digest → SplitAdversary

/-- **The seeded adversary**: the seed's calls, then the adversary on the salt and the seed. -/
def seededSplit (B : SaltedSplitAdversary) (salt : Salt) : SplitAdversary := do
  let seed ← splitSeedCalls G salt
  B salt seed

/-- **The salted split experiment**: a uniform salt, then the split experiment of the seeded
adversary. The salt, the tables, the adversary's output and its log, which starts with the seed's
calls. -/
noncomputable def saltedSplitExperiment (B : SaltedSplitAdversary) :
    ProbComp (Salt × Tables × (PublicInput × Proof) × SplitLog) := do
  let salt ← $ᵗ Salt
  (fun r ↦ (salt, r)) <$> splitExperiment (seededSplit G B salt)

/-! ## The verifier and the listing -/

/-- **The public input of two digests** whose second is the seed. -/
def saltedInput (seed : Digest) (input : PublicInput) : PublicInput₂ :=
  ⟨input, PublicInput.ofDigest seed⟩

/-- **The keyed hash over `V ∘ U`** under `seed`: the seed at the guest's IV input, and Keccak-256
over `V ∘ U` of the keyed input at every other input. -/
def splitKeyedHash (T : Tables) (seed : Digest) : Bytes → Option Digest := fun x ↦
  some (if x = ivInput G.program then seed else
    Id.run (keccak256With (fun s ↦ pure (T.perm s)) (keyedInput seed x)))

open Classical in
/-- The payload of a keyed input under `seed`, if the message is one. -/
noncomputable def keyedPayload (seed : Digest) (y : Bytes) : Option Bytes :=
  if ∃ x, keyedInput seed x = y then some (y.drop 272) else none

/-- **The listed inputs** under `seed`: the payloads of the Keccak-256 evaluations of the
whole-edge transcript whose messages are keyed inputs under `seed`. -/
noncomputable def saltedListed (seed : Digest) (ℓ : SplitLog) : List Bytes :=
  ((keccakEvaluationsOfTranscript (projectLog ℓ)).map (·.1)).filterMap (keyedPayload seed)

/-- **A salted split escape**: under the salt's seed over `V ∘ U`, the salted verifier accepts the
proof with the keyed hash, and a group of the listed history of the adversary's log leaves the
test's doom at the tables. -/
def SaltedSplitEscape {w : ℕ} {δ : ℝ≥0∞}
    (Gt : (input : PublicInput₂) → GroupTest (programOf₂ G.program input) w δ) (salt : Salt)
    (input : PublicInput) (T : Tables) (ℓ : SplitLog) (π : Proof) : Prop :=
  let seed := splitSeed G T salt
  let V := seededSecondDigest G.program (saltedInput seed input)
  Accepted V (splitKeyedHash G T seed) (splitPerm T) π ∧ ∃ h h_e,
    h_e <+: listedHistory V (splitKeyedHash G T seed) (splitPerm T) (saltedListed seed ℓ) π ∧
      Boundary h ∧ GroupEnd (programOf₂ G.program (saltedInput seed input)) h h_e ∧
      (Gt (saltedInput seed input)).D T h ∧ ¬ (Gt (saltedInput seed input)).D T h_e

/-! ## The bound -/

/-- The blocks of the salt's string. -/
def saltBlocks : ℕ := (32 + (ivInput G.program).length) / 136 + 1

/-- **The split-permutation bound on group escapes for the salted verifier.** For a salted guest,
a test family over the public inputs of two digests reading at most `w` entries and escaping with
probability at most `δ`, and an adversary of at most `Q` half queries on every salt and seed, a
salted split escape has probability at most `min 1 (t δ + eOrd n + t eCouple g M)`. -/
def SaltedSplitGroupEscape : Prop :=
  ∀ (G : SaltedGuest) (w : ℕ) (δ : ℝ≥0∞) (B : SaltedSplitAdversary) (Q : ℕ),
    (∀ salt seed, Common.QueryCostAtMost (B salt seed) halfCost Q) →
    ∀ Gt : (input : PublicInput₂) → GroupTest (programOf₂ G.program input) w δ,
    Pr{let r ← saltedSplitExperiment G B}[
        SaltedSplitEscape G Gt r.1 r.2.2.1.1 r.2.1 r.2.2.2 r.2.2.1.2] ≤
      min 1 ((Q + verifierQueries : ℕ) * δ +
        eOrd (Q + 4 * saltBlocks G + 2 * verifierQueries) +
        (Q + verifierQueries : ℕ) * eCouple (verifierQueries + 1)
          (Q + 4 * saltBlocks G + 2 * verifierQueries + w + 2 * (verifierQueries + 1) + 2))

end
end Recursion.Split
