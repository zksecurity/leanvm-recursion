/-
  RecursionStatement.SplitSalted

  The proof game's events for the salted verifier with a second public digest against two ideal
  halves: the seed and the keyed hash over `V ∘ U`, doom at the halves, and a bound for an adversary
  whose list and proofs are its own output.
-/

module

public import RecursionStatement.Split
public import RecursionStatement.Seg.Second
public import RecursionStatement.Erasure
public import RecursionStatement.QueryCost
public import LeanVM.Salted.Hash
public import LeanVM.Salted.Node

/-!
# The proof game's events with two ideal halves

The split model of `RecursionStatement/Split.lean` for the salted protocol. For a salted guest `G`
and a salt, the seed is Keccak-256 over `V ∘ U` of the salt's string (`saltString`: the salt, then
the guest's IV input), computed with half queries before the adversary runs (`splitSeedCalls`).
The adversary (`SaltedSplitAdversary`) receives the salt and the seed, makes half queries and
outputs a list of inputs and public inputs with proofs (`SaltedOutput`); the keyed input under the
seed of every listed input is then hashed with half queries (`listingCalls`, `seededSplit`); the
salt is uniform (`saltedSplitExperiment`).

**The verifier** is the verifier with a second public digest at the public input of two digests
whose second is the seed (`saltedInput`), with the keyed hash over `V ∘ U`: the seed at the IV
input and Keccak-256 of the keyed input `σ ‖ 0^240 ‖ x` at every other input `x`
(`splitKeyedHash`). Its doom at the tables is the doom at their halves (`Seg.seededAt₂`).

**The event** (`SaltedProofEscape`): the adversary's list has no collision under the keyed hash,
and the verifier accepts one of its proofs with the hash the list explains, where on the history
read through the list a group without an opening has challenges bad for the doom at the halves
(`BadGroup`), or an unsupported member or residual passes the query group of a level whose
committed word the list holds completely (`QueryPassComplete`).

**The cost** of an output (`outputCost`): the half queries of hashing its list and of a
verification of each proof, two for each block and for each of the `verifierQueries` calls of a
verification. **The bound** (`SaltedSplitProofBound`): for an adversary whose half queries and
the cost of its output are together at most `Q` on every salt and seed, the event has probability
at most

  `eOrd n + n · aDisc (n + 2^37) + n (2^-128 + eCouple g M) / 2`,

capped at one, with `n = Q + 4k` half queries of the seed's calls, the adversary, the listing and
the referee, `g = v + 1` states per group and `M = n + 2^37 + 2g + 2` entries per private trial,
where `v = verifierQueries` and `k = saltBlocks G` is the number of blocks of the salt's string. A
trial costs `2^-128 + eCouple g M` at a forward completion, of which there are at most `n / 2`.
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

/-- **Keccak-256 as half queries**: each call of `V ∘ U` a forward `U` query and a forward `V`
query (`halfCalls`). -/
def splitKeccak256 (data : Bytes) : OracleComp SplitOracles Digest :=
  simulateQ halfCalls (keccak256With (m := OracleComp (KeccakState →ₒ KeccakState))
    (fun s ↦ query (spec := KeccakState →ₒ KeccakState) s) data)

/-- **The seed's calls**: Keccak-256 of the salt's string as half queries. -/
def splitSeedCalls (salt : Salt) : OracleComp SplitOracles Digest :=
  splitKeccak256 (saltString G salt)

/-- **The seed over `V ∘ U`.** -/
def splitSeed (T : Tables) (salt : Salt) : Digest :=
  Id.run (keccak256With (fun s ↦ pure (T.perm s)) (saltString G salt))

/-! ## The experiment -/

/-- **What a salted adversary outputs**: a list of inputs, and public inputs with proofs. -/
abbrev SaltedOutput : Type := List Bytes × List (PublicInput × Proof)

/-- **A salted adversary**: on the salt and its seed, coins and half queries, then a list of
inputs and public inputs with proofs. -/
abbrev SaltedSplitAdversary : Type := Salt → Digest → OracleComp SplitOracles SaltedOutput

/-- **The listing calls** under `seed`: Keccak-256 of the keyed input of each listed input, as half
queries. -/
def listingCalls (seed : Digest) (L : List Bytes) : OracleComp SplitOracles Unit :=
  L.foldr (fun x r ↦ splitKeccak256 (keyedInput seed x) >>= fun _ ↦ r) (pure ())

/-- **The seeded adversary**: the seed's calls, the adversary on the salt and the seed, then the
listing calls of its list. -/
def seededSplit (B : SaltedSplitAdversary) (salt : Salt) :
    OracleComp SplitOracles SaltedOutput := do
  let seed ← splitSeedCalls G salt
  let out ← B salt seed
  listingCalls seed out.1
  pure out

/-- **The salted split experiment**: a uniform salt, then the split experiment of the seeded
adversary. The salt, the tables, the adversary's output and its log, which starts with the seed's
calls and ends with the listing calls. -/
noncomputable def saltedSplitExperiment (B : SaltedSplitAdversary) :
    ProbComp (Salt × Tables × SaltedOutput × SplitLog) := do
  let salt ← $ᵗ Salt
  (fun r ↦ (salt, r)) <$> splitExperiment (seededSplit G B salt)

/-! ## The verifier and the event -/

/-- **The public input of two digests** whose second is the seed. -/
def saltedInput (seed : Digest) (input : PublicInput) : PublicInput₂ :=
  ⟨input, PublicInput.ofDigest seed⟩

/-- **The keyed hash over `V ∘ U`** under `seed`: the seed at the guest's IV input, and Keccak-256
over `V ∘ U` of the keyed input at every other input. -/
def splitKeyedHash (T : Tables) (seed : Digest) : Bytes → Option Digest := fun x ↦
  some (if x = ivInput G.program then seed else
    Id.run (keccak256With (fun s ↦ pure (T.perm s)) (keyedInput seed x)))

/-- **A salted proof escape**: under the salt's seed over `V ∘ U`, the list has no collision under
the keyed hash, and the verifier with a second public digest accepts one of the proofs with the
hash the list explains, where a group without an opening has challenges bad for the doom at the
tables' halves, or an unsupported member or residual passes the query group of a completely listed
level. -/
def SaltedProofEscape (salt : Salt) (T : Tables) (out : SaltedOutput) : Prop :=
  let seed := splitSeed G T salt
  let hash := splitKeyedHash G T seed
  ¬ Collision G.program hash out.1 ∧ ∃ z ∈ out.2,
    Accepted (seededSecondDigest G.program (saltedInput seed z.1))
        (listedTable G.program hash out.1) (splitPerm T) z.2 ∧
      (BadGroup (Seg.seededAt₂ (Seg.tableSegments T) G.program (saltedInput seed z.1)) hash
          (splitPerm T) out.1 z.2 ∨
        QueryPassComplete (seededSecondDigest G.program (saltedInput seed z.1)) hash (splitPerm T)
          out.1 z.2)

/-! ## The bound -/

/-- The blocks of the salt's string. -/
def saltBlocks : ℕ := (32 + (ivInput G.program).length) / 136 + 1

/-- The blocks of hashing a list's keyed inputs. -/
def listingBlocks (L : List Bytes) : ℕ := (L.map fun x ↦ (272 + x.length) / 136 + 1).sum

/-- **The cost of an output**: the half queries of hashing its list and of a verification of each
proof, two for each block and for each of the `verifierQueries` calls of a verification. -/
def outputCost (out : SaltedOutput) : ℕ :=
  2 * (listingBlocks out.1 + out.2.length * verifierQueries)

/-- **The split-permutation bound on the proof game's events for the salted verifier.** For a
salted guest and an adversary whose half queries and the cost of its output are together at most
`Q` on every salt and seed, a salted proof escape has probability at most
`min 1 (eOrd n + n aDisc (n + 2^37) + n (2^-128 + eCouple g M) / 2)`, `n = Q + 4k`. -/
def SaltedSplitProofBound : Prop :=
  ∀ (G : SaltedGuest) (B : SaltedSplitAdversary) (Q : ℕ),
    (∀ salt seed, QueryCostThenAtMost (B salt seed) halfCost outputCost Q) →
    let n := Q + 4 * saltBlocks G
    Pr{let r ← saltedSplitExperiment G B}[SaltedProofEscape G r.1 r.2.1 r.2.2.1] ≤
      min 1 (eOrd n + n * aDisc (n + 2 ^ 37) +
        n * ((2 : ℝ≥0∞)⁻¹ ^ 128 +
          eCouple (verifierQueries + 1) (n + 2 ^ 37 + 2 * (verifierQueries + 1) + 2)) / 2)

/-! ## The bound against stored data -/

/-- The cost of a forward `V` answer at the seed's root after `p` preset edges and `n` half
queries: its digest that of one of the `p` preset inputs. -/
noncomputable def pSeedRoot (p n : ℕ) : ℝ≥0∞ :=
  p * 2 ^ 1344 / (2 ^ 1600 - ((p + n : ℕ) : ℝ≥0∞))

/-- The cost of a half query's flags and preset steps off the seed's root after `p` preset edges
and `n` half queries: the flags, and a forward answer with the `cap8` of a preset input of `U` or
equal to a preset input of `V`. -/
noncomputable def pFlagPreset (p n : ℕ) : ℝ≥0∞ :=
  pFlagAt n (p + n) + p * (2 ^ 1088 + 1) / (2 ^ 1600 - ((p + n : ℕ) : ℝ≥0∞))

/-- **The bound from `p` preset edges** at `n` half queries and `k` blocks of the salt's string:
the salt a preset input's digest, the flags and the preset steps, the seed's root among the `2k`
half queries of the seed, and the aliases and the trials. -/
noncomputable def presetProofBound (k n p : ℕ) : ℝ≥0∞ :=
  p * 2⁻¹ ^ 256 + n * pFlagPreset p n + 2 * k * pSeedRoot p n +
    n * (aDisc (p + n + 2 ^ 37) + ((2 : ℝ≥0∞)⁻¹ ^ 128 +
      eCouple (verifierQueries + 1) (p + n + 2 ^ 37 + 2 * (verifierQueries + 1) + 2)) / 2)

variable {S : ℕ}

/-- **The salted split experiment with stored data**: uniform tables, `S` bits computed from all of
them, a uniform salt, then the seeded adversary on the bits. The tables, the salt, the adversary's
output and its log. -/
noncomputable def storedSplitExperiment (f : Tables → BitVec S)
    (A : BitVec S → SaltedSplitAdversary) : ProbComp (Tables × Salt × SaltedOutput × SplitLog) :=
  do
  let T ← uniformTables
  let salt ← $ᵗ Salt
  let z ← (simulateQ (loggedSplit T) (seededSplit G (A (f T)) salt)).run []
  pure (T, salt, z)

/-- **The split-permutation bound on the proof game's events against stored data.** For a salted
guest, `S` bits computed from the whole pair of halves before the salt is drawn, and an adversary
on them whose half queries and the cost of its output are together at most `Q` on every advice,
salt and seed, a salted proof escape has probability at most twice the bound from
`6 (S + 512) (4k + (2^23 + 2) Q)` preset edges at `Q + 4k` half queries, and `2 · 2^-256`. -/
def SaltedSplitStoredBound : Prop :=
  ∀ (G : SaltedGuest) (S : ℕ) (f : Tables → BitVec S) (A : BitVec S → SaltedSplitAdversary)
    (Q : ℕ), (∀ a salt seed, QueryCostThenAtMost (A a salt seed) halfCost outputCost Q) →
    Pr{let r ← storedSplitExperiment G f A}[SaltedProofEscape G r.2.1 r.1 r.2.2.1] ≤
      2 * presetProofBound (saltBlocks G) (Q + 4 * saltBlocks G)
          (6 * (S + 512) * (4 * saltBlocks G + (2 ^ 23 + 2) * Q)) +
        2 * (2 : ℝ≥0∞)⁻¹ ^ 256

end
end Recursion.Split
