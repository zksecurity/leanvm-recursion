/-
  RecursionStatement.Salted.Halves

  Programs that ask a pair of permutations for calls of their composition and for each half, the
  proof-challenge game over the pair, its advantage and the hypothesis on Keccak-f's halves.
-/

module

public import RecursionStatement.Salted.Comparison
public import RecursionStatement.SplitSalted
public import RecursionStatement.Seg.Test

/-!
# The proof-challenge game over a pair of permutations

Keccak-f[1600] is the composition `V ∘ U` of its two twelve-round segments `U` and `V`
(`keccakHalves`). The proof-challenge game is played over a pair of permutations `T = (U, V)` of
the Keccak state (`Tables`): Keccak-256 is the sponge over `V ∘ U`, and the challenges are bad for
the doom at the two halves (`SaltedProofEscape`).

**A query to the pair** (`PairQuery`) is a call of `V ∘ U`, forward or backward, read off the
constructors `0` and `1` as a program asks the permutation, or a half query, forward or backward
at `U` or `V`, read off the constructors `2` to `5` (`pairAnswer T`). A call costs `callPrice`
steps and a half query `(callPrice + 1) / 2` (`pairPrice`), so asking both halves costs at least
a call. A program's run against the pair is its run with these answers and prices
(`OracleProgram.runWith`).

**A program's checked output** against the pair (`P.halvesOutputFor G callPrice T salt time`): the
program run on the salt and its seed under `V ∘ U`, its result read as proof records, if the run's
steps and the evaluations of checking the records (`proofEvaluationsFor`), at `callPrice` steps
each, are together at most `time`. **The records win** for a salt (`WinsProofAt G T salt records`)
when, with each statement replaced by the public input of its digest with its node count under the
seed (`splitRecords`), they are a salted proof escape at `T`. **The advantage**
(`proofAdvantageFor G callPrice T time bits`) is the most any program of at most `bits` bits wins
with its checked output, over a uniformly random salt.

**The hypothesis on Keccak-f's halves** (`KeccakHalvesAsHardAsRandomFor G callPrice`): for every
time and every number of bits up to `2^64`, the advantage at `keccakHalves` is at most twice the
average advantage over the pairs of permutations of the Keccak state (`𝔼[T | …]`,
`tablesAverage`), and `2^-200`.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Cost Recursion.Split Common
open scoped ENNReal

@[expose] public section

/-! ## Programs with half queries -/

/-- **A query to a pair of permutations** `(U, V)`: a call of `V ∘ U`, forward or backward, or a
half query. -/
inductive PairQuery where
  /-- A call of `V ∘ U`, forward or backward. -/
  | call (q : PermutationQuery KeccakState)
  /-- A query to `U` or `V`, forward or backward. -/
  | half (q : HalfQuery)

/-- A query to the pair from its encoding: the constructors `0` and `1` with a state for a call of
`V ∘ U` forward or backward, as a program asks the permutation; `2` and `3` for `U` forward or
backward, `4` and `5` for `V`. -/
instance : MachineDecoding PairQuery where
  decodeValue
    | .constructor 0 [x] => (decodeValue x : Option KeccakState).map fun x ↦ .call (.forward x)
    | .constructor 1 [y] => (decodeValue y : Option KeccakState).map fun y ↦ .call (.inverse y)
    | .constructor 2 [x] => (decodeValue x : Option KeccakState).map fun x ↦ .half (.fwd .u x)
    | .constructor 3 [y] => (decodeValue y : Option KeccakState).map fun y ↦ .half (.inv .u y)
    | .constructor 4 [x] => (decodeValue x : Option KeccakState).map fun x ↦ .half (.fwd .v x)
    | .constructor 5 [y] => (decodeValue y : Option KeccakState).map fun y ↦ .half (.inv .v y)
    | _ => none

/-- **The pair's answer** to a query: `V (U x)` to a forward call at `x`, `U⁻¹ (V⁻¹ y)` to a
backward call at `y`, and the half's answer to a half query. -/
def pairAnswer (T : Tables) : PairQuery → KeccakState
  | .call (.forward x) => T.perm x
  | .call (.inverse y) => T.1.symm (T.2.symm y)
  | .half q => T.ans q

/-- **The price of a query**: `callPrice` steps for a call, `(callPrice + 1) / 2` for a half
query. -/
def pairPrice (callPrice : ℕ) : PairQuery → ℕ
  | .call _ => callPrice
  | .half _ => (callPrice + 1) / 2

/-! ## The game -/

variable (G : SaltedGuest)

/-- **The evaluations of checking proof records**: the seed's evaluations, the keyed hash of every
listed input, and for each triple its statement's digest with its count and a verifier run on its
proof. -/
def proofEvaluationsFor (records : ProofRecords) : ℕ :=
  seedEvaluations G + (records.list.map fun x ↦ keccakBlocks (272 + x.length)).sum +
    (records.proofs.map fun p ↦ statementEvaluations p.1 + proofEvaluations p.2.2).sum

/-- **A program's checked output against a pair** `T` on a salt within `time` steps, a call at
`callPrice` steps: the program run on the salt and its seed under `V ∘ U`, with its queries
answered by the pair (`pairAnswer`) at their prices (`pairPrice`), its result read as proof
records, if the run's steps and the evaluations of checking the records, at `callPrice` steps
each, are together at most `time`. -/
noncomputable def OracleProgram.halvesOutputFor (P : OracleProgram) (callPrice : ℕ) (T : Tables)
    (salt : Salt) (time : ℕ) : Option ProofRecords := do
  let input := encodeValue (salt, seedUnder G T.perm salt)
  let (result, steps) ← P.runWith (pairAnswer T) (pairPrice callPrice) time input
  let records : ProofRecords ← decodeValue result
  guard (steps + callPrice * proofEvaluationsFor G records ≤ time)
  pure records

/-- **Proof records as a salted output** under `seed` over `V ∘ U`: the list, and each proof with
the public input of its statement's digest with its node count under `seed`, Keccak-256 the sponge
over `V ∘ U`. -/
def splitRecords (T : Tables) (seed : Digest) (records : ProofRecords) : SaltedOutput :=
  (records.list, records.proofs.filterMap fun r ↦
    (statementDigestWith (spongeAnswers T.perm) seed r.1 r.2.1).map fun d ↦
      (PublicInput.ofDigest d, r.2.2))

/-- **The proof-challenge game over a pair is won** by proof records for a salt: under the salt's
seed over `V ∘ U`, the records as a salted output are a salted proof escape at `T`: the list has no
collision under the keyed hash, and the verifier accepts a proof for its statement's digest with
the hash the list explains, where a group without an opening has challenges bad for the doom at
the two halves, or an unsupported member or residual passes the query group of a completely listed
level. -/
def WinsProofAt (T : Tables) (salt : Salt) (records : ProofRecords) : Prop :=
  SaltedProofEscape G salt T (splitRecords T (splitSeed G T salt) records)

/-- **The advantage in the proof-challenge game over a pair** `T`, a call at `callPrice` steps: the
most any oracle program of at most `bits` bits wins with its checked output against `T`, over a
uniformly random salt. -/
noncomputable def proofAdvantageFor (callPrice : ℕ) (T : Tables) (time bits : ℕ) : ℝ≥0∞ :=
  ⨆ P : OracleProgram, ⨆ _ : P.bits ≤ bits,
    Pr[salt | ∃ records ∈ P.halvesOutputFor G callPrice T salt time, WinsProofAt G T salt records]

/-- **The average over a uniformly random pair** of permutations of the Keccak state of a quantity
of a pair. -/
noncomputable def tablesAverage (X : Tables → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ T : Tables, X T) / Fintype.card Tables

/-- `𝔼[T | X]`: the average of `X` over a uniformly random pair `T` of permutations of the Keccak
state. It shares its form with the average over a permutation (`permutationAverage`); the type of
the bound variable, a pair or a permutation, decides which one is meant. -/
notation3 "𝔼[" (...) " | " r:(scoped X => tablesAverage X) "]" => r

/-- **Keccak-f's halves are at most twice as easy as an average pair** of permutations in the
proof-challenge game of the guest `G`, up to `2^-200`, for programs of the same running time and
length of at most `2^64` bits, at `c` steps a call. -/
def KeccakHalvesAsHardAsRandomFor (c : ℕ) : Prop :=
  ∀ time bits : ℕ, bits ≤ 2 ^ 64 →
    proofAdvantageFor G c keccakHalves time bits ≤
      2 * 𝔼[T | proofAdvantageFor G c T time bits] + 2⁻¹ ^ 200

end
end Recursion.Salted
