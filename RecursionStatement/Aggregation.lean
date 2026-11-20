/-
  RecursionStatement.Aggregation

  The end statement: soundness of aggregation for claims on a uniformly random message, under a
  hypothesis on Keccak.
-/

module

public import RecursionStatement.Games
public import RecursionStatement.Generic
public import RecursionStatement.Cost
public import LeanDa.Membership
public import Cslib.Probability.PMF

/-!
# Aggregation soundness

An accepted root whose claims the extracted tree does not hold wins one of five games
(`RecursionStatement/Games.lean`). A bound on its probability needs a hypothesis on Keccak, and a
fixed hash admits no bound that holds for every program: a program can have an accepted proof of a
false statement written into it. The statement here is about claims on a uniformly random message,
drawn after the program is fixed. A statement's digest is the public input of its proof, so the
message enters every challenge of the proof of a statement that lists a claim on it.

**The adversary** is a program `A` of leanVM's cost machine, run within a budget on a uniformly
random leanXMSS message, its output parsed as a tree output (`A.treeOutput budget message`).
`Pr[message | E]` is the probability that a uniformly random message has the property `E`
(`uniformProbability`).

**The claims on the message are held** (`MessageClaimsHeld depth message o`) when every leanXMSS and
leanSPHINCS claim of the root statement on the message has a raw signature in the tree extracted
down to `depth` levels or sits in a frontier node's list, and a DA root that depends on the message
is held (`DaHeld`). A DA root depends on the message when it reaches it through the listed inputs
(`ReachesMessage`): it is the Keccak-256 digest of a listed input that contains the message's bytes,
or that contains a digest that reaches the message. A matrix with the message in a cell has a root
that depends on the message when the inputs of the cell's Merkle path are listed; any other chain of
listed inputs counts as well.

**The bounded event**: the root is accepted (`RootAccepted`), the claims on the message are not
held, and the output breaks neither awareness nor collision resistance (`BreaksAwareness`,
`FindsCollision`). A statement carries the message (`CarriesMessage`) when it lists a claim on the
message, or when its DA digest is the one the outer verifier expects for a DA root that depends on
the message, and not the zero digest. Following a claim that is not held down the tree gives one of
three events, each with no collision among the listed inputs:

* `EscapeOnMessage`: at a node that carries the message, a challenge of its proof leaves doom;
* `BadBatchingOnMessage`: a node that carries the message and has a child that carries it has a
  bad batching challenge;
* `BadMembershipOnMessage`: a node's matrix opens the claim the outer verifier derives from a DA
  root that depends on the message, while a row is not a codeword.

**Where the message enters.** A statement's digest is its proof's public input, so every challenge
of the proof of a statement that carries the message depends on the message. The batching absorbs
the children's statement digests, so its challenges depend on the message at a node with a child
that carries it. The membership challenge is computed from the DA root, and the expected DA digest
from the root and the challenge, so both depend on the message for a root that depends on it.
Merkle nodes and the listed inputs do not absorb a statement.

**The cost of Keccak-f** (`keccakCost`) is the one parameter of the hypothesis: the least number
of steps of the cost machine in which the adversary evaluates Keccak-f. A smaller value is a weaker
hypothesis and a weaker bound; at `keccakCost = 1` the hypothesis counts one evaluation per step.
leanVM's compiled Keccak-f costs at most `335259` (leanVM's `keccakF_cost`), so a value above that
is not believable.

**The Keccak-f evaluations in play** (`keccakEvaluations keccakCost depth budget`): those the
program can pay for, its budget over `keccakCost`, and the verifier's `12674` permutation calls on
each proof of a tree extracted down to `depth` levels, which has at most `maxTreeNodes depth` nodes
(`extractorRunningTime`).

**The hypothesis**, written out in `AggregationSoundness`: for every program, depth and budget,
each of the three events has probability at most the Keccak-f evaluations in play times the error
of its challenge (`roundError` at the guest program, `batchingError`, `membershipError`), plus `A.size·budget·2^-256`.
The bound is vacuous when the evaluations in play reach `2^128`. The hypothesis is modelled on
zero-testing [LS24, FS26] (references in `docs/games.md`), which those papers define for polynomial
commitments, asymptotically.

**The errors.** `roundError` is the error of a challenge group in leanVM's round-by-round
soundness proof, at most `2^-128` (`Recursion.roundError_le`, from leanVM's `leanVmCert_bound`);
the bad sets of an escape over a partial list are `BadChallenges`, whose share
`badChallengesDensity` bounds by the same `2^-128`. `batchingError` is the error of leanVM's
batching at fewer than `17` children, `17·2^-191` (`Recursion.batchingError_eq`, from leanVM's
`batchε_eq_pow`). `membershipError` is the error of leanDA's membership test, at most
`(2^14 - 1)·2^-192` (`Recursion.membershipError_le`). The hypothesis is stated with the three
errors and the conclusion with their bounds: leanVM's round-by-round soundness enters the proof
through these bounds. The conclusion rounds the batching and membership bounds up,
`17·2^-191 + (2^14 - 1)·2^-192 ≤ 2^-177` (`Recursion.batching_add_membership_le`).

**The shape of the hypothesis.** It is made against five scenarios.

* *A stored batching solution.* A node can hold a claim on the message by a raw signature of a key
  the program generates, and have children with hints that give a bad batching challenge, found
  once and stored in the program. The batching's seed is fixed, so only a node that passes a claim
  on the message to a child has a batching transcript that absorbs the message, through that
  child's statement digest.
* *Stored answers.* A program of size `A.size` can contain winning outputs for about `A.size`
  messages, found offline. The term `A.size·budget·2^-256` is the price of such advice over a
  message of `256` bits.
* *A DA root fixed in advance.* A program can store a matrix that fails the membership test's
  soundness, with its root. The event counts a DA root only when it depends on the message through
  listed inputs, and a stored root does so only through a listed input with that digest, found
  after the message: a preimage.
* *A stored opening.* A node can open a DA claim on a root that does not depend on the message,
  with a stored matrix whose membership challenge is bad. The claim's digest is then the root
  statement's DA digest only by a collision with the claim the outer verifier derives, which
  `FindsCollision` counts; the membership event is taken only at claims whose root depends on the
  message.
* *The DA tree outside the list.* The extraction does not read a matrix's Merkle tree through the
  list: the matrix is part of the decoded witness and the guest program hashes it. The list enters
  the DA part only to say which roots depend on the message.

**Awareness and collisions in the event.** Awareness is a knowledge assumption on provers. The
collisions among Merkle nodes and among the listed inputs do not absorb the statement, so the
message does not enter them; the collision of a node's DA claim with the derived one is counted
with them. The bounded event excludes both, so the probability that the root is accepted and a
claim on the message is not held is at most the bound plus the probabilities that the output breaks
awareness and that it finds a collision.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash
open LeanVM.Node
open scoped ENNReal

@[expose] public section

/-! ## The adversary -/

/-- **The probability that a uniformly random element of the finite type `α` has the property
`E`**: a message, or a salt. -/
noncomputable def uniformProbability {α : Type} [Fintype α] [Nonempty α] (E : α → Prop) : ℝ≥0∞ :=
  let uniform := Cslib.Probability.PMF.uniformOfFintype α
  uniform.toOuterMeasure {x | E x}

/-- `Pr[x | E]`: the probability that a uniformly random `x` has the property `E`. -/
notation3 "Pr[" (...) " | " r:(scoped E => uniformProbability E) "]" => r

/-- A byte: its number modulo `2^8`. -/
instance : Cost.MachineDecoding UInt8 where
  decodeValue | .nat n => some n.toUInt8 | _ => none

/-- A tree output: its statement, its proof, its list and its DA root. -/
instance : Cost.MachineDecoding TreeOutput where
  decodeValue
    | .constructor 0 [s, π, L, r] =>
      do pure ⟨← Cost.decodeValue s, ← Cost.decodeValue π, ← Cost.decodeValue L,
        ← Cost.decodeValue r⟩
    | _ => none

/-- **A program's output within a budget**: the program run on the input, its output if the run's
price is at most the budget. The run's fuel, a bound on its nested calls, is the budget, as each
call costs at least `1`. -/
def _root_.LeanVM.Cost.MachineProgram.outputWithinBudget (A : Cost.MachineProgram) (budget : ℕ)
    (input : Cost.MachineValue) : Option Cost.MachineValue := do
  let (output, price) ← Cost.runMachineProgram A budget input
  guard (price ≤ budget)
  pure output

/-- **The tree output of a program on an input** (a message, or a salt and its seed): the program's
output on the encoded input within the budget, parsed as a tree output. -/
def _root_.LeanVM.Cost.MachineProgram.treeOutput (A : Cost.MachineProgram) (budget : ℕ)
    {α : Type} [Cost.MachineEncoding α] (input : α) : Option TreeOutput :=
  (A.outputWithinBudget budget (Cost.encodeValue input)).bind Cost.decodeValue

/-! ## The claims on the message -/

/-- **A statement lists a claim on the message**, leanXMSS or leanSPHINCS. -/
def ListsMessage (message : HashSig.Message) (s : NodeStatement) : Prop :=
  (∃ claim ∈ s.claims.xmss, claim.2 = message) ∨ ∃ claim ∈ s.claims.sphincs, claim.2 = message

/-- The message's `32` bytes, as a claim's bytes end in it (`claimBytes`). -/
def messageBytes (message : HashSig.Message) : List UInt8 := HashSig.littleEndianBytes 32 message

/-- **A digest reaches the message through the listed inputs**: it is the Keccak-256 digest of a
listed input that contains the message's bytes, or that contains the bytes of a digest that
reaches the message. A DA root that reaches the message depends on it. -/
inductive ReachesMessage (L : List Bytes) (message : HashSig.Message) : Digest → Prop
  | message {x : Bytes} : x ∈ L → messageBytes message <:+: x →
      ReachesMessage L message (keccak256 x)
  | digest {x : Bytes} {e : Digest} : x ∈ L → digestBytes e <:+: x → ReachesMessage L message e →
      ReachesMessage L message (keccak256 x)

/-- **A statement carries the message**: it lists a claim on the message, or its DA digest is the
one the outer verifier expects for a DA root that reaches the message through the listed inputs,
and not the zero digest. -/
def CarriesMessage (L : List Bytes) (message : HashSig.Message) (daRoot : Option Digest)
    (s : NodeStatement) : Prop :=
  ListsMessage message s ∨ ∃ R, daRoot = some R ∧ ReachesMessage L message R ∧
    s.claims.daDigest = daDigestOf (some R) ∧ daDigestOf (some R) ≠ zeroDigest

/-- **A leanXMSS claim is held** by the nodes of a tree extracted down to `depth` levels: it has a
raw signature at some node, or it sits in the claim list of a node at level `depth`, the
frontier. -/
def XmssClaimHeld (depth : ℕ) (nodes : List TreeNode) (claim : LeanXmssClaim) : Prop :=
  XmssBacked nodes claim ∨ ∃ n ∈ nodes, n.level = depth ∧ claim ∈ n.statement.claims.xmss

/-- **A leanSPHINCS claim is held** by the nodes of a tree extracted down to `depth` levels: it has
a raw signature at some node, or it sits in the claim list of a node at level `depth`, the
frontier. -/
def SphincsClaimHeld (depth : ℕ) (nodes : List TreeNode) (claim : LeanSphincsClaim) : Prop :=
  SphincsBacked nodes claim ∨ ∃ n ∈ nodes, n.level = depth ∧ claim ∈ n.statement.claims.sphincs

/-- **The tree holds the root's claims on the message**: in the tree extracted from `o` down to
`depth` levels, every leanXMSS and leanSPHINCS claim of the root statement on the message is held,
and a DA root that reaches the message through the listed inputs is held (`DaHeld`). -/
def MessageClaimsHeld (depth : ℕ) (message : HashSig.Message) (o : TreeOutput) : Prop :=
  let tree := o.tree depth
  let xmssHeld := ∀ claim ∈ o.statement.claims.xmss, claim.2 = message →
    XmssClaimHeld depth tree claim
  let sphincsHeld := ∀ claim ∈ o.statement.claims.sphincs, claim.2 = message →
    SphincsClaimHeld depth tree claim
  let daHeld := ∀ R, o.daRoot = some R → ReachesMessage o.list message R →
    DaHeld depth o.daRoot o.statement tree
  xmssHeld ∧ sphincsHeld ∧ daHeld

/-! ## The events on the message -/

/-- **An escape at a node that carries the message**: no collision among the listed inputs, and at
a node of the tree extracted from `o` whose statement carries the message, a challenge of its proof
leaves doom (`EscapeAt`). -/
def EscapeOnMessage (depth : ℕ) (message : HashSig.Message) (o : TreeOutput) : Prop :=
  let carries (s : NodeStatement) := CarriesMessage o.list message o.daRoot s
  ¬ ListCollision o.list ∧ ∃ n ∈ o.tree depth, carries n.statement ∧ EscapeAt o.list n

/-- **A bad batching challenge at a node that passes the message down**: no collision among the
listed inputs, and a node of the tree extracted from `o` that carries the message and has a child
that carries it has a bad batching challenge. -/
def BadBatchingOnMessage (depth : ℕ) (message : HashSig.Message) (o : TreeOutput) : Prop :=
  let carries (s : NodeStatement) := CarriesMessage o.list message o.daRoot s
  let passesDown (dec : SeedStatementAndWitness) := ∃ c ∈ dec.witness.children, carries c.statement
  let batchingBad (dec : SeedStatementAndWitness) :=
    Guest.Batch.BatchBad guestBytecode (Guest.Batch.childClaimsOf guestSeed dec.witness)
      dec.witness.batchingHints
  ¬ ListCollision o.list ∧
    ∃ n ∈ o.tree depth, carries n.statement ∧
      ∃ dec, n.decoding = some dec ∧ passesDown dec ∧ batchingBad dec

/-- **A bad membership challenge for a DA root that depends on the message**: no collision among
the listed inputs, and a node's matrix in the tree extracted from `o` opens the claim the outer
verifier derives from a root that reaches the message through the listed inputs, while a row is
not a codeword. -/
def BadMembershipOnMessage (depth : ℕ) (message : HashSig.Message) (o : TreeOutput) : Prop :=
  let derivedClaimMatrix (dec : SeedStatementAndWitness) (R : Digest) (matrix : Da.MatrixWitness) :=
    dec.witness.daMatrix = some (daClaimOf R, matrix)
  let opensAtChallenge (R : Digest) (matrix : Da.MatrixWitness) :=
    Da.MatrixWitness.Opens R (daClaimOf R).membershipChallenge matrix
  ¬ ListCollision o.list ∧
    ∃ n ∈ o.tree depth, ∃ dec, n.decoding = some dec ∧ ∃ R matrix,
      derivedClaimMatrix dec R matrix ∧ ReachesMessage o.list message R ∧
        opensAtChallenge R matrix ∧ ¬ RowsAreCodewords matrix

/-! ## The Keccak-f evaluations and the errors -/

/-- **The Keccak-f evaluations in play** for a budget and a tree extracted down to `depth` levels,
when one Keccak-f evaluation takes `keccakCost` steps of the cost machine: those the budget pays
for, and the verifier's `12674` permutation calls on the proof of each of the at most `maxTreeNodes
depth` nodes of the tree. leanVM's compiled Keccak-f costs at most `335259` steps (leanVM's
`keccakF_cost`); a `keccakCost` above that is not believable, and at `keccakCost = 1` every step
counts as an evaluation. -/
noncomputable def keccakEvaluations (keccakCost depth budget : ℕ) : ℝ≥0∞ :=
  let paidFor := (budget : ℝ≥0∞) / keccakCost
  let verifierCalls := (12674 : ℝ≥0∞) * maxTreeNodes depth
  paidFor + verifierCalls

/-- **The round error of leanVM's proof system** for the program `prog`: the largest error of a
group of challenges in leanVM's round-by-round soundness proof (the escape bound of `leanVmCert` at
a group, over public inputs and boundaries), discounted by the proof of work before the group. The
bad sets of an escape over a partial list are `BadChallenges`, whose share `badChallengesDensity`
bounds by the same `2^-128`. -/
noncomputable def roundError (prog : LeanIsaProgram) : ℝ≥0∞ :=
  ⨆ (input : PublicInput) (h : List Ev),
    let proofOfWork := (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64
    let groupError := (LeanVM.Protocol.EndToEnd.Sound.leanVmCert prog input).ε h
    proofOfWork * groupError

/-- **The batching error**: the largest share of a batching challenge's values that are bad for the
claims of fewer than `17` children, in leanVM's batching of a node's children's claims (leanVM's
`batchε 17`, `2·17/|E|`). -/
noncomputable def batchingError : ℝ≥0∞ := Guest.Batch.batchε 17

/-- **The membership error**: the error of leanDA's membership test, the largest share of the
challenges at which a row that is not a codeword passes it (`LeanDa.acceptSet`). -/
noncomputable def membershipError : ℝ≥0∞ :=
  ⨆ (row : LeanDa.Row) (_ : row ∉ LeanDa.rsCode),
    let accepting := (LeanDa.acceptSet row).card
    (accepting : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞)

/-! ## The statement -/

/-- **Aggregation soundness**: if one Keccak-f evaluation takes
`keccakCost` steps of the cost machine and for every program, depth and budget an escape, a bad
batching challenge and a bad membership challenge on a uniformly random message each have
probability at most the Keccak-f evaluations in play times its error, plus `A.size·budget·2^-256`,
then the root is accepted, a claim on the message is not held, and the output breaks neither
awareness nor collision resistance with probability at most the Keccak-f evaluations in play times
`2^-128 + 2^-177`, plus `3·A.size·budget·2^-256`. -/
def AggregationSoundness : Prop :=
  ∀ keccakCost : ℕ,
    (∀ (A : Cost.MachineProgram) (depth budget : ℕ),
      Pr[message | ∃ o ∈ A.treeOutput budget message, EscapeOnMessage depth message o] ≤
          keccakEvaluations keccakCost depth budget * roundError Guest.guestProgram +
            (A.size : ℝ≥0∞) * budget * 2⁻¹ ^ 256 ∧
        Pr[message | ∃ o ∈ A.treeOutput budget message, BadBatchingOnMessage depth message o] ≤
          keccakEvaluations keccakCost depth budget * batchingError +
            (A.size : ℝ≥0∞) * budget * 2⁻¹ ^ 256 ∧
        Pr[message | ∃ o ∈ A.treeOutput budget message, BadMembershipOnMessage depth message o] ≤
          keccakEvaluations keccakCost depth budget * membershipError +
            (A.size : ℝ≥0∞) * budget * 2⁻¹ ^ 256) →
    ∀ (A : Cost.MachineProgram) (depth budget : ℕ),
      Pr[message | ∃ o ∈ A.treeOutput budget message,
          RootAccepted o.statement o.proof o.daRoot ∧ ¬ MessageClaimsHeld depth message o ∧
          ¬ BreaksAwareness depth o ∧ ¬ FindsCollision depth o] ≤
        keccakEvaluations keccakCost depth budget *
            (2⁻¹ ^ 128 + 2⁻¹ ^ 177) +
          3 * (A.size : ℝ≥0∞) * budget * 2⁻¹ ^ 256

end
end Recursion
