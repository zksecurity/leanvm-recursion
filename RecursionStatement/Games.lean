/-
  RecursionStatement.Games

  The five games of a tree adversary against Keccak, their advantages, and the program that
  referees the witness-CI game.
-/

module

public import RecursionStatement.Tree
public import RecursionStatement.Doom

/-!
# The five games

Knowledge soundness with a real hash cannot read a random oracle's query log. Here the adversary
outputs, next to its root statement and proof, the list of the Keccak-256 inputs it computed, and
the tree extractor reads only that list. An accepted root whose extracted tree is not good is then
one of four breaks, and one whose claims the tree does not hold is one of five, each a game the
same tree adversary plays: awareness, a knowledge assumption on the prover, and four games on
Keccak's outputs, the fifth being the membership challenge the outer verifier derives from the DA
root.

**Doom.** leanVM proves its verifier sound round by round. Its proof defines a *doom* predicate on
the prefixes of a transcript, the state function of round-by-round soundness: it holds at the start
when the statement is false, no prover message can make it fail, and it fails at the end of every
accepting transcript. Only a verifier challenge can leave doom, and the probability that a random
challenge does is the round's error. Under Fiat–Shamir the challenges are Keccak outputs, so
*leaving doom* is the bad-challenge relation of the Fiat–Shamir transform: a challenge computed by
Keccak that falls into the set of bad challenges of its round. leanVM's doom is `leanVmCert`'s. It
reads each committed word on its listed columns, those with an opening the list explains; the other
columns are left empty.

**The games**, each a predicate on the tree adversary's output (`TreeOutput`), for a decoder
program `D` and a depth `d`:

* **Awareness** (`BreaksAwareness`): the adversary knows what it hashes. It is broken when, at some
  node of the extracted tree, the accepted run hashes an input outside the list (`Unlisted`), or a
  group of challenges that opens columns leaves doom over a committed word the list leaves
  incomplete (`IncompleteQueryEscape`). A word is complete when the list holds its whole Merkle
  tree. A prover that lists only the columns it opens is doomed before its query positions and not
  after them, with nothing wrong with Keccak: such an escape is about what the prover knows.
* **Witness correlation intractability** (`BreaksWitnessCI`): Keccak's outputs are not correlated
  with the bad challenges of a fixed relation. It is broken by every other escape (`WitnessEscape`):
  a group without column openings, over any listing, or a column query over complete words. Doom
  reads the words on their listed columns. For a list `L'` without collisions that contains the
  list, a group without openings that leaves doom has challenges that are bad on the boundary read
  on `L'` (`BadChallenges`): a history that reads fewer columns is doomed there and not after them,
  a set that the history read on `L'` determines, fixed before the challenges relative to every
  such `L'`; for a fixed function there is no canonical largest one. So this is a break
  of correlation intractability for leanVM's round-by-round relation.
* **Batching correlation intractability** (`BreaksBatchCI`): the same assumption for the relation
  of the batching inside the guest program, which folds a node's children's claims into one with
  challenges computed by Keccak-f[1600]. It is broken when, at some node, a batching challenge is
  bad for the children's claims (leanVM's `BatchBad`).
* **Membership correlation intractability** (`BreaksMembershipCI`): the same assumption for
  leanDA's membership test. The outer verifier draws a DA claim's challenge from its root
  (`daClaimOf`); a node's matrix whose root is that claim's passes the test at that challenge
  (leanVM's `Opens`: every row orthogonal to the challenge's dual codeword) while some row is not a
  codeword (`MembershipBadAt`). The root is computed from the matrix before the challenge, and a row
  that is not a codeword passes at fewer than `2^14` of the `2^192` challenges (`lean_da`'s
  `card_acceptSet_le`).
* **Collision resistance** (`FindsCollision`): it is broken by two different listed inputs with one
  Keccak-256 digest (`Collision`, the verifier's IV input among them), or, at some node, two
  different candidate inputs of the decoded and the given statement's digests with one digest
  (leanVM's `HasCollision` of `collisionCandidates`), or a node's DA claim different from the one
  the outer verifier derives from the DA root with the same digest (`DaClaimCollision`, two
  different inputs of Keccak-256 with one digest).

The advantage of each game (`Adv.aware`, `Adv.witnessCI`, `Adv.batchCI`, `Adv.membershipCI`,
`Adv.collision`) is its probability over the adversary's coins.

**The referee.** The witness-CI game is decided by a program: `witnessCIReferee` runs the computable
tree extractor and, at every node, the escape game at leanVM's computed doom (`escapeGame`,
`RecursionStatement/Doom.lean`). On a list without a collision it answers `true` exactly when the
game is broken (`WitnessCIRefereeDecides`, `Recursion.witnessCIReferee_iff`). The codewords doom reads are found by list
decoding; no field element and no message is enumerated.

**Its running time** is bounded in a counting model (`WitnessCIRefereeRunningTime`,
`RecursionStatement/RefereeCost.lean`): a hand-written counted copy of the referee, proved to
compute it, takes at most `refereeBudget d o` steps. A step is a tick of that copy, at prices set in
this repository for field operations, Keccak rounds and fixed-size helpers; the tree, the stack's
list decoder and the WHIR levels' pruning are priced at the budgets proved for leanVM's compiled
programs, in the cost machine's word operations. The budget is about `2^168.6` per node for a proof
without openings, too large for the referee to count as an efficient test of the assumption.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open scoped ENNReal

@[expose] public section

/-! ## The events at a node -/

/-- **Awareness fails at a node**: an unlisted input on its accepted run, or an escape from doom
at a column query over an incomplete word. -/
def Unaware (L : List Bytes) (n : TreeNode) : Prop :=
  Unlisted Guest.guestProgram (nodeInput n.statement) keccakAnswers keccakPermAnswers L n.proof ∨
    IncompleteQueryEscape Guest.guestProgram (nodeInput n.statement) keccakAnswers
      keccakPermAnswers L n.proof

/-- **A collision among the listed inputs.** -/
def ListCollision (L : List Bytes) : Prop := Collision Guest.guestProgram keccakAnswers L

/-- **An escape from doom at a node** other than a column query over an incomplete word. -/
def EscapeAt (L : List Bytes) (n : TreeNode) : Prop :=
  WitnessEscape Guest.guestProgram (nodeInput n.statement) keccakAnswers keccakPermAnswers L
    n.proof

/-- **A bad batching challenge at a node**, at the deployed Keccak. -/
def BatchBadAt (n : TreeNode) : Prop :=
  ∃ decoding, n.decoding = some decoding ∧
    Guest.Batch.BatchBad guestBytecode (Guest.Batch.childClaimsOf guestSeed decoding.witness)
      decoding.witness.batchingHints

/-- **A statement-digest collision at a node**: a Keccak-256 collision among the candidates of the
decoded seed and statement and the deployed seed and the node's statement. -/
def DigestCollisionAt (n : TreeNode) : Prop :=
  ∃ decoding, n.decoding = some decoding ∧
    HasCollision (collisionCandidates decoding.seed decoding.statement guestSeed n.statement)

/-- **A bad membership challenge at a node**: the node's matrix opens a DA claim whose challenge is
the one the outer verifier draws from the claim's root, and some row is not a codeword. -/
def MembershipBadAt (n : TreeNode) : Prop :=
  ∃ decoding, n.decoding = some decoding ∧ ∃ claim matrix,
    decoding.witness.daMatrix = some (claim, matrix) ∧ claim = daClaimOf claim.daRoot ∧
    Da.MatrixWitness.Opens claim.daRoot claim.membershipChallenge matrix ∧
    ¬ RowsAreCodewords matrix

/-- The bytes a DA claim's digest hashes: the root, the challenge's three limbs and a zero word. -/
def daClaimPreimage (claim : DaClaim) : Bytes :=
  digestBytes claim.daRoot ++ E.toBytes claim.membershipChallenge ++ List.replicate 8 0

/-! ## The games -/

/-- **Awareness is broken**: at some node of the extracted tree, the accepted run hashes an input
outside the list, or its challenges leave doom over a word the list leaves incomplete. -/
def BreaksAwareness (D : Cost.MachineProgram) (d : ℕ) (o : TreeOutput) : Prop :=
  ∃ n ∈ o.tree D d, Unaware o.list n

/-- **Witness correlation intractability is broken**: at some node, a group of challenges computed
by Keccak leaves doom, opening no column, or opening columns over words the list holds
completely. -/
def BreaksWitnessCI (D : Cost.MachineProgram) (d : ℕ) (o : TreeOutput) : Prop :=
  ∃ n ∈ o.tree D d, EscapeAt o.list n

/-- **Batching correlation intractability is broken**: at some node, a batching challenge
computed by Keccak is bad for the children's claims. -/
def BreaksBatchCI (D : Cost.MachineProgram) (d : ℕ) (o : TreeOutput) : Prop :=
  ∃ n ∈ o.tree D d, BatchBadAt n

/-- **Membership correlation intractability is broken**: at some node, the membership challenge the
outer verifier draws from a root is bad for the matrix committed to it. -/
def BreaksMembershipCI (D : Cost.MachineProgram) (d : ℕ) (o : TreeOutput) : Prop :=
  ∃ n ∈ o.tree D d, MembershipBadAt n

/-- **A DA claim collision among the nodes**: a node's matrix opens a DA claim whose digest hashes
different bytes from, and has the digest of, the claim the outer verifier derives from the DA
root. -/
def DaClaimCollisionIn (daRoot : Option Digest) (nodes : List TreeNode) : Prop :=
  ∃ R, daRoot = some R ∧ ∃ n ∈ nodes, ∃ decoding, n.decoding = some decoding ∧
    ∃ claim matrix, decoding.witness.daMatrix = some (claim, matrix) ∧
      daClaimPreimage claim ≠ daClaimPreimage (daClaimOf R) ∧
      keccak256 (daClaimPreimage claim) = keccak256 (daClaimPreimage (daClaimOf R))

/-- **A DA claim collision** in the extracted tree. -/
def DaClaimCollision (D : Cost.MachineProgram) (d : ℕ) (o : TreeOutput) : Prop :=
  DaClaimCollisionIn o.daRoot (o.tree D d)

/-- **A collision is found**: two listed inputs with one Keccak-256 digest, or at some node two
statement-digest candidates with one digest, or a DA claim collision. -/
def FindsCollision (D : Cost.MachineProgram) (d : ℕ) (o : TreeOutput) : Prop :=
  ListCollision o.list ∨ (∃ n ∈ o.tree D d, DigestCollisionAt n) ∨ DaClaimCollision D d o

/-! ## The advantages -/

namespace Adv

variable {Ω : Type} (μ : PMF Ω) (A : Ω → TreeOutput) (D : Cost.MachineProgram) (d : ℕ)

/-- The probability that the adversary breaks awareness. -/
noncomputable def aware : ℝ≥0∞ := μ.toOuterMeasure {ω | BreaksAwareness D d (A ω)}

/-- The probability that the adversary breaks witness correlation intractability. -/
noncomputable def witnessCI : ℝ≥0∞ := μ.toOuterMeasure {ω | BreaksWitnessCI D d (A ω)}

/-- The probability that the adversary breaks batching correlation intractability. -/
noncomputable def batchCI : ℝ≥0∞ := μ.toOuterMeasure {ω | BreaksBatchCI D d (A ω)}

/-- The probability that the adversary breaks membership correlation intractability. -/
noncomputable def membershipCI : ℝ≥0∞ := μ.toOuterMeasure {ω | BreaksMembershipCI D d (A ω)}

/-- The probability that the adversary finds a collision. -/
noncomputable def collision : ℝ≥0∞ := μ.toOuterMeasure {ω | FindsCollision D d (A ω)}

end Adv

/-! ## The referee of the witness-CI game -/

/-- **The witness-CI referee**: the escape game at leanVM's computed doom, at every node of the
computed tree; on a list without a collision it decides `BreaksWitnessCI`. The codewords doom reads
are found by list decoding. -/
def witnessCIReferee (D : Cost.MachineProgram) (d : ℕ) (o : TreeOutput) : Bool :=
  (o.tree D d).any fun n ↦
    escapeGame Guest.guestProgram (nodeInput n.statement) keccakAnswers keccakPermAnswers o.list
      n.proof

/-- **The referee decides the witness-CI game** on a list without a collision. -/
def WitnessCIRefereeDecides : Prop :=
  ∀ (D : Cost.MachineProgram) (d : ℕ) (o : TreeOutput),
    witnessCIReferee D d o = true ↔ ¬ ListCollision o.list ∧ BreaksWitnessCI D d o

end
end Recursion
