/-
  RecursionStatement.Games

  The four games of a tree adversary against Keccak, their advantages, and the program that
  referees the witness-CI game.
-/

module

public import RecursionStatement.Tree
public import RecursionStatement.Doom

/-!
# The four games

Knowledge soundness with a real hash cannot read a random oracle's query log. Here the adversary
outputs, next to its root statement and proof, the list of the Keccak-256 inputs it computed, and
the tree extractor reads only that list. An accepted root whose extracted tree is not good is then
one of four breaks of Keccak, each a game the same tree adversary plays.

**Doom.** leanVM proves its verifier sound round by round. Its proof defines a *doom* predicate on
the prefixes of a transcript, the state function of round-by-round soundness: it holds at the start
when the statement is false, no prover message can make it fail, and it fails at the end of every
accepting transcript. Only a verifier challenge can leave doom, and the probability that a random
challenge does is the round's error. Under Fiat–Shamir the challenges are Keccak outputs, so
*leaving doom* is the bad-challenge relation of the Fiat–Shamir transform: a challenge computed by
Keccak that falls into the set of bad challenges of its round. leanVM's doom is `leanVmCert`'s, and
`leanVmDoom` (`RecursionStatement/Doom.lean`) computes it. It reads each committed word on its
listed columns, those with an opening the list explains; the other columns are left empty.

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
  reads the words on their listed columns, and a smaller listing has fewer candidates. Without a
  collision a listed column's leaf is the one the root fixes, so the candidates of any listing are
  among those of the fullest listing the root allows; a challenge without openings leaves doom only
  if it is bad for one of these, a set the root fixes before the challenge is computed. So this is a
  break of correlation intractability for leanVM's round-by-round relation.
* **Batching correlation intractability** (`BreaksBatchCI`): the same assumption for the relation
  of the batching inside the guest program, which folds a node's children's claims into one with
  challenges computed by Keccak-f[1600]. It is broken when, at some node, a batching challenge is
  bad for the children's claims (leanVM's `BatchBad`).
* **Collision resistance** (`FindsCollision`): it is broken by two different listed inputs with one
  Keccak-256 digest (`Collision`, the verifier's IV input among them), or, at some node, two
  different candidate inputs of the decoded and the given statement's digests with one digest
  (leanVM's `HasCollision` of `collisionCandidates`).

The advantage of each game (`Adv.aware`, `Adv.witnessCI`, `Adv.batchCI`, `Adv.collision`) is its
probability over the adversary's coins.

**The referee.** The witness-CI game is decided by a program: `witnessCIReferee` runs the computable
tree extractor and, at every node, the escape game at leanVM's computed doom. On a list without a
collision it answers `true` exactly when the game is broken (`Recursion.witnessCIReferee_iff`). It
enumerates candidates and messages, so it is a definition of the game, not an efficient check.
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

/-! ## The games -/

/-- The tree extracted from a tree output. -/
def TreeOutput.tree (D : Cost.MachineProgram) (d : ℕ) (o : TreeOutput) : List TreeNode :=
  extractTree D o.list d o.statement o.proof

/-- **Awareness is broken**: at some node of the extracted tree, the accepted run hashes an input
outside the list, or its challenges leave doom over a word the list leaves incomplete. -/
def BreaksAwareness (D : Cost.MachineProgram) (d : ℕ) (o : TreeOutput) : Prop :=
  ∃ n ∈ o.tree D d, Unaware o.list n

/-- **Witness correlation intractability is broken**: at some node, challenges computed by Keccak
leave doom over words the list holds completely. -/
def BreaksWitnessCI (D : Cost.MachineProgram) (d : ℕ) (o : TreeOutput) : Prop :=
  ∃ n ∈ o.tree D d, EscapeAt o.list n

/-- **Batching correlation intractability is broken**: at some node, a batching challenge
computed by Keccak is bad for the children's claims. -/
def BreaksBatchCI (D : Cost.MachineProgram) (d : ℕ) (o : TreeOutput) : Prop :=
  ∃ n ∈ o.tree D d, BatchBadAt n

/-- **A collision is found**: two listed inputs with one Keccak-256 digest, or at some node two
statement-digest candidates with one digest. -/
def FindsCollision (D : Cost.MachineProgram) (d : ℕ) (o : TreeOutput) : Prop :=
  ListCollision o.list ∨ ∃ n ∈ o.tree D d, DigestCollisionAt n

/-! ## The advantages -/

namespace Adv

variable {Ω : Type} (μ : PMF Ω) (A : Ω → TreeOutput) (D : Cost.MachineProgram) (d : ℕ)

/-- The probability that the adversary breaks awareness. -/
noncomputable def aware : ℝ≥0∞ := μ.toOuterMeasure {ω | BreaksAwareness D d (A ω)}

/-- The probability that the adversary breaks witness correlation intractability. -/
noncomputable def witnessCI : ℝ≥0∞ := μ.toOuterMeasure {ω | BreaksWitnessCI D d (A ω)}

/-- The probability that the adversary breaks batching correlation intractability. -/
noncomputable def batchCI : ℝ≥0∞ := μ.toOuterMeasure {ω | BreaksBatchCI D d (A ω)}

/-- The probability that the adversary finds a collision. -/
noncomputable def collision : ℝ≥0∞ := μ.toOuterMeasure {ω | FindsCollision D d (A ω)}

end Adv

/-! ## The referee of the witness-CI game -/

/-- **The witness-CI referee**: the escape game at leanVM's computed doom, at every node of the
computed tree; on a list without a collision it decides `BreaksWitnessCI`, by enumeration. -/
def witnessCIReferee (D : Cost.MachineProgram) (d : ℕ) (o : TreeOutput) : Bool :=
  (o.tree D d).any fun n ↦
    escapeGame Guest.guestProgram (nodeInput n.statement) keccakAnswers keccakPermAnswers o.list
      n.proof

end
end Recursion
