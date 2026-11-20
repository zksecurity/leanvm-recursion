/-
  RecursionStatement.Fresh

  The end statement: soundness of aggregation for claims on a fresh message, under a zero-testing
  hypothesis on Keccak.
-/

module

public import RecursionStatement.Games
public import RecursionStatement.Generic
public import RecursionStatement.Cost
public import LeanDa.Membership

/-!
# Soundness for fresh messages

An accepted root whose claims the extracted tree does not hold is a break of one of five games
(`RecursionStatement/Games.lean`). A bound on its probability needs a hypothesis on Keccak, and a
fixed hash without a salt admits no bound that holds for every program: a program can have an
accepted proof of a false statement written into it. A statement's
digest is the public input of its proof, so a statement that lists a claim on a message chosen at
random after the program is fixed has a salted transcript. The statement here is about such
claims.

**The adversary** is a program `A` of leanVM's cost machine of size at most `s`, run within budget
`t` on a uniformly random leanXMSS message `ρ` (`uniformMessage`), its output parsed as a tree
output (`runOn`).

**A fresh DA root.** A DA root is fresh when it reaches `ρ` through the listed inputs
(`ReachesMessage`): it is the Keccak-256 digest of a listed input that contains `ρ`'s bytes, or that
contains a digest that reaches `ρ`. A matrix with `ρ` in a cell has a root that reaches `ρ` when the
inputs of the cell's Merkle path are listed; any other chain of listed inputs counts as well.

**The event** `FreshClaimBroken D d ρ o`: the root is accepted, and a leanXMSS or leanSPHINCS
claim of the root on the message `ρ` has no raw signature in the extracted tree and is in no
frontier node's list, or the DA root is fresh and the tree does not hold it (`DaHeld`). A statement
carries `ρ` (`CarriesMessage`) when it lists a claim on `ρ`, or when its DA digest is the one the
outer verifier expects for a fresh DA root, and not the zero digest.

**The attempts** at an output are the program's budget in Keccak-f evaluations (`keccakFPrice`) and
the verifier's `12674` permutation calls at each node that carries `ρ`, distinct as statement and
proof (`attempts`, `messageNodes`); `expectedAttempts` is their mean over `ρ`.

**The hypothesis** `FreshZeroTesting D d κ s t`: for every such program, the probability that at a
node carrying `ρ` a challenge of its proof leaves doom (`SaltedEscape`), that a node carrying `ρ`
with a child carrying `ρ` has a bad batching challenge (`SaltedBatchBad`), or that a node's matrix opens the
claim the outer verifier derives from a fresh DA root while a row is not a codeword
(`SaltedMembership`), with no collision among the listed inputs, is at most `κ` times the expected
attempts times the density of bad challenges, plus `s·t·2^-256`. `κ` is the factor by which a
program may beat `t / keccakFPrice` evaluations: programs that compute Keccak-f below leanVM's
compiled price, or that share work between attempts. The bound is vacuous for `κ` near
`2^128 / ā`, `ā` the expected attempts. For the witness game it is the
largest escape bound of leanVM's certificate at a group (`certEscapeBound`); the bad sets of an
escape over a partial list are `BadChallenges`, whose share `badChallengesDensity` bounds by the
same `2^-128`. The
batching's is leanVM's `batchε 17`, the membership test's is the largest share of challenges at
which a row that is not a codeword passes it (`membershipDensity`). The hypothesis is modelled on
zero-testing [LS24, FS26] (references in `docs/games.md`), which those papers define for polynomial commitments, asymptotically.

**What is salted.** A statement's digest is its proof's public input, so every challenge of the
proof of a statement carrying `ρ` depends on `ρ`. The batching absorbs the children's statement
digests, so its challenges depend on `ρ` at a node with a child carrying `ρ`. The membership
challenge is computed from the DA root, and the expected DA digest from the root and the
challenge, so both depend on `ρ` for a fresh root. Merkle nodes and the listed inputs do not
absorb a statement.

**The shape of the hypothesis.** It is made against six scenarios.

* *A stored batching solution.* A node can hold a claim on `ρ` by a raw signature of a key the
  program generates, and have children with hints that give a bad batching challenge, found once
  and stored in the program. The batching's seed is fixed, so only a node that passes a claim on
  `ρ` to a child has a batching transcript that absorbs `ρ`, through that child's statement digest.
* *Free attempts by the verifier's calls.* Every challenge group of every node carrying `ρ` is an
  attempt whose permutation calls the verifier makes, not the program. Their number is not bounded
  by the listed data alone: a node's execution runs the memory image that its own proof's layout
  places in the decoded stack (leanVM's `memoryImage`), so one listed stack holds as many memory
  windows as there are placements, and the child proofs in each are different nodes. The attempts
  therefore count the verifier's `12674` calls at each node carrying `ρ` on the output itself, in
  their mean over `ρ`, besides the program's budget.
* *Stored answers.* A program of size `s` can contain winning outputs for about `s` messages,
  found offline. The term `s·t·2^-256` is the price of such advice over a salt of `256` bits.
* *A DA root fixed in advance.* A program can store a matrix that fails the membership test's
  soundness, with its root. The event counts a DA root only when it reaches `ρ` through listed
  inputs, and a stored root reaches `ρ` only through a listed input with that digest, found after
  `ρ`: a preimage.
* *A stored opening.* A node can open a DA claim on a root that is not fresh, with a stored matrix
  whose membership challenge is bad. The claim's digest is then the root statement's DA digest only
  by a collision with the claim the outer verifier derives, which the collision advantage counts;
  the membership event is salted only at claims whose root is fresh.
* *The DA tree outside the list.* The extraction does not read a matrix's Merkle tree through the
  list: the matrix is part of the decoded witness and the guest program hashes it. The list enters
  the DA part only to say which roots are fresh.

**What stays an advantage.** Awareness is a knowledge assumption on provers. The collisions among
Merkle nodes and among the listed inputs do not absorb the statement, so they are not salted; the
collision of a node's DA claim with the derived one is counted with them in the collision
advantage.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash
open LeanVM.Node
open scoped ENNReal

@[expose] public section

/-! ## The adversary -/

/-- The uniform distribution on messages. -/
noncomputable def uniformMessage : PMF HashSig.Message :=
  PMF.ofFintype (fun _ ↦ (Fintype.card HashSig.Message : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp) (by simp))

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

/-- **The adversary's output** on the message `ρ`: the program `A`, of size at most `s`, run on
`ρ` within budget `t`, its output parsed. -/
def runOn (A : Cost.MachineProgram) (s t : ℕ) (ρ : HashSig.Message) : Option TreeOutput :=
  (Cost.outputWithin A s t (Cost.encodeValue ρ)).bind Cost.decodeValue

/-- A tree output to read the advantages on: the adversary's, or a fixed one where it outputs
none. -/
instance : Inhabited TreeOutput := ⟨⟨⟨⟨[], [], default⟩, ⟨[], 0⟩⟩, ⟨[], []⟩, [], none⟩⟩

/-- The adversary's output as a function of the message, for the advantages. -/
def outputOn (A : Cost.MachineProgram) (s t : ℕ) (ρ : HashSig.Message) : TreeOutput :=
  (runOn A s t ρ).getD default

/-- The probability over the message that the adversary's output has the property `E`. -/
noncomputable def saltProb (A : Cost.MachineProgram) (s t : ℕ)
    (E : HashSig.Message → TreeOutput → Prop) : ℝ≥0∞ :=
  uniformMessage.toOuterMeasure {ρ | ∃ o, runOn A s t ρ = some o ∧ E ρ o}

/-! ## The events -/

/-- **A statement lists a claim on the message `ρ`**, leanXMSS or leanSPHINCS. -/
def ListsMessage (ρ : HashSig.Message) (s : NodeStatement) : Prop :=
  (∃ claim ∈ s.claims.xmss, claim.2 = ρ) ∨ ∃ claim ∈ s.claims.sphincs, claim.2 = ρ

/-- The message's `32` bytes, as a claim's bytes end in it (`claimBytes`). -/
def messageBytes (ρ : HashSig.Message) : List UInt8 := HashSig.littleEndianBytes 32 ρ

/-- **A digest reaches the message through the listed inputs**: it is the Keccak-256 digest of a
listed input that contains the message's bytes, or that contains the bytes of a digest that
reaches the message. -/
inductive ReachesMessage (L : List Bytes) (ρ : HashSig.Message) : Digest → Prop
  | message {x : Bytes} : x ∈ L → messageBytes ρ <:+: x → ReachesMessage L ρ (keccak256 x)
  | digest {x : Bytes} {e : Digest} : x ∈ L → digestBytes e <:+: x → ReachesMessage L ρ e →
      ReachesMessage L ρ (keccak256 x)

/-- **A statement carries the message**: it lists a claim on `ρ`, or its DA digest is the one the
outer verifier expects for a DA root that reaches `ρ` through the listed inputs, and not the zero
digest. -/
def CarriesMessage (L : List Bytes) (ρ : HashSig.Message) (daRoot : Option Digest)
    (s : NodeStatement) : Prop :=
  ListsMessage ρ s ∨ ∃ R, daRoot = some R ∧ ReachesMessage L ρ R ∧
    s.claims.daDigest = daDigestOf (some R) ∧ daDigestOf (some R) ≠ zeroDigest

/-- The nodes of the extracted tree that carry `ρ`, as statement and proof. -/
def messageNodes (D : Cost.MachineProgram) (d : ℕ) (ρ : HashSig.Message) (o : TreeOutput) :
    Set (NodeStatement × Proof) :=
  {p | ∃ n ∈ o.tree D d, CarriesMessage o.list ρ o.daRoot n.statement ∧
    p = (n.statement, n.proof)}

/-- **A claim on the fresh message is broken**: the root is accepted, and a leanXMSS or leanSPHINCS claim of the root on `ρ` has no raw signature in the extracted tree
and is in no frontier node's list, or the DA root reaches `ρ` through the listed inputs and the tree
does not hold it. -/
def FreshClaimBroken (D : Cost.MachineProgram) (d : ℕ) (ρ : HashSig.Message) (o : TreeOutput) :
    Prop :=
  RootAccepted o.statement o.proof o.daRoot ∧
    ((∃ claim ∈ o.statement.claims.xmss, claim.2 = ρ ∧ ¬ XmssBacked (o.tree D d) claim ∧
        ¬ ∃ n ∈ o.tree D d, n.level = d ∧ claim ∈ n.statement.claims.xmss) ∨
      (∃ claim ∈ o.statement.claims.sphincs, claim.2 = ρ ∧ ¬ SphincsBacked (o.tree D d) claim ∧
        ¬ ∃ n ∈ o.tree D d, n.level = d ∧ claim ∈ n.statement.claims.sphincs) ∨
      ∃ R, o.daRoot = some R ∧ ReachesMessage o.list ρ R ∧
        ¬ DaHeld d o.daRoot o.statement (o.tree D d))

/-- **An escape at a node carrying `ρ`**: no collision among the listed inputs, and at a node
carrying `ρ` a challenge of its proof leaves doom (`EscapeAt`). -/
def SaltedEscape (D : Cost.MachineProgram) (d : ℕ) (ρ : HashSig.Message) (o : TreeOutput) :
    Prop :=
  ¬ ListCollision o.list ∧
    ∃ n ∈ o.tree D d, CarriesMessage o.list ρ o.daRoot n.statement ∧ EscapeAt o.list n

/-- **A bad batching challenge at a node passing `ρ` down**: no collision among the listed inputs,
and a node that carries `ρ` and has a child that carries `ρ` has a bad batching challenge. -/
def SaltedBatchBad (D : Cost.MachineProgram) (d : ℕ) (ρ : HashSig.Message) (o : TreeOutput) :
    Prop :=
  ¬ ListCollision o.list ∧
    ∃ n ∈ o.tree D d, CarriesMessage o.list ρ o.daRoot n.statement ∧ ∃ dec, n.decoding = some dec ∧
      (∃ c ∈ dec.witness.children, CarriesMessage o.list ρ o.daRoot c.statement) ∧
      Guest.Batch.BatchBad guestBytecode (Guest.Batch.childClaimsOf guestSeed dec.witness)
        dec.witness.batchingHints

/-- **A bad membership challenge for a fresh DA root**: no collision among the listed inputs, and a
node's matrix opens the claim the outer verifier derives from a
root that reaches `ρ` through the listed inputs, while a row is not a codeword. -/
def SaltedMembership (D : Cost.MachineProgram) (d : ℕ) (ρ : HashSig.Message) (o : TreeOutput) :
    Prop :=
  ¬ ListCollision o.list ∧
    ∃ n ∈ o.tree D d, ∃ dec, n.decoding = some dec ∧ ∃ R matrix,
      dec.witness.daMatrix = some (daClaimOf R, matrix) ∧ ReachesMessage o.list ρ R ∧
      Da.MatrixWitness.Opens R (daClaimOf R).membershipChallenge matrix ∧
      ¬ RowsAreCodewords matrix

/-! ## The hypothesis -/

/-- **The cost of one Keccak-f**: leanVM's compiled Keccak-f[1600] costs at most `335259` in the
machine's prices (`Recursion.keccakF_le_keccakFPrice`, from leanVM's `keccakF_cost`). It normalizes
the budget to Keccak-f evaluations. -/
def keccakFPrice : ℕ := 335259

/-- **The attempts**: the program's budget in Keccak-f evaluations, and the verifier's `12674`
permutation calls on each of `N` proofs. -/
noncomputable def attempts (N t : ℕ) : ℝ≥0∞ := (t : ℝ≥0∞) / keccakFPrice + 12674 * N

/-- **The expected attempts** of the program `A`: the attempts at its output on `ρ`, with `N` the
number of nodes carrying `ρ`, distinct as statement and proof, in their mean over `ρ`. -/
noncomputable def expectedAttempts (D : Cost.MachineProgram) (d : ℕ) (A : Cost.MachineProgram)
    (s t : ℕ) : ℝ≥0∞ :=
  ∑' ρ, uniformMessage ρ *
    attempts ((runOn A s t ρ).elim 0 fun o ↦ (messageNodes D d ρ o).ncard) t

/-- **The escape bound of leanVM's certificate**: the supremum over public inputs and boundaries of
the certificate's escape bound at a group, discounted by the proof of work before it. It stands for
the density of bad challenges in the hypothesis; the bad sets of an escape over a partial list are
`BadChallenges`, whose share `badChallengesDensity` bounds by the same `2^-128`. -/
noncomputable def certEscapeBound : ℝ≥0∞ :=
  ⨆ (input : PublicInput) (h : List Ev),
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 *
      (LeanVM.Protocol.EndToEnd.Sound.leanVmCert Guest.guestProgram input).ε h

/-- **The density of bad membership challenges**: the largest share of the challenges at which a
row that is not a codeword passes the membership test (`LeanDa.acceptSet`). -/
noncomputable def membershipDensity : ℝ≥0∞ :=
  ⨆ (w : LeanDa.Row) (_ : w ∉ LeanDa.rsCode),
    ((LeanDa.acceptSet w).card : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞)

/-- **Keccak satisfies zero-testing at the opening with constant `κ` on fresh messages**: for every program
of size at most `s` and budget `t`, an escape at a node carrying `ρ`, a bad batching challenge at a
node carrying `ρ` and passing it down, and a bad membership challenge for a fresh DA root each have probability
over `ρ` at most `κ` times the attempts times the density, plus `s·t·2^-256`. -/
def FreshZeroTesting (D : Cost.MachineProgram) (d : ℕ) (κ : ℝ≥0∞) (s t : ℕ) : Prop :=
  ∀ A : Cost.MachineProgram,
    saltProb A s t (SaltedEscape D d) ≤
        κ * expectedAttempts D d A s t * certEscapeBound + (s : ℝ≥0∞) * t * 2⁻¹ ^ 256 ∧
      saltProb A s t (SaltedBatchBad D d) ≤
        κ * expectedAttempts D d A s t * Guest.Batch.batchε 17 + (s : ℝ≥0∞) * t * 2⁻¹ ^ 256 ∧
      saltProb A s t (SaltedMembership D d) ≤
        κ * expectedAttempts D d A s t * membershipDensity + (s : ℝ≥0∞) * t * 2⁻¹ ^ 256

/-! ## The statement -/

/-- **Soundness for fresh messages**: under `FreshZeroTesting`, a claim on the fresh message is
broken with probability at most the awareness and collision advantages plus `κ` times the expected
attempts times `2^-128 + 17·2^-191 + (2^14 - 1)·2^-192`, plus `3·s·t·2^-256`. -/
def FreshMessageSoundness (D : Cost.MachineProgram) : Prop :=
  ∀ (d s t : ℕ) (κ : ℝ≥0∞), FreshZeroTesting D d κ s t → ∀ A : Cost.MachineProgram,
    saltProb A s t (FreshClaimBroken D d) ≤
      Adv.aware uniformMessage (outputOn A s t) D d + Adv.collision uniformMessage (outputOn A s t) D d +
        κ * expectedAttempts D d A s t * (2⁻¹ ^ 128 + 17 * 2⁻¹ ^ 191 + (2 ^ 14 - 1) * 2⁻¹ ^ 192) +
        3 * (s : ℝ≥0∞) * t * 2⁻¹ ^ 256

/-- **The expected attempts at a bound on the carrying nodes**: where no output of the program has
more than `N` nodes carrying `ρ`, the expected attempts are at most the attempts at `N` nodes. -/
def ExpectedAttemptsBound (D : Cost.MachineProgram) : Prop :=
  ∀ (d N : ℕ) (A : Cost.MachineProgram) (s t : ℕ),
    (∀ ρ o, runOn A s t ρ = some o → (messageNodes D d ρ o).ncard ≤ N) →
    expectedAttempts D d A s t ≤ attempts N t

/-- **The expected attempts in a tree of depth `d`** are at most the attempts at
`maxTreeNodes d` nodes. -/
def ExpectedAttemptsDepth (D : Cost.MachineProgram) : Prop :=
  ∀ (d : ℕ) (A : Cost.MachineProgram) (s t : ℕ),
    expectedAttempts D d A s t ≤ attempts (maxTreeNodes d) t

end
end Recursion
