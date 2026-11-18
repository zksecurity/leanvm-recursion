/-
  RecursionStatement.Fresh

  A bound with a number for claims on a fresh message, under a zero-testing hypothesis on Keccak.
-/

module

public import RecursionStatement.Games
public import RecursionStatement.Generic

/-!
# A bound with a number for fresh messages

`aggregationSoundness` bounds the failure probability by four advantages. A bound with a number
needs a hypothesis on Keccak, and a fixed hash without a salt admits no bound that holds for every
program: a program can have an accepted proof of a false statement written into it. A statement's
digest is the public input of its proof, so a statement that lists a claim on a message chosen at
random after the program is fixed has a salted transcript. The statement here is about such
claims.

**The adversary** is a program `A` of leanVM's cost machine of size at most `s`, run within budget
`t` on a uniformly random leanXMSS message `ρ` (`uniformMessage`), its output parsed as a tree
output (`runOn`).

**The event** `FreshClaimBroken D d N ρ o`: the root is accepted, and a leanXMSS or leanSPHINCS
claim of the root on the message `ρ` has no raw signature in the extracted tree and is in no
frontier node's list. It is counted only on outputs whose tree has at most `N` nodes, distinct as
statement and proof, that list a claim on `ρ` (`FewMessageNodes`).

**The hypothesis** `ZeroTestingIdeal D d N κ s t`: for every such program, the probability that
at a node listing a claim on `ρ` a challenge of its proof leaves doom (`SaltedEscape`), or that a
node passing such a claim to a child has a bad batching challenge (`SaltedBatchBad`), with no
collision among the listed inputs, is at most `κ` times the attempts (`attempts N t`: the
program's budget in Keccak-f evaluations, `keccakCost`, plus the verifier's `12674` permutation
calls at each of the `N` nodes) times the density of bad challenges, plus `s·t·2^-256`. The
witness game's density is leanVM's certificate's (`witnessDensity`), the batching's is leanVM's
`batchε 17`. The witness and batching games are zero-testing at the opening, and this is their
quantitative form.

**The shape of the hypothesis.** It is made against three scenarios.

* *A stored batching solution.* A node can hold a claim on `ρ` by a raw signature of a key the
  program generates, and have children with hints that give a bad batching challenge, found once
  and stored in the program. The batching's seed is fixed, so only a node that passes a claim on
  `ρ` to a child has a batching transcript that absorbs `ρ`, through that child's statement digest.
* *Free attempts by the verifier's calls.* A program of few steps can output a stored tree, and
  every challenge group of every node listing `ρ` is an attempt whose permutation calls the
  verifier makes. The attempts therefore count the verifier's `12674` calls at each of `N` nodes
  besides the program's budget.
* *Stored answers.* A program of size `s` can contain winning outputs for about `s` messages,
  found offline. The term `s·t·2^-256` is the price of such advice over a salt of `256` bits.

**What stays an advantage.** Awareness is a knowledge assumption on provers, and the collisions are
about Merkle nodes and the listed inputs, which do not absorb the statement, so neither is salted.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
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

/-- The nodes of the extracted tree that list a claim on `ρ`, as statement and proof. -/
def messageNodes (D : Cost.MachineProgram) (d : ℕ) (ρ : HashSig.Message) (o : TreeOutput) :
    Set (NodeStatement × Proof) :=
  {p | ∃ n ∈ o.tree D d, ListsMessage ρ n.statement ∧ p = (n.statement, n.proof)}

/-- **At most `N` nodes list a claim on `ρ`**, distinct as statement and proof. -/
def FewMessageNodes (D : Cost.MachineProgram) (d N : ℕ) (ρ : HashSig.Message) (o : TreeOutput) :
    Prop :=
  (messageNodes D d ρ o).ncard ≤ N

/-- **A claim on the fresh message is broken**: the root is accepted, at most `N` nodes list a
claim on `ρ`, and a leanXMSS or leanSPHINCS claim of the root on `ρ` has no raw signature in the
extracted tree and is in no frontier node's list. -/
def FreshClaimBroken (D : Cost.MachineProgram) (d N : ℕ) (ρ : HashSig.Message) (o : TreeOutput) :
    Prop :=
  RootAccepted o.statement o.proof o.daRoot ∧ FewMessageNodes D d N ρ o ∧
    ((∃ claim ∈ o.statement.claims.xmss, claim.2 = ρ ∧ ¬ XmssBacked (o.tree D d) claim ∧
        ¬ ∃ n ∈ o.tree D d, n.level = d ∧ claim ∈ n.statement.claims.xmss) ∨
      ∃ claim ∈ o.statement.claims.sphincs, claim.2 = ρ ∧ ¬ SphincsBacked (o.tree D d) claim ∧
        ¬ ∃ n ∈ o.tree D d, n.level = d ∧ claim ∈ n.statement.claims.sphincs)

/-- **An escape at a node listing `ρ`**: no collision among the listed inputs, at most `N` nodes
list a claim on `ρ`, and at one of them a challenge of its proof leaves doom (`EscapeAt`). -/
def SaltedEscape (D : Cost.MachineProgram) (d N : ℕ) (ρ : HashSig.Message) (o : TreeOutput) :
    Prop :=
  ¬ ListCollision o.list ∧ FewMessageNodes D d N ρ o ∧
    ∃ n ∈ o.tree D d, ListsMessage ρ n.statement ∧ EscapeAt o.list n

/-- **A bad batching challenge at a node passing `ρ` down**: no collision among the listed inputs,
at most `N` nodes list a claim on `ρ`, and a node with a child that lists a claim on `ρ` has a bad
batching challenge. -/
def SaltedBatchBad (D : Cost.MachineProgram) (d N : ℕ) (ρ : HashSig.Message) (o : TreeOutput) :
    Prop :=
  ¬ ListCollision o.list ∧ FewMessageNodes D d N ρ o ∧
    ∃ n ∈ o.tree D d, ∃ dec, n.decoding = some dec ∧
      (∃ c ∈ dec.witness.children, ListsMessage ρ c.statement) ∧
      Guest.Batch.BatchBad guestBytecode (Guest.Batch.childClaimsOf guestSeed dec.witness)
        dec.witness.batchingHints

/-! ## The hypothesis -/

/-- **The cost of one Keccak-f**: leanVM's compiled Keccak-f[1600] costs at most `335259` in the
machine's prices (`Recursion.keccakF_le_keccakCost`, from leanVM's `keccakF_cost`). It normalizes
the budget to Keccak-f evaluations; `κ` absorbs programs that compute Keccak-f faster. -/
def keccakCost : ℕ := 335259

/-- **The attempts**: the program's budget in Keccak-f evaluations, and the verifier's `12674`
permutation calls on each of `N` proofs. -/
noncomputable def attempts (N t : ℕ) : ℝ≥0∞ := (t : ℝ≥0∞) / keccakCost + 12674 * N

/-- **The density of bad challenges of leanVM's proofs**: the largest escape bound of leanVM's
certificate at a group, discounted by the proof of work before it, over every public input. -/
noncomputable def witnessDensity : ℝ≥0∞ :=
  ⨆ (input : PublicInput) (h : List Ev),
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 *
      (LeanVM.Protocol.EndToEnd.Sound.leanVmCert Guest.guestProgram input).ε h

/-- **Keccak is `κ`-ideal for leanVM's zero-testing at the opening, on fresh messages**: for every
program of size at most `s` and budget `t`, an escape at a node listing `ρ`, and a bad batching
challenge at a node passing `ρ` down, each have probability over `ρ` at most `κ` times the attempts
times the density, plus `s·t·2^-256`. -/
def ZeroTestingIdeal (D : Cost.MachineProgram) (d N : ℕ) (κ : ℝ≥0∞) (s t : ℕ) : Prop :=
  ∀ A : Cost.MachineProgram,
    saltProb A s t (SaltedEscape D d N) ≤
        κ * attempts N t * witnessDensity + (s : ℝ≥0∞) * t * 2⁻¹ ^ 256 ∧
      saltProb A s t (SaltedBatchBad D d N) ≤
        κ * attempts N t * Guest.Batch.batchε 17 + (s : ℝ≥0∞) * t * 2⁻¹ ^ 256

/-! ## The statement -/

/-- **Soundness for fresh messages**: under `ZeroTestingIdeal`, a claim on the fresh message is
broken with probability at most the awareness and collision advantages plus `κ` times the attempts
times `2^-128 + 17·2^-191`, plus `2·s·t·2^-256`. -/
def FreshMessageSoundness (D : Cost.MachineProgram) : Prop :=
  ∀ (d N s t : ℕ) (κ : ℝ≥0∞), ZeroTestingIdeal D d N κ s t → ∀ A : Cost.MachineProgram,
    saltProb A s t (FreshClaimBroken D d N) ≤
      Adv.aware uniformMessage (outputOn A s t) D d + Adv.collision uniformMessage (outputOn A s t) D d +
        κ * attempts N t * (2⁻¹ ^ 128 + 17 * 2⁻¹ ^ 191) + 2 * (s : ℝ≥0∞) * t * 2⁻¹ ^ 256

end
end Recursion
