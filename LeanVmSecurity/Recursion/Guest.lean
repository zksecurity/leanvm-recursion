/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Batch
public import LeanVmSecurity.Recursion.ChildProof
public import LeanVmSecurity.Signatures.Verify

/-! A single explicit guest-correctness hypothesis. Decoding is a fixed total function of the
extracted stack, not an existential choice of accepting children or batching messages. -/

set_option Elab.async false
set_option autoImplicit false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

@[expose] public section
namespace LeanVmSecurity.Recursion

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security


/-- A raw signature and exactly the claim it is asserted to justify. -/
structure RawSignature where
  /-- Public key and message; an XMSS index remains in the signature bytes. -/
  claim : SignatureClaim
  /-- The raw signature encoding consumed by the guest. -/
  bytes : ByteArray

/-- A child record read from the execution, including the exact emitted value it used. -/
structure Child (setup : Setup) where
  /-- The child's complete published statement. -/
  statement : Statement setup
  /-- Its proof as consumed: transcript, every query occurrence and the auxiliary bytecode value. -/
  proof : OccurrenceProof setup
  /-- The evaluation claim returned by checking that proof. -/
  emitted : Claim setup

/-- Coverage slots and occurrence assignments, separately for each signature scheme. -/
structure CoverageTable where
  /-- Duplicate or omitted claims after the parent's published prefix. -/
  extras : List SignatureClaim
  /-- One slot number per supporting occurrence, in support-list order. -/
  assignment : List ℕ

/-- Every support occurrence occupies one matching, distinct slot and every slot is filled. -/
def CoverageTable.Valid (table : CoverageTable) (published support : List SignatureClaim) : Prop :=
  table.assignment.length = support.length ∧
    table.assignment.Pairwise (fun a b => a ≠ b) ∧
    (∀ i, i < support.length → ∃ slot,
      table.assignment[i]? = some slot ∧
      (published ++ table.extras)[slot]? = support[i]?) ∧
    (∀ slot, slot < (published ++ table.extras).length → slot ∈ table.assignment)

/-- All aggregation data decoded from one stack, including explicit batching protocol moves. -/
structure GuestData (setup : Setup) where
  /-- The statement this execution publishes, as it holds it in memory. -/
  statement : PublishedStatement setup
  /-- Ordered child statements, proofs, and the emitted claims used by this execution. -/
  children : List (Child setup)
  /-- Every raw leanXMSS signature checked here, including omitted claims. -/
  xmss : List RawSignature
  /-- Every raw leanSPHINCS signature checked here, including omitted claims. -/
  sphincs : List RawSignature
  /-- The leanXMSS occurrence/slot table. -/
  xmssCoverage : CoverageTable
  /-- The leanSPHINCS occurrence/slot table. -/
  sphincsCoverage : CoverageTable
  /-- The explicit batching transcript; unused for a node without children. -/
  batch : (Batch.protocol setup).tree.ExecutionPath
  /-- A direct DA claim, if this execution checks a blob matrix. -/
  directDa : Option DaClaim

/-- Fixed memory decoding and the direct DA predicate for the aggregation guest. -/
structure GuestInterface (setup : Setup) where
  /-- Total decoding of child records, signatures, coverage and sumcheck messages from the stack. -/
  read : Stack setup.program → GuestData setup
  /-- The direct DA check exposed by the guest; DA soundness is a separate statement. -/
  DaChecked : Stack setup.program → DaClaim → Prop

/-- Actual leanMultisig XMSS verification, including its raw signature's leaf index. -/
def GuestInterface.XmssValid {setup : Setup} (_guest : GuestInterface setup)
    (claim : SignatureClaim) (bytes : ByteArray) : Prop :=
  Signatures.verifyXmss claim.publicKey claim.message bytes = true

/-- Actual leanMultisig production SPHINCS verification on its raw signature bytes. -/
def GuestInterface.SphincsValid {setup : Setup} (_guest : GuestInterface setup)
    (claim : SignatureClaim) (bytes : ByteArray) : Prop :=
  Signatures.verifySphincs claim.publicKey claim.message bytes = true

/-- Exact batching input order, retaining each child's statement and both of its claims. -/
def GuestData.batchInputs {setup : Setup} (data : GuestData setup) : List (Batch.Input setup) :=
  data.children.map fun child => ⟨child.statement, child.emitted⟩

/-- All leanXMSS supporting occurrences: raw signatures first, then the ordered child lists. -/
def GuestData.xmssSupport {setup : Setup} (data : GuestData setup) : List SignatureClaim :=
  data.xmss.map RawSignature.claim ++ data.children.flatMap (fun child => child.statement.xmss)

/-- All leanSPHINCS supporting occurrences, with the same occurrence convention. -/
def GuestData.sphincsSupport {setup : Setup} (data : GuestData setup) : List SignatureClaim :=
  data.sphincs.map RawSignature.claim ++ data.children.flatMap (fun child => child.statement.sphincs)

/-- Conditions exposed by a correct aggregation execution about the statement it decodes,
without asserting deferred-claim truth. -/
def GuestChecks {setup : Setup} (guest : GuestInterface setup) (stack : Stack setup.program) : Prop :=
  let data := guest.read stack
  (∀ child ∈ data.children, child.statement.iv = data.statement.iv ∧
      child.proof.Authenticated ∧ (child.proof.Represented →
        verifyDeferred setup child.statement child.proof.pruned = some child.emitted)) ∧
    (∀ signature ∈ data.xmss, guest.XmssValid signature.claim signature.bytes) ∧
    (∀ signature ∈ data.sphincs, guest.SphincsValid signature.claim signature.bytes) ∧
    data.xmssCoverage.Valid data.statement.xmss data.xmssSupport ∧
    data.sphincsCoverage.Valid data.statement.sphincs data.sphincsSupport ∧
    (if data.children.isEmpty then data.statement.carried.point = fun _ => 0
     else CorrelationIntractable.verify (Batch.coin setup) (Batch.challengeTable setup)
       Batch.accepts ⟨data.batchInputs, data.batch⟩ ∧
       data.statement.carried = Batch.outputClaim data.batchInputs data.batch) ∧
    (∀ claim, data.directDa = some claim → guest.DaChecked stack claim) ∧
    (data.statement.da ≠ daDigest .none →
      (∃ claim, data.directDa = some claim ∧ daDigest (.some claim) = data.statement.da) ∨
      ∃ child ∈ data.children, daDigest child.statement.da = data.statement.da)

/-- Guest correctness for the fixed program: every represented valid execution publishes the
statement it decodes at its public input and satisfies its checks. The hypothesis assumes neither
true deferred claims, full child verification, recursive extraction, nor a depth bound. -/
def GuestCorrect {setup : Setup} (guest : GuestInterface setup) : Prop :=
  ∀ (input : PublicInput) (stack : Stack setup.program) (trace : Trace setup.program),
    ValidExecution setup.program input trace →
    Arithmetization.AssignmentRepresents stack.execution trace →
      (guest.read stack).statement.publicInput = input ∧ GuestChecks guest stack

/-- The recursive statement includes the fresh verification debt as well as its public statement. -/
structure NodeStatement (setup : Setup) where
  /-- The published claim payload and its separately absorbed setup announcement. -/
  «public» : Statement setup
  /-- A proof-local debt, not an additional public-input field. -/
  emitted : Claim setup

/-- A physical stack plus an explicit debt-stop bit for the generic recursion adapter. -/
structure Witness (setup : Setup) where
  /-- The checked production announcement selected by compiled extraction. -/
  announcement : Compiled.CheckedAnnouncement setup.program
  /-- The exact extracted physical stack, at this announcement's dimension. -/
  stack : Whir.Table K (Instance.stackVars setup.program announcement.val.layout)
  /-- True only for an unresolved false emitted claim, where no execution can be promised. -/
  debt : Bool

/-- The node configuration carried by this extracted stack. -/
def Witness.node {setup : Setup} (witness : Witness setup) := setup.node witness.announcement

/-- Interpret the physical stack using its own announced placement. -/
def Witness.interpret {setup : Setup} (witness : Witness setup) : Stack setup.program :=
  witness.node.base.stack.interpret witness.stack

/-- The guest's actual child records projected to ArkLib's statement/proof interface. -/
def childPairs {setup : Setup} (data : GuestData setup) : List (NodeStatement setup × Proof setup) :=
  data.children.map fun child => (⟨child.statement, child.emitted⟩, child.proof.pruned)

/-- One-level extraction relation, with false emitted claims represented by explicit debt leaves.
At a live node the same physical stack is valid, decodes the node's statement and passes the
guest checks. Only verification pins the program IV. -/
def argument (setup : Setup) (guest : GuestInterface setup) :
    Interaction.Oracle.Security.Recursion.RecursiveRelation
      (NodeStatement setup) (Proof setup) (Witness setup) where
  verify statement proof := statement.public.iv = Transcript.programIV setup.bytecode ∧
    verifyDeferred setup statement.public proof = some statement.emitted
  localCheck statement witness :=
    statement.public.announcement = witness.announcement.val ∧
    if witness.debt then ¬ statement.emitted.True else
      (Compose.inputState (witness.node.params statement.public.publicInput)).holds witness.stack ∧
        (guest.read witness.interpret).statement = statement.public.published ∧
        GuestChecks guest witness.interpret
  children witness :=
    if witness.debt then [] else childPairs (guest.read witness.interpret)

/-- The relation obtained after all emitted debts have been discharged: valid guest execution
with every child passing full verification, using its exact emitted hint. -/
def fullArgument (setup : Setup) (guest : GuestInterface setup) :
    Interaction.Oracle.Security.Recursion.RecursiveRelation
      (NodeStatement setup) (Proof setup) (Witness setup) where
  verify statement proof := statement.public.iv = Transcript.programIV setup.bytecode ∧
    verifyDeferred setup statement.public proof = some statement.emitted ∧
      statement.emitted.True ∧ statement.public.carried.True
  localCheck statement witness := statement.public.announcement = witness.announcement.val ∧
    statement.emitted.True ∧ statement.public.carried.True ∧
    witness.debt = false ∧
    (Compose.inputState (witness.node.params statement.public.publicInput)).holds witness.stack ∧
    (guest.read witness.interpret).statement = statement.public.published ∧
    GuestChecks guest witness.interpret
  children witness := childPairs (guest.read witness.interpret)

end LeanVmSecurity.Recursion
