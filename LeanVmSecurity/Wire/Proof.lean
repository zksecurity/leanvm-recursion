/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Commit.FullWidth
public import LeanVmSecurity.Wire.Transport
public import LeanVmSecurity.Wire.Readers

/-! Production proof bodies transmit only prover messages and pruned authentication batches.
Verifier challenges and query positions are reconstructed from the statement-seeded duplex. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

@[expose] public section
namespace LeanVmSecurity.Wire
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Compiled
open Interaction Interaction.Oracle Interaction.Oracle.Security StateRestoration

section

/-- The production scalar codec for the compiled protocol's challenge-erased prover messages. -/
def proofMessages {prog : Semantics.Program} {M p : ℕ}
    (setup : SetupData prog M p) := messageCodec setup.presentation (readers setup)

/-- A production proof body, with no prover-supplied verifier challenges or query indices. -/
structure ProofBody {prog : Semantics.Program} {M p : ℕ}
    (setup : SetupData prog M p) where
  /-- Ordered public messages, including the checked setup and PCS roots. -/
  messages : Messages PUnit (StandardBcs.compiledCoin Commit.Digest setup.presentation.coin)
  /-- Bincode can represent the scalar stream length. -/
  streamFits : ((proofMessages setup).write messages).length < 2 ^ 64
  /-- Production pruned Merkle opening phases. -/
  merkle : BoundedList Batch

/-- Canonical fixed-integer bincode serialization of a typed production proof body. -/
def serialize {prog : Semantics.Program} {M p : ℕ}
    {setup : SetupData prog M p} (proof : ProofBody setup) : ProofBytes :=
  Transport.serialize ⟨⟨(proofMessages setup).write proof.messages, proof.streamFits⟩, proof.merkle⟩

/-- Parse all scalar messages for the announced setup, rejecting unread scalars and bytes. -/
def parse {prog : Semantics.Program} {M p : ℕ}
    (setup : SetupData prog M p) (input : ProofBytes) : Option (ProofBody setup) :=
  (parseTransport input).bind fun wire =>
    ((proofMessages setup).read wire.stream.val).bind fun (messages, rest) =>
      if rest.isEmpty then
        if bound : ((proofMessages setup).write messages).length < 2 ^ 64 then
          some ⟨messages, bound, wire.merkle⟩
        else none
      else none

/-- Every canonical production body is recovered exactly, with no serialized verifier challenges. -/
theorem parse_serialize {prog : Semantics.Program} {M p : ℕ}
    {setup : SetupData prog M p} (proof : ProofBody setup) :
    parse setup (serialize proof) = some proof := by
  have messages := (proofMessages setup).read_write proof.messages []
  simp only [List.append_nil] at messages
  simp only [parse, serialize, parseTransport_serialize, Option.bind_some, messages,
    List.isEmpty_nil, ite_true, proof.streamFits, dite_true]

/-- Rebuild the full compiled path from the canonical sender data and actual duplex draws. -/
def executionPath {prog : Semantics.Program} {M p : ℕ}
    (setup : SetupData prog M p) (bytecode : ByteArray) (input : Semantics.PublicInput) (proof : ProofBody setup) :=
  WireObserver.execute _ setup.presentation.observer (initialState bytecode input) proof.messages

/-- Attach exactly the WHIR query positions sampled by the reconstructed path, keeping the
deployed short initial rows. -/
def deployed {prog : Semantics.Program} {M p : ℕ}
    (setup : SetupData prog M p) (bytecode : ByteArray) (input : Semantics.PublicInput) (proof : ProofBody setup) :
    StandardBcs.FSProof PUnit Commit.Digest Openings (fun _ => setup.presentation.coin) :=
  let path := executionPath setup bytecode input proof
  let parts := Compose.splitPath (Compose.outerProtocol prog setup.layout p) (Whir.opening E setup.schedule) (setup.presentation.openedPath Commit.hash path []).2
  let queries := whirQueries setup.schedule parts.2
  ⟨PUnit.unit, path, proof.merkle.val.zipIdx.map
    (fun (batch, index) => (⟨queries[index]?.getD [], batch.pruned⟩ : OpeningBatch))⟩

/-- Restore the initial commitment's rows to full width; later commitments are unchanged. -/
def fullWidthOpenings (rowWords leafWords : ℕ) : Openings → Openings
  | [] => []
  | batch :: rest => ⟨batch.queries, batch.batch.fullWidth rowWords leafWords⟩ :: rest

/-- The typed compiled proof: the deployed openings with full-width initial rows. -/
def compiled {prog : Semantics.Program} {M p : ℕ}
    (setup : SetupData prog M p) (bytecode : ByteArray) (input : Semantics.PublicInput) (proof : ProofBody setup) :
    StandardBcs.FSProof PUnit Commit.Digest Openings (fun _ => setup.presentation.coin) :=
  let transport := deployed setup bytecode input proof
  ⟨PUnit.unit, transport.2.1,
    fullWidthOpenings setup.initialRowWords (2 ^ setup.schedule.lanes) transport.2.2⟩

end
end LeanVmSecurity.Wire
