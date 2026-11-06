/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.Protocol

/-! Statement-seeded overwrite-duplex challenges for the compiled typed protocol. Unlike a
scalar-only observer, a grouped bus, OOD or query move records every squeeze it consumes. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

@[expose] public section
namespace LeanVmSecurity.Compiled

open LeanVmSecurity.Field
open Interaction Interaction.Oracle Interaction.Oracle.Security
open StateRestoration

noncomputable section

/-- Typed wire observations with a concrete multi-squeeze decoder at each verifier move. -/
@[reducible] def WireObserver : {protocol : Protocol} → PublicCoin protocol → Type :=
  PublicCoin.rec (motive := fun _ _ => Type) PUnit
    (fun {Moves} _ _ _ next => (Moves → List Transcript.Event) × ((move : Moves) → next move))
    (fun {Messages} _ _ _ _ next => (Messages → List Transcript.Event) × next)
    (fun {Challenge} _ _ _ next => Draw Challenge × next)

/-- Encoding of a challenge-erased prefix includes every earlier challenge's full squeeze block. -/
def WireObserver.encodeFrom : {protocol : Protocol} → (coin : PublicCoin protocol) →
    WireObserver coin → Prefix PUnit coin → List Transcript.Event
  | _, .done, _, pre => nomatch pre
  | _, @PublicCoin.sender _ _ _ next, observer, pre =>
      observer.1 pre.1 ++ encodeFrom (next pre.1) (observer.2 pre.1) pre.2
  | _, @PublicCoin.oracle _ _ _ _ next, observer, pre => observer.1 pre.1 ++ encodeFrom next observer.2 pre.2
  | _, @PublicCoin.challenge _ _ _ next, observer, pre =>
      match pre with
      | .inl _ => []
      | .inr (_, pre) => List.replicate observer.1.width .squeeze ++ encodeFrom next observer.2 pre

/-- Statement and uncompressed events form the pre-permutation key encoding. -/
def WireObserver.encode {Statement : Type} {protocol : Statement → Protocol}
    {coin : (statement : Statement) → PublicCoin (protocol statement)}
    (observer : (statement : Statement) → WireObserver (coin statement))
    (key : Key Statement PUnit coin) : Statement × List Transcript.Event :=
  (key.1, WireObserver.encodeFrom (coin key.1) (observer key.1) key.2)

/-- Decode the typed challenge at the selected prefix from its replayed duplex state. -/
def WireObserver.decode : {protocol : Protocol} → (coin : PublicCoin protocol) →
    WireObserver coin → (pre : Prefix PUnit coin) → Transcript.State → pre.Challenge
  | _, .done, _, pre, _ => nomatch pre
  | _, @PublicCoin.sender _ _ _ next, observer, pre, state => decode (next pre.1) (observer.2 pre.1) pre.2 state
  | _, @PublicCoin.oracle _ _ _ _ next, observer, pre, state => decode next observer.2 pre.2 state
  | _, @PublicCoin.challenge _ _ _ next, observer, pre, state =>
      match pre with
      | .inl _ => (observer.1.run state).1
      | .inr (_, pre) => decode next observer.2 pre state

/-- Every compiled move is observed once; only Merkle roots, never authentication hints, are absorbed. -/
def Presentation.observer : {original : Protocol} → (presentation : Presentation original) →
    WireObserver (StandardBcs.compiledCoin Commit.Digest presentation.coin)
  | _, .done => PUnit.unit
  | _, @Presentation.sender _ _ _ encode next => ⟨encode, fun move => (next move).observer⟩
  | _, @Presentation.reveal _ _ _ _ encode next => ⟨encode, fun _ => next.observer⟩
  | _, @Presentation.merkle _ _ _ _ _ next => ⟨Transcript.digestEvents, fun _ => next.observer⟩
  | _, .grind _ next => ⟨Transcript.grindEvents, fun _ => next.observer⟩
  | _, @Presentation.challenge _ _ _ _ _ _ _ draw next => ⟨draw, next.observer⟩

/-- Public input bytes are the four polynomial-basis words in little-endian order. -/
def publicInputDigest (input : Semantics.PublicInput) : Commit.Digest :=
  Vector.ofFn fun i =>
    let word := input.lanes ⟨i.val / 8, (Nat.div_lt_iff_lt_mul (by decide)).mpr i.isLt⟩
    (Commit.wordBytes word)[i.val % 8]?.getD 0

/-- Fixed statement seeding uses the versioned program IV and the exact public-input digest. -/
def initialState (bytecode : ByteArray) (input : Semantics.PublicInput) : Transcript.State :=
  Transcript.seed bytecode (publicInputDigest input)

/-- The concrete deterministic challenge table on every compiled challenge-erased key. -/
def challengeTable {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (bytecode : ByteArray) :
    Table PUnit PUnit (fun _ => StandardBcs.compiledCoin Commit.Digest (coin params)) := fun key =>
  let observer := (presentation params).observer
  WireObserver.decode _ observer key.2
    (Transcript.replay (initialState bytecode input) (WireObserver.encode (fun _ => observer) key).2)

/-- Check every inserted grinding move at its actual prefix state. Its discarded squeeze
advances the transcript but contributes no verifier challenge rank. -/
def Presentation.grindingChecks : {original : Protocol} → (presentation : Presentation original) →
    (StandardBcs.compile Commit.Digest presentation.coin).tree.ExecutionPath → Transcript.State → Prop
  | _, .done, _, _ => True
  | _, @Presentation.sender _ _ _ encode next, path, state =>
      (next path.1).grindingChecks path.2 (Transcript.replay state (encode path.1))
  | _, @Presentation.reveal _ _ _ _ encode next, path, state =>
      next.grindingChecks path.2 (Transcript.replay state (encode path.1))
  | _, @Presentation.merkle _ _ _ _ _ next, path, state =>
      next.grindingChecks path.2 (Transcript.replay state (Transcript.digestEvents path.1))
  | _, .grind bits next, path, state =>
      (Transcript.grindCheck state bits path.1).1 = true ∧
        next.grindingChecks path.2 (Transcript.grindCheck state bits path.1).2
  | _, @Presentation.challenge _ _ _ _ _ _ _ draw next, path, state => next.grindingChecks path.2 (draw.run state).2

/-- Compiled acceptance checks the opening-based IOP predicate and every grinding nonce. -/
def accept {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (bytecode : ByteArray) (proof : Proof params) : Prop :=
  openingAccept params proof ∧
    (presentation params).grindingChecks proof.2.1 (initialState bytecode input)

/-- Actual replay derives the challenges in their typed blocks and consumes all their squeezes. -/
def WireObserver.execute : {protocol : Protocol} → (coin : PublicCoin protocol) →
    WireObserver coin → Transcript.State → Messages PUnit coin → protocol.tree.ExecutionPath
  | _, .done, _, _, _ => PUnit.unit
  | _, @PublicCoin.sender _ _ _ next, observer, state, messages =>
      ⟨messages.1, execute (next messages.1) (observer.2 messages.1)
        (Transcript.replay state (observer.1 messages.1)) messages.2⟩
  | _, @PublicCoin.oracle _ _ _ _ next, observer, state, messages =>
      ⟨messages.1, execute next observer.2
        (Transcript.replay state (observer.1 messages.1)) messages.2⟩
  | _, @PublicCoin.challenge _ _ _ next, observer, state, messages =>
      let result := observer.1.run state
      ⟨result.1, execute next observer.2 result.2 messages.2⟩

/-- Compiled duplex replay is consistent with the same deterministic table used by verification. -/
theorem duplex_consistent {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (bytecode : ByteArray)
    (messages : Messages PUnit (StandardBcs.compiledCoin Commit.Digest (coin params))) :
    CorrelationIntractable.Consistent (StandardBcs.compiledCoin Commit.Digest (coin params))
      (Table.fibre (challengeTable params bytecode) PUnit.unit)
      (WireObserver.execute _ (presentation params).observer
        (initialState bytecode input) messages) := by
  sorry

/-- Prefix-free message encodings and nonempty challenge blocks make erased keys recoverable. -/
def WireObserver.Framed : {protocol : Protocol} → (coin : PublicCoin protocol) →
    WireObserver coin → Prop
  | _, .done, _ => True
  | _, @PublicCoin.sender _ _ _ next, observer => HashChain.PrefixFree observer.1 ∧
      ∀ move, Framed (next move) (observer.2 move)
  | _, @PublicCoin.oracle _ _ _ _ next, observer => HashChain.PrefixFree observer.1 ∧ Framed next observer.2
  | _, @PublicCoin.challenge _ _ _ next, observer => 0 < observer.1.width ∧ Framed next observer.2

/-- Every encoded level asks at least one Merkle column query. -/
def positiveQueries : {n : ℕ} → Whir.Schedule K n → Prop
  | _, .last _ _ _ queries => 0 < queries
  | _, .more _ _ queries rest => 0 < queries ∧ positiveQueries rest

/-- Valid encoding dimensions and positive query counts give nonempty squeeze blocks and
prefix-free move encodings for the concrete compiled observer. -/
theorem observer_framed {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (queries : positiveQueries params.schedule) :
    WireObserver.Framed (StandardBcs.compiledCoin Commit.Digest (coin params))
      (presentation params).observer := by
  sorry

/-- Framing establishes injectivity before permutation, without any claim of hash injectivity. -/
theorem WireObserver.encode_injective {Statement : Type} {protocol : Statement → Protocol}
    {coin : (statement : Statement) → PublicCoin (protocol statement)}
    (observer : (statement : Statement) → WireObserver (coin statement))
    (framed : ∀ statement, Framed (coin statement) (observer statement)) :
    Function.Injective (WireObserver.encode observer) := by
  sorry

end
end LeanVmSecurity.Compiled
