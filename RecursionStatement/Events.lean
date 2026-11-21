/-
  RecursionStatement.Events

  The events of the single-proof core at a concrete hash: one definition each, generic in the
  hash's and the permutation's answers.
-/

module

public import LeanVM.Protocol.Compile.Rom.Final
public import LeanVM.Protocol.EndToEnd.Sound.Assemble
public import LeanVM.Protocol.Verifier.Cost
public import LeanVM.Protocol.Extraction.Extractor

/-!
# The events of the single-proof core

With a real hash there is no query log. The adversary outputs, next to its program, public input
and proof, the list `L` of the hash inputs it computed. Extraction reads only that list:
leanVM's extractor `Extraction.extract` on the hash's answers at the listed inputs. Every event
below takes the hash's answers `hash : Bytes → Option Digest` and the permutation's answers
`perm : KeccakState → Option KeccakState` as parameters: at the deployed Keccak they are
`keccakAnswers` and `keccakPermAnswers`, in the random-oracle model the oracle's.

**The verifier is a parameter** (`SeededVerifier`): the leanISA program the proof is about, the
public input in memory words `0` and `1` of the execution an extractor runs, the verifier's
program and its seeding, its public-input phase (its part up to the stacked opening's batching
challenge is `openingFront` at that phase, `SeededVerifier.front`), the doom of a certificate of
the program (of leanVM's `Cert`), and what an extracted execution is to satisfy.
`seededLeanVm prog input` is leanVM's verifier for a public input of one digest, with the doom of
leanVM's certificate `leanVmCert`.

The run the events read is the verifier's run with the hash answering only what the list
explains (`listedTable`): the listed inputs and the verifier's own IV input (`ivInput`), which the
verifier hashes before it reads the proof. Its extracted history (`listedHistory`, leanVM's
`extractedHistory`) holds the words the listed inputs commit to, a column no listed opening reaches
left empty (unlisted), and the challenges the permutation produced; the verifier's doom
certificate reads it, its candidates agreeing with the words on listed columns.

* `Unlisted`: the run accepts under the full answers but not under the listed ones, so it hashes
  an input outside the list: an accepted opening climbs through an unlisted input.
* `Collision`: two distinct listed inputs (the IV input among them) have one digest.
* `IncompleteQueryEscape`: on an accepted run, a group of challenges that opens columns
  (`OpensColumns`) leaves doom at a boundary one of whose committed words the list leaves
  incomplete (`Complete`: every position of the word is read by an opening that climbs through
  listed inputs).
* `WitnessEscape`: on an accepted run, any other group of challenges leaves doom: one that opens
  no column, or one over committed words that are complete.

Doom reads a committed word only on its listed columns. For lists `L ⊆ L'` with no collision
among the inputs of `L'`, a group without openings that leaves doom on the history read on `L` is,
on the history read on `L'`, a group with the same challenges at a reachable boundary, and its
challenges are bad there (`BadChallenges`, `RecursionStatement/BadChallenges.lean`): a history that
reads fewer columns than that boundary is doomed at it and not after them. That set is determined
by the history read on `L'`, for every collision-free `L' ⊇ L`, and fixed before the challenges
relative to such an `L'`; for a fixed function there is no canonical largest one
(`Recursion.escapeInBadChallenges`). A group
that opens columns is different: an honest prover that lists only the columns it opens is doomed
before its query positions and not after them, with nothing wrong with the hash. So an escape at a
column query over an incomplete word is the awareness event `IncompleteQueryEscape`, and every
other escape is `WitnessEscape`, the event a correlation-intractability assumption can bound.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

/-! ## Groups -/

/-- **The group from `h` ends at `h_e`**: `h_e` extends `h` by samples and openings only, and
there the program makes a prover move or accepts. -/
def GroupEnd (P : VerifierProgram Bool) (h h_e : List Ev) : Prop :=
  h <+: h_e ∧ NoBnd h h_e ∧ ∃ p, P.after h_e = some p ∧ Move p

/-! ## Answers -/

/-- The answers of `H` at the listed inputs. -/
def listedAnswers (H : Bytes → Option Digest) (keys : List Bytes) : Bytes → Option Digest :=
  fun x ↦ if x ∈ keys then H x else none

/-- Keccak-256's answers: every input answered. -/
def keccakAnswers : Bytes → Option Digest := fun x ↦ some (keccak256 x)

/-- Keccak-f[1600]'s answers: every state answered. -/
def keccakPermAnswers : KeccakState → Option KeccakState := fun s ↦ some (keccakF1600 s)

/-- The inputs a climb from `node` at position `q` hashes through the answers `H`, until one is
unanswered. -/
def climbInputs (H : Bytes → Option Digest) : Digest → ℕ → List Digest → List Bytes
  | _, _, [] => []
  | node, q, s :: ss => nodeInput node s q ::
      match H (nodeInput node s q) with
      | some p => climbInputs H p (q / 2) ss
      | none => []

/-- The inputs an opening at position `q` hashes through the answers `H`: its leaf, then its
climb. -/
def openingInputs (H : Bytes → Option Digest) (q : ℕ) (o : Opening) : List Bytes :=
  o.leaf.flatMap K.toBytes ::
    match H (o.leaf.flatMap K.toBytes) with
    | some ld => climbInputs H ld q o.path
    | none => []

/-- **The root's accepted openings are listed**: every opening that the answers `H` accept
against the root, at any position, hashes only listed inputs. -/
def RootListed (H : Bytes → Option Digest) (keys : List Bytes) (root : Digest) (ht w : ℕ) :
    Prop :=
  ∀ q o, openOneWithHash (m := Option) H root ht w q o = some true →
    ∀ x ∈ openingInputs H q o, x ∈ keys

/-- **The word under a root is complete** under the answers `H`: every position is read by an
accepted opening. -/
def Complete (H : Bytes → Option Digest) (r : Digest × ℕ × ℕ) : Prop :=
  ∀ p < 2 ^ r.2.1, ∃ o, openOneWithHash (m := Option) H r.1 r.2.1 r.2.2 p o = some true

/-! ## The verifier -/

/-- **The verifier up to the stacked opening's batching challenge**, with `publicPhase` as its
public-input phase: the announced layout and rate, the claims the opening batches, and the batching
challenge. -/
def openingFront (bytecode : List K) (publicPhase : Layout → VerifierProgram (List ColumnClaim)) :
    VerifierProgram ((Layout × ℕ) × List StackClaim × E) := do
  let (layout, logInverseRate) ← readAnnouncedSizes bytecode
  commitStack layout.stackLog logInverseRate
  let bus ← verifyBusBalance computedBytecodeValue layout
  let claims ← tablePhaseClaims layout bus
  let publicClaims ← publicPhase layout
  let claims := claims ++ publicClaims
  let (claims, keccakPoint, keccakSlices) ← keccakPhaseClaims layout claims
  let (ringTarget, ringWeight) ← ringSwitch keccakPoint keccakSlices
  let ρ ← VerifierProgram.sampleChallenge
  return ((layout, logInverseRate),
    ringSwitchClaim layout ringTarget ringWeight :: claims.map (·.stackClaim layout), ρ)

/-- **A seeded verifier of a proof about a leanISA program**: the program, the public input in
memory words `0` and `1` of the execution an extractor runs, the verifier's program and its
seeding, its public-input phase, the doom of a certificate of the program, and what an extracted
execution is to satisfy. -/
structure SeededVerifier where
  /-- The leanISA program the proof is about. -/
  prog : LeanIsaProgram
  /-- The public input in memory words `0` and `1`. -/
  publicInput : PublicInput
  /-- The verifier's program. -/
  program : VerifierProgram Bool
  /-- The verifier's seeding. -/
  seed : Seed
  /-- The verifier's public-input phase. -/
  publicPhase : Layout → VerifierProgram (List ColumnClaim)
  /-- The doom of a certificate of the program. -/
  doom : List Ev → Prop
  /-- What an extracted execution is to satisfy. -/
  valid : Execution prog → Prop
  /-- The test the extractor applies to the run of a stack beyond the public input of memory
  words `0` and `1`. -/
  holds : Execution prog → Bool

/-- **The verifier up to the stacked opening's batching challenge**, with its public-input
phase. -/
abbrev SeededVerifier.front (V : SeededVerifier) :
    VerifierProgram ((Layout × ℕ) × List StackClaim × E) :=
  openingFront (bytecodeWords V.prog) V.publicPhase

variable (prog : LeanIsaProgram) (input : PublicInput)

/-- The verifier's program on the statement. -/
abbrev programOf : VerifierProgram Bool :=
  leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)

/-- The verifier's seeding on the statement. -/
abbrev seedOf : Seed := leanVmSeed (bytecodeWords prog) (publicInputDigest input)

/-- **leanVM's verifier** for a public input of one digest: its program and seeding, the doom of its
certificate `leanVmCert`, and leanVM's valid executions for the public input. -/
abbrev seededLeanVm : SeededVerifier where
  prog := prog
  publicInput := input
  program := programOf prog input
  seed := seedOf prog input
  publicPhase layout := publicInputPhase layout (publicInputDigest input)
  doom := (LeanVM.Protocol.EndToEnd.Sound.leanVmCert prog input).D
  valid := ValidExecution prog input
  holds _ := true

/-! ## The listed run -/

/-- The input the verifier hashes into its IV: the version tag, then the bytecode's words. -/
def ivInput : Bytes := versionTag ++ (bytecodeWords prog).flatMap K.toBytes

/-- **The answers the list explains**: the hash's answers at the IV input and the listed
inputs. -/
def listedTable (hash : Bytes → Option Digest) (L : List Bytes) : Bytes → Option Digest :=
  listedAnswers hash (ivInput prog :: L)

variable (V : SeededVerifier)

/-- **The listed history**: the extracted history of the verifier's run with the hash answering
what the list explains. -/
noncomputable def listedHistory (hash : Bytes → Option Digest)
    (perm : KeccakState → Option KeccakState) (L : List Bytes) (π : Proof) : List Ev :=
  extractedHistory (listedTable V.prog hash L) perm V.seed V.program π

/-- **The listed roots**: the roots, with their shapes, that the verifier's run reads with the
hash answering what the list explains, in the order of their commitments; `[]` if the run does
not end. -/
def listedRoots (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState)
    (L : List Bytes) (π : Proof) : List (Digest × ℕ × ℕ) :=
  match V.seed.run (listedTable V.prog hash L) perm with
  | some seed =>
    match runWithHash (m := Option) (listedTable V.prog hash L) perm V.program
        ⟨⟨seed, []⟩, π.stream, π.openings, []⟩ with
    | some (some (_, s)) => s.roots
    | _ => []
  | none => []

/-- **The committed words at `h` are complete**: the roots of the commitments of `h`, the first
of the listed roots, are complete under the answers the list explains. -/
def CompleteAt (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState)
    (L : List Bytes) (π : Proof) (h : List Ev) : Prop :=
  ∀ r ∈ (listedRoots V hash perm L π).take (commits h).length,
    Complete (listedTable V.prog hash L) r

/-- **A group leaves doom** on the listed history, from the boundary `h` to its end `h_e`. -/
def LeavesDoom (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState)
    (L : List Bytes) (π : Proof) (h h_e : List Ev) : Prop :=
  h_e <+: listedHistory V hash perm L π ∧ Boundary h ∧ GroupEnd V.program h h_e ∧
    V.doom h ∧ ¬ V.doom h_e

/-! ## The events -/

/-- **The run accepts** with the hash's and the permutation's answers. -/
def Accepted (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState)
    (π : Proof) : Prop :=
  Rom.verify hash perm V.seed V.program π = some true

/-- **An unlisted input**: the verifier accepts with the hash's answers, and not with the answers
the list explains: the accepted run hashes an input outside the list and the IV input. -/
def Unlisted (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState)
    (L : List Bytes) (π : Proof) : Prop :=
  Accepted V hash perm π ∧ ¬ Accepted V (listedTable V.prog hash L) perm π

/-- **A collision among the listed inputs**: two distinct ones, the IV input among them, with
one digest. -/
def Collision (hash : Bytes → Option Digest) (L : List Bytes) : Prop :=
  ∃ x ∈ ivInput prog :: L, ∃ y ∈ ivInput prog :: L, x ≠ y ∧ ∃ d, hash x = some d ∧ hash y = some d

/-- **The group from `h` to `h_e` opens columns**: an opening lies between the two. -/
def OpensColumns (h h_e : List Ev) : Prop := ∃ rows, Ev.query rows ∈ h_e.drop h.length

/-- **An escape at a column query over an incomplete word**: the run accepts, and a group of the
listed history that opens columns leaves doom at a boundary one of whose committed words the list
leaves incomplete. -/
def IncompleteQueryEscape (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState)
    (L : List Bytes) (π : Proof) : Prop :=
  Accepted V hash perm π ∧ ∃ h h_e, LeavesDoom V hash perm L π h h_e ∧
    OpensColumns h h_e ∧ ¬ CompleteAt V hash perm L π h

/-- **Any other escape**: the run accepts, and a group of the listed history, its challenges the
ones the permutation produced, leaves doom at a boundary, opening no column or over committed words
that are complete. -/
def WitnessEscape (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState)
    (L : List Bytes) (π : Proof) : Prop :=
  Accepted V hash perm π ∧ ∃ h h_e, LeavesDoom V hash perm L π h h_e ∧
    (OpensColumns h h_e → CompleteAt V hash perm L π h)

end
end Recursion
