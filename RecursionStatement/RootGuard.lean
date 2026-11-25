/-
  RecursionStatement.RootGuard

  leanVM's compiled verifier with its steps recorded, and the statement that every commitment's
  root is absorbed before the challenges that follow it.
-/

module

public import RecursionStatement.Events
public import RecursionStatement.SecondDigest.Seeded

/-!
# Roots before challenges

leanVM's compiled verifier (`Compile.run`, and `Compile.runWithHash` with hash answers) keeps one
duplex sponge over Keccak-f[1600] for the whole proof. `runTrace` is `Compile.run` with its steps
recorded (`Step`): a scalar read, a challenge drawn, a proof of work (its nonce and the value
squeezed after it), a commitment (its two halves and its root), an opening of columns;
`runTraceWithHash` is the hash-parameterized run matching `Compile.runWithHash` in `Option` over
arbitrary hash answers `H` and a permutation `f`. The input of a challenge (`challengeInput steps j`)
is the sponge operations (`SpongeOp`) of the steps before step `j`; `challengeAfter sp ops` is the
challenge the sponge `sp` gives after `ops`.

* `verifierTrace prog input π` is leanVM's 1-public-digest verifier on a statement and a proof,
  from its seeded sponge (`verifierSponge`).
* `secondDigestVerifierTrace H prog iv input π` is the verifier with a second public digest
  (`SecondDigest.programOf₂`) under hash answers `H` and IV `iv`, from `saltedVerifierSponge iv
  input`; `saltedVerifierTrace prog seed input π` specializes it to `Salted.keyedAnswers prog seed`
  and IV `seed`.

**`RootAbsorbedBeforeChallenge`** (for the 1-public-digest verifier) and
**`RootAbsorbedBeforeChallenge₂`** (for the salted verifier with a second public digest): for every
commitment at step `i` and every challenge at step `j > i`, the challenge is the sponge's output on
its input, the root is the one its halves encode, and the two halves are absorbed, one after the
other, in the challenge's input.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

/-! ## The sponge's operations -/

section Trace

variable (f : KeccakState → KeccakState)

/-- An operation of the duplex sponge: a scalar absorbed with its tag, or a squeeze. -/
inductive SpongeOp where
  /-- The scalar `x` absorbed with the tag `tag`. -/
  | absorb (x : E) (tag : ℕ)
  /-- A challenge squeezed. -/
  | squeeze

/-- The sponge after one operation, over the permutation `f`. -/
def SpongeOp.apply (sp : Sponge) : SpongeOp → Sponge
  | .absorb x tag => Id.run (Compile.absorb f sp x tag)
  | .squeeze => (Id.run (Compile.squeeze f sp)).2

/-- The sponge after a sequence of operations. -/
def spongeAfter (sp : Sponge) (ops : List SpongeOp) : Sponge := ops.foldl (SpongeOp.apply f) sp

/-- **The challenge the sponge `sp` gives after the operations `ops`**: the next squeeze. -/
def challengeAfter (sp : Sponge) (ops : List SpongeOp) : E :=
  (Id.run (Compile.squeeze f (spongeAfter f sp ops))).1

/-! ## The run with its steps -/

/-- A step of the verifier's run. -/
inductive Step where
  /-- A scalar read. -/
  | read (x : E)
  /-- A challenge drawn. -/
  | sample (c : E)
  /-- A proof of work: the nonce, and the value squeezed after it. -/
  | grind (nonce work : E)
  /-- A commitment: the two halves read, and the root they encode. -/
  | commit (x0 x1 : E) (root : Digest)
  /-- An opening of the `i`-th commitment's rows at `positions`. -/
  | query (i : ℕ) (positions : List ℕ)

/-- The sponge operations of a step. -/
def Step.ops : Step → List SpongeOp
  | .read x => [.absorb x dsObserve]
  | .sample _ => [.squeeze]
  | .grind nonce _ => [.absorb nonce dsPowNonce, .squeeze]
  | .commit x0 x1 _ => [.absorb x0 dsObserve, .absorb x1 dsObserve]
  | .query _ _ => []

/-- **The input of the challenge at step `j`**: the sponge operations of the steps before it. -/
def challengeInput (steps : List Step) (j : ℕ) : List SpongeOp := (steps.take j).flatMap Step.ops

/-- leanVM's compiled run (`Compile.run`) over the permutation `f`, with its steps. -/
def runTrace {α : Type} : VerifierProgram α → VerifierProgramState →
    Option (α × VerifierProgramState) × List Step
  | .ret a, s => (some (a, s), [])
  | .fail, _ => (none, [])
  | .read k, s => match s.stream with
    | [] => (none, [])
    | x :: xs =>
      let r := runTrace (k x)
        { s with sponge := Id.run (Compile.absorb f s.sponge x dsObserve), stream := xs }
      (r.1, .read x :: r.2)
  | .sample k, s =>
    let q := Id.run (Compile.squeeze f s.sponge)
    let r := runTrace (k q.1) { s with sponge := q.2 }
    (r.1, .sample q.1 :: r.2)
  | .grind bits k, s => match s.stream with
    | [] => (none, [])
    | n :: xs =>
      let q := Id.run (Compile.squeeze f
        (Id.run (Compile.absorb f s.sponge n dsPowNonce)))
      if powOk bits q.1 then
        let r := runTrace k { s with sponge := q.2, stream := xs }
        (r.1, .grind n q.1 :: r.2)
      else (none, [.grind n q.1])
  | .commit height width k, s => match s.stream with
    | x0 :: x1 :: xs =>
      let sp := Id.run (Compile.absorb f
        (Id.run (Compile.absorb f s.sponge x0 dsObserve)) x1 dsObserve)
      match digestFromHalves (x0, x1) with
      | some root =>
        let r := runTrace k
          { s with sponge := sp, stream := xs, roots := s.roots ++ [(root, height, width)] }
        (r.1, .commit x0 x1 root :: r.2)
      | none => (none, [])
    | _ => (none, [])
  | .query i ps k, s => match s.roots[i]?, s.openings with
    | some (root, height, width), phase :: rest =>
      match Id.run (openPhase f root height width ps phase) with
      | some rows =>
        let r := runTrace (k rows) { s with openings := rest }
        (r.1, .query i ps :: r.2)
      | none => (none, [.query i ps])
    | _, _ => (none, [])

/-- leanVM's compiled run with hash answers `H` and permutation `f`
(`Compile.runWithHash` in `Option` at `H` and `fun st ↦ some (f st)`), with its steps recorded. -/
def runTraceWithHash (H : Bytes → Option Digest) {α : Type} :
    VerifierProgram α → VerifierProgramState →
      Option (Option (α × VerifierProgramState)) × List Step
  | .ret a, s => (some (some (a, s)), [])
  | .fail, _ => (some none, [])
  | .read k, s => match s.stream with
    | [] => (some none, [])
    | x :: xs =>
      let r := runTraceWithHash H (k x)
        { s with sponge := Id.run (Compile.absorb f s.sponge x dsObserve), stream := xs }
      (r.1, .read x :: r.2)
  | .sample k, s =>
    let q := Id.run (Compile.squeeze f s.sponge)
    let r := runTraceWithHash H (k q.1) { s with sponge := q.2 }
    (r.1, .sample q.1 :: r.2)
  | .grind bits k, s => match s.stream with
    | [] => (some none, [])
    | n :: xs =>
      let q := Id.run (Compile.squeeze f
        (Id.run (Compile.absorb f s.sponge n dsPowNonce)))
      if powOk bits q.1 then
        let r := runTraceWithHash H k { s with sponge := q.2, stream := xs }
        (r.1, .grind n q.1 :: r.2)
      else (some none, [.grind n q.1])
  | .commit height width k, s => match s.stream with
    | x0 :: x1 :: xs =>
      let sp := Id.run (Compile.absorb f
        (Id.run (Compile.absorb f s.sponge x0 dsObserve)) x1 dsObserve)
      match digestFromHalves (x0, x1) with
      | some root =>
        let r := runTraceWithHash H k
          { s with sponge := sp, stream := xs, roots := s.roots ++ [(root, height, width)] }
        (r.1, .commit x0 x1 root :: r.2)
      | none => (some none, [])
    | _ => (some none, [])
  | .query i ps k, s => match s.roots[i]?, s.openings with
    | some (root, height, width), phase :: rest =>
      match openPhaseWithHash (m := Option) H root height width ps phase with
      | some (some rows) =>
        let r := runTraceWithHash H (k rows) { s with openings := rest }
        (r.1, .query i ps :: r.2)
      | some none => (some none, [.query i ps])
      | none => (none, [.query i ps])
    | _, _ => (some none, [])

end Trace

variable (prog : LeanIsaProgram) (input : PublicInput)

/-- The verifier's sponge at the start: its seed, nothing waiting. -/
def verifierSponge : Sponge :=
  ⟨Id.run (spongeSeedWith keccakF1600 (bytecodeWords prog) (publicInputDigest input)), []⟩

/-- **The verifier's run on a proof, with its steps**: leanVM's verifier program on the statement,
from its seeded sponge, the proof's scalars and openings. -/
def verifierTrace (π : Proof) : Option (Bool × VerifierProgramState) × List Step :=
  runTrace keccakF1600 (programOf prog input) ⟨verifierSponge prog input, π.stream, π.openings, []⟩

/-- **Every commitment's root is absorbed before the challenges that follow it**, in leanVM's
verifier on a statement and a proof. -/
def RootAbsorbedBeforeChallenge : Prop :=
  ∀ (prog : LeanIsaProgram) (input : PublicInput) (π : Proof) {i j : ℕ}, i < j →
    ∀ {x0 x1 : E} {root : Digest} {c : E},
      (verifierTrace prog input π).2[i]? = some (.commit x0 x1 root) →
      (verifierTrace prog input π).2[j]? = some (.sample c) →
      c = challengeAfter keccakF1600 (verifierSponge prog input)
          (challengeInput (verifierTrace prog input π).2 j) ∧
        digestFromHalves (x0, x1) = some root ∧
        [.absorb x0 dsObserve, .absorb x1 dsObserve] <:+:
          challengeInput (verifierTrace prog input π).2 j

/-! ## The salted verifier with a second public digest -/

/-- The sponge at the start of the verifier with a second public digest, given its IV `seed` and a
public input of two digests: Keccak-f[1600] of `seed` and the two digests, nothing waiting. -/
def saltedVerifierSponge (seed : Digest) (input : SecondDigest.PublicInput₂) : Sponge :=
  ⟨keccakF1600 (SecondDigest.seedInput₂ seed (publicInputDigest input.first)
    (publicInputDigest input.second)), []⟩

/-- **The verifier with a second public digest, with its steps**, under arbitrary hash answers `H`
and IV `iv` over Keccak-f[1600]: `SecondDigest.programOf₂` from `saltedVerifierSponge iv input`,
the proof's scalars and openings. -/
def secondDigestVerifierTrace (H : Bytes → Option Digest) (prog : LeanIsaProgram) (iv : Digest)
    (input : SecondDigest.PublicInput₂) (π : Proof) :
    Option (Option (Bool × VerifierProgramState)) × List Step :=
  runTraceWithHash keccakF1600 H (SecondDigest.programOf₂ prog input)
    ⟨saltedVerifierSponge iv input, π.stream, π.openings, []⟩

/-- **The salted verifier's run on a proof, with its steps**: the verifier program with a second
public digest (`SecondDigest.programOf₂`), run under `Salted.keyedAnswers prog seed` and
Keccak-f[1600] from `saltedVerifierSponge seed input`, the proof's scalars and openings. -/
abbrev saltedVerifierTrace (prog : LeanIsaProgram) (seed : Digest)
    (input : SecondDigest.PublicInput₂) (π : Proof) :
    Option (Option (Bool × VerifierProgramState)) × List Step :=
  secondDigestVerifierTrace (Salted.keyedAnswers prog seed) prog seed input π

/-- **Every commitment's root is absorbed before the challenges that follow it**, in the salted
verifier with a second public digest (`SecondDigest.programOf₂`, `Salted.keyedAnswers`,
Keccak-f[1600]) on a statement, a seed and a proof. -/
def RootAbsorbedBeforeChallenge₂ : Prop :=
  ∀ (prog : LeanIsaProgram) (seed : Digest) (input : SecondDigest.PublicInput₂) (π : Proof)
      {i j : ℕ}, i < j →
    ∀ {x0 x1 : E} {root : Digest} {c : E},
      (saltedVerifierTrace prog seed input π).2[i]? = some (.commit x0 x1 root) →
      (saltedVerifierTrace prog seed input π).2[j]? = some (.sample c) →
      c = challengeAfter keccakF1600 (saltedVerifierSponge seed input)
          (challengeInput (saltedVerifierTrace prog seed input π).2 j) ∧
        digestFromHalves (x0, x1) = some root ∧
        [.absorb x0 dsObserve, .absorb x1 dsObserve] <:+:
          challengeInput (saltedVerifierTrace prog seed input π).2 j

end
end Recursion
