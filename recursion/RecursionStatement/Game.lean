/-
  RecursionStatement.Game

  The escape game, closed: an executable doom predicate for leanVM's certificate, and the escape
  checker at it.
-/

module

public import RecursionStatement.Doom.Whir
public import RecursionStatement.Doom.Cert

/-!
# The escape game

`leanVmDoom prog input h` computes leanVM's doom `(leanVmCert prog input).D h`, phase by phase in
the order of the verifier's run (`Doom.doomFrom`): the announced sizes, the stack's root, the bus
phase, the table sumcheck, the public input at the table point, the Keccak reduction, ring
switching and the WHIR levels. It is an ordinary computable definition; it enumerates candidates
and, at the WHIR levels, every interleaved message, so it is executable and not fast.

`escapeGame prog input hash perm L π` is the escape checker (`escapeCheck`) at `leanVmDoom`: no
collision among the listed inputs, the run accepts, and a group of the listed history leaves doom
from a boundary whose committed words are complete. The game takes the answers as parameters; at
Keccak (`hash` the Keccak-256 answers, `perm` Keccak-f[1600]) its event is the tree theorem's
`CompleteEscape`.

**`LeanVmDoomDecides`**: on every reachable history of the verifier, `leanVmDoom` is leanVM's
doom. The game reads the doom only on prefixes of the listed history, which with no collision among
the listed inputs is a run (the domain of agreement; with a collision the game answers `false`).

**`EscapeGameDecides`**: `escapeGame` is `true` exactly when there is no collision among the listed
inputs and `CompleteEscape` holds.

Proved: `Recursion.leanVmDoomDecides_holds`, `Recursion.escapeGameDecides_holds`
(`Recursion/Game.lean`).
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

/-- **leanVM's doom, computed.** -/
def leanVmDoom (prog : LeanIsaProgram) (input : PublicInput) (h : List Ev) : Bool :=
  Doom.doomFrom prog input (fun s ρ ↦ Doom.keccakPartB prog s ρ (Doom.stackedPartB prog s ρ)) h

/-- **The escape game**: the escape checker at `leanVmDoom`. -/
def escapeGame (prog : LeanIsaProgram) (input : PublicInput) (hash : Bytes → Option Digest)
    (perm : KeccakState → Option KeccakState) (L : List Bytes) (π : Proof) : Bool :=
  escapeCheck prog input (leanVmDoom prog input) hash perm L π

/-- **The computed doom is leanVM's** on every reachable history. -/
def LeanVmDoomDecides : Prop :=
  ∀ (prog : LeanIsaProgram) (input : PublicInput) (h : List Ev),
    (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)).Reachable h →
      (leanVmDoom prog input h = true ↔ (LeanVM.Protocol.EndToEnd.Sound.leanVmCert prog input).D h)

/-- **The escape game decides the escape over complete words.** -/
def EscapeGameDecides : Prop :=
  ∀ (prog : LeanIsaProgram) (input : PublicInput) (hash : Bytes → Option Digest)
    (perm : KeccakState → Option KeccakState) (L : List Bytes) (π : Proof),
    escapeGame prog input hash perm L π = true ↔
      ¬ Collision prog hash L ∧ CompleteEscape prog input hash perm L π

end
end Recursion
