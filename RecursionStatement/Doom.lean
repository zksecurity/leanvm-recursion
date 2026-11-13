/-
  RecursionStatement.Doom

  leanVM's doom, computed, and the escape game at it: the parts of the witness-CI game's referee.
-/

module

public import RecursionStatement.Doom.Whir
public import RecursionStatement.Doom.Cert

/-!
# leanVM's doom, computed

`leanVmDoom prog input h` computes leanVM's doom `(leanVmCert prog input).D h`, phase by phase in
the order of the verifier's run (`Doom.doomFrom`): the announced sizes, the stack's root, the bus
phase, the table sumcheck, the public input at the table point, the Keccak reduction, ring
switching and the WHIR levels. It is an ordinary computable definition; it enumerates candidates
and, at the WHIR levels, every interleaved message, so it is executable and not fast. On every
reachable history of the verifier it is leanVM's doom (`Recursion.leanVmDoomDecides`).

`escapeGame prog input hash perm L π` is the escape checker (`escapeCheck`) at `leanVmDoom`: no
collision among the listed inputs, the run accepts, and a group of the listed history leaves doom
from a boundary whose committed words are complete. It is `true` exactly when there is no
collision among the listed inputs and `CompleteEscape` holds (`Recursion.escapeGameDecides`).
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

end
end Recursion
