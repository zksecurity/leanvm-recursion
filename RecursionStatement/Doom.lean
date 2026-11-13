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
switching and the WHIR levels. The codewords it reads are found by list decoding: the stack's
candidates by leanVM's decoder (`candList`, through `decodeStacks`), and the lists of the WHIR
levels by the same lane decoder on the levels' `K`-lanes (`violB`, `oodSepC`, through
`decodeMsgs`). On every reachable history of the verifier it is leanVM's doom
(`Recursion.leanVmDoomDecides`).

`escapeGame prog input hash perm L π` is the escape checker (`escapeCheck`) at `leanVmDoom`: no
collision among the listed inputs, the run accepts, and the group from a boundary of the listed
history to its end leaves doom, opening no column or over committed words that are complete. It is `true` exactly when there is no
collision among the listed inputs and `WitnessEscape` holds (`Recursion.escapeGameDecides`).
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
