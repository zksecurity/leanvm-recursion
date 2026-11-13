/-
  Recursion.Doom

  The computed doom is leanVM's, and the escape game decides the escape over complete words.
-/

module

public import RecursionStatement.Doom
public import Recursion.Doom.Game
public import Recursion.Doom.Whir

/-!
# The escape game

The stacked opening is decided (`Doom.stackedDecides`), hence the Keccak reduction and what follows
it (`Doom.keccakDecides`), hence leanVM's doom on every run (`Doom.doomFrom_iff`) and the escape
game (`Doom.escapeGameWith_iff`).
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

/-- **The computed doom is leanVM's.** -/
theorem leanVmDoomDecides (prog : LeanIsaProgram) (input : PublicInput) (h : List Ev)
    (hr : (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)).Reachable h) :
    leanVmDoom prog input h = true ↔ (LeanVM.Protocol.EndToEnd.Sound.leanVmCert prog input).D h :=
  Doom.doomFrom_iff (Doom.keccakDecides (Doom.stackedDecides prog)) hr

/-- **The escape game decides the escape over complete words.** -/
theorem escapeGameDecides (prog : LeanIsaProgram) (input : PublicInput)
    (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState) (L : List Bytes)
    (π : Proof) :
    escapeGame prog input hash perm L π = true ↔
      ¬ Collision prog hash L ∧ CompleteEscape prog input hash perm L π :=
  Doom.escapeGameWith_iff prog input (Doom.keccakDecides (Doom.stackedDecides prog)) hash perm L π

end
end Recursion
