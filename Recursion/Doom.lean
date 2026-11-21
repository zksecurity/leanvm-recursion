/-
  Recursion.Doom

  The computed doom is leanVM's, and the escape game decides `WitnessEscape`.
-/

module

public import RecursionStatement.Doom
public import Recursion.Doom.Game
public import Recursion.Doom.Whir

/-!
# The escape game

At Keccak's segments (`deployedSegments`), the stacked opening is decided from a source listing the
candidates (`Doom.stackedDecides`), hence the Keccak reduction and what follows it
(`Doom.keccakDecides`), hence leanVM's doom on every run (`Doom.doomFrom_iff`;
`Doom.leanVmWith_whirTail_iff` for the doom with a listing source and the WHIR opening as the tail)
and the escape game (`Doom.escapeGameWith_iff`). The computed candidates `stackCands` list them
(`Doom.listsStacks_stackCands`), so `leanVmDoom`, the doom at Keccak's segments, is leanVM's doom on
reachable histories (`leanVmDoomDecides`).
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

/-- **The doom with a listing source and the WHIR opening as the tail is leanVM's.** -/
theorem Doom.leanVmWith_whirTail_iff (prog : LeanIsaProgram) (input : PublicInput)
    {cands : Doom.CandSource prog} (hc : Doom.ListsStacks prog cands) {h : List Ev}
    (hr : (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)).Reachable h) :
    Doom.leanVmWith deployedSegments prog input cands (Doom.whirTail prog) h = true ↔
      (LeanVM.Protocol.EndToEnd.Sound.leanVmCert prog input).D h :=
  Doom.doomFrom_iff hc (Doom.keccakDecides hc (Doom.stackedDecides hc)) hr

/-- **The computed doom is leanVM's.** -/
theorem leanVmDoomDecides (prog : LeanIsaProgram) (input : PublicInput) (h : List Ev)
    (hr : (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)).Reachable h) :
    leanVmDoom prog input h = true ↔ (LeanVM.Protocol.EndToEnd.Sound.leanVmCert prog input).D h :=
  Doom.leanVmWith_whirTail_iff prog input (Doom.listsStacks_stackCands prog) hr

/-- **The escape game decides `WitnessEscape`.** -/
theorem escapeGameDecides (prog : LeanIsaProgram) (input : PublicInput)
    (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState) (L : List Bytes)
    (π : Proof) :
    escapeGame prog input hash perm L π = true ↔
      ¬ Collision prog hash L ∧ WitnessEscape (seededLeanVm prog input) hash perm L π :=
  Doom.escapeGameWith_iff prog input (Doom.listsStacks_stackCands prog)
    (Doom.keccakDecides (Doom.listsStacks_stackCands prog)
      (Doom.stackedDecides (Doom.listsStacks_stackCands prog))) hash perm L π

end
end Recursion
