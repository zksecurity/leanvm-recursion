/-
  Recursion.Doom

  The computed doom is leanVM's.
-/

module

public import RecursionStatement.Doom
public import Recursion.Doom.Whir
public import Recursion.Doom.Cert
public import Recursion.Core
public import RecursionStatement.Events
public import LeanVM.Protocol.Extraction.Merkle
public import Recursion.Escape

/-!
# The computed doom is leanVM's

At Keccak's segments (`deployedSegments`), the stacked opening is decided from a source listing the
candidates (`Doom.stackedDecides`), hence the Keccak reduction and what follows it
(`Doom.keccakDecides`), hence leanVM's doom on every run (`Doom.doomFrom_iff`;
`Doom.leanVmWith_whirTail_iff` for the doom with a listing source and the WHIR opening as the tail).
The computed candidates `stackCands` list them (`Doom.listsStacks_stackCands`), so `leanVmDoom`, the
doom at Keccak's segments, is leanVM's doom on reachable histories (`leanVmDoomDecides`).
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

end
end Recursion
