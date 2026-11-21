/-
  RecursionStatement.Doom

  leanVM's doom, computed with Keccak's two segments as a parameter.
-/

module

public import RecursionStatement.Doom.Whir
public import RecursionStatement.Doom.Cert

/-!
# leanVM's doom, computed

`doomAt σ prog input h` computes leanVM's doom with Keccak's two twelve-round segments as a
parameter `σ : Segments`: every read of a segment's endpoint on a candidate's row is taken from `σ`
(`RecursionStatement/Doom/Segments`). It runs phase by phase in the order of the verifier's run
(`Doom.doomFrom`): the announced sizes, the stack's root, the bus phase, the table sumcheck, the
public input at the table point, the Keccak reduction, ring switching and the WHIR levels; the
stack's root, the bus phase, the table sumcheck, the public input and the Keccak reduction up to
the read of `committed` read the segments. `Doom.leanVmWith σ cands tail` is the same computation
with the stack's candidates from a source `cands` and the doom `tail` after the stacked opening's
batching challenge; `doomAt σ` is it at `stackCands` and `whirTail`. The codewords it reads are
found by list decoding: the stack's candidates by leanVM's decoder (`candList`, through
`decodeStacks`), and the lists of the WHIR levels by the same lane decoder on the levels' `K`-lanes
(`violB`, `oodSepC`, through `decodeMsgs`).

`leanVmDoom prog input` is `doomAt` at Keccak's segments (`deployedSegments`). On every reachable
history of the verifier it is leanVM's doom `(leanVmCert prog input).D` (`LeanVmDoomDecides`,
`Recursion.leanVmDoomDecides`).
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.LeanIsa

@[expose] public section

/-- **What follows the batching challenge `ρ'` of the stacked opening**, at sizes `s`, rate `ρ`,
claims `cl` and ring-switching value `y`. -/
abbrev DoomTail (_ : LeanIsaProgram) : Type :=
  (s : Sizes) → ℕ → List ColumnClaim → E × (List E → E) → E → List Ev → List Ev → Bool

/-- **The doom with a source of candidates and a tail** at segment functions `σ`: leanVM's doom
computed with the segments' reads from `σ`, the stack's candidates from `cands`, and `tail` after
the stacked opening's batching challenge. -/
def leanVmWith (σ : Segments) (prog : LeanIsaProgram) (input : PublicInput)
    (cands : CandSource prog) (tail : DoomTail prog) (h : List Ev) : Bool :=
  doomFrom σ prog input cands (fun s ρ ↦ keccakPartB σ prog s ρ (firstCandsWith (cands s ρ))
    fun cl y ↦ stackedWithB (verifierLayout prog s).stackLog ρ (stackClaims prog s cl y) (cands s ρ)
      (tail s ρ cl y)) h

/-- **The WHIR opening as a tail**: the doom of the WHIR opening of the batched claims. -/
def whirTail (prog : LeanIsaProgram) : DoomTail prog := fun s ρ cl y ρ' ↦
  whirB (verifierLayout prog s).stackLog (batchedW (stackClaims prog s cl y) ρ') ρ
    (batchedT (stackClaims prog s cl y) ρ')

end
end Recursion.Doom

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

/-- **leanVM's doom at two segment functions**: leanVM's doom with every read of a segment's
endpoint on a candidate's row taken from `σ`. -/
def doomAt (σ : Segments) (prog : LeanIsaProgram) (input : PublicInput) (h : List Ev) : Bool :=
  Doom.leanVmWith σ prog input (Doom.stackCands prog) (Doom.whirTail prog) h

/-- **leanVM's doom, computed**: the doom at Keccak's segments. -/
def leanVmDoom (prog : LeanIsaProgram) (input : PublicInput) (h : List Ev) : Bool :=
  doomAt deployedSegments prog input h

/-- **The computed doom is leanVM's** on reachable histories. -/
def LeanVmDoomDecides : Prop :=
  ∀ (prog : LeanIsaProgram) (input : PublicInput) (h : List Ev),
    (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)).Reachable h →
    (leanVmDoom prog input h = true ↔ (LeanVM.Protocol.EndToEnd.Sound.leanVmCert prog input).D h)

end
end Recursion
