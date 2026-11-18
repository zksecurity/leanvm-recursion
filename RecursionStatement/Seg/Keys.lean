/-
  RecursionStatement.Seg.Keys

  The states at which the doom at two segment functions reads them, computed from a history before
  any challenge of the group that follows it.
-/

module

public import RecursionStatement.Seg.Doom

/-!
# The keys of a history

The doom at two segment functions (`Seg.doomAt`) reads them on the rows of the candidates of the
stack's word: segment `m < 2` at the state a candidate's `q_keccak` holds in slots `25m … 25m + 24`
at a step `x < 2^τ_KECCAK`. `rowKeys prog s q` are these pairs `(m, state)` for one candidate `q` at
the sizes `s`; `segmentKeys prog h` their union over the candidates of the first word of `h`, at
the sizes and rate the history announced (`announcedOf`), and empty before them. They are computed
from the words and announcements of `h`, which a group of challenges from `h` does not change.

The statements:

* `SegmentKeysBound`: at most `2^37` keys at every history: at most `2^12` candidates, each with
  `2 · 2^τ_KECCAK` rows, and `τ_KECCAK + 6 ≤ 30`.
* `SegmentDoomReadsKeys`: along the group from `h`, two segment functions that agree at the keys of
  `h` give the same doom.
* `SegmentDoomDecides`: at Keccak's segments, the doom decides leanVM's doom on reachable histories.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

namespace Seg

/-- **The keys of a candidate** at sizes `s`: segment `m < 2` at the input state of its segment at
each step `x < 2^τ_KECCAK`. -/
def rowKeys (prog : LeanIsaProgram) (s : Sizes) (q : Column (verifierLayout prog s).stackLog) :
    Finset (Fin 2 × KeccakState) :=
  Finset.univ.biUnion fun m : Fin 2 ↦
    (Finset.range (2 ^ s.τ 5)).image fun x ↦
      (m, inState (s.τ 5) (qkOf (verifierLayout prog s) q) m.val x)

/-- The keys of a list of candidates at sizes `s`: the union of their keys. -/
def candKeys (prog : LeanIsaProgram) (s : Sizes) (L : List (Column (verifierLayout prog s).stackLog)) :
    Finset (Fin 2 × KeccakState) :=
  L.foldr (fun q K ↦ rowKeys prog s q ∪ K) ∅

/-- The layout and rate a history announced: the return of the announced sizes' reads. -/
def announcedOf (prog : LeanIsaProgram) (h : List Ev) : Option (Verifier.Layout × ℕ) :=
  ((readAnnouncedSizes (bytecodeWords prog)).retSplit h).map (·.1)

/-- **The keys of a history**: the keys of the candidates of its first word, at the sizes and rate
it announced; none before. -/
def segmentKeys (prog : LeanIsaProgram) (h : List Ev) : Finset (Fin 2 × KeccakState) :=
  ((announcedOf prog h).bind fun a ↦ (Doom.sizesOf a.1).bind fun s ↦ (firstWord h).map fun W ↦
    candKeys prog s (Doom.stackCands prog s a.2 W)).getD ∅

end Seg

/-- **At most `2^37` keys** at every history. -/
def SegmentKeysBound : Prop :=
  ∀ (prog : LeanIsaProgram) (h : List Ev), (Seg.segmentKeys prog h).card ≤ 2 ^ 37

/-- **The doom reads the segment functions only at the keys**: along the group from `h` (a
continuation `h'` with no boundary after `h`), two segment functions that agree at the keys of `h`
give the same doom at `h'`. -/
def SegmentDoomReadsKeys : Prop :=
  ∀ (prog : LeanIsaProgram) (input : PublicInput) (σ σ' : Segments) (h h' : List Ev),
    h <+: h' → NoBnd h h' → (∀ k ∈ Seg.segmentKeys prog h, σ k.1 k.2 = σ' k.1 k.2) →
    Seg.doomAt σ prog input h' = Seg.doomAt σ' prog input h'

/-- **At Keccak's segments, the doom decides leanVM's doom** on reachable histories. -/
def SegmentDoomDecides : Prop :=
  ∀ (prog : LeanIsaProgram) (input : PublicInput) (h : List Ev),
    (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)).Reachable h →
    (Seg.doomAt deployedSegments prog input h = true ↔
      (LeanVM.Protocol.EndToEnd.Sound.leanVmCert prog input).D h)

end
end Recursion
