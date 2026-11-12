/-
  RecursionStatement.Check

  An executable checker for the escape over complete words, given an executable doom predicate,
  and the statement that it decides the event.
-/

module

public import RecursionStatement.Events
public import LeanVM.Protocol.Extraction.Merkle

/-!
# Checking an escape

`CompleteEscape` reads leanVM's doom predicate on the listed history. The checker below
(`escapeCheck d`) computes everything else from the adversary's output: the collision test
(`collisionB`), the listed history with the computed committed words (`historyC`, leanVM's
`Extraction.committedWordC` in place of the classical choice), the boundaries and the ends of
their groups (`boundaryB`, `groupEndB`), and the completeness of the committed words
(`completeB`, leanVM's top-down `descend` at every position). The doom predicate is a parameter
`d : List Ev → Bool`.

**`EscapeCheckDecides`**: if `d` agrees with leanVM's doom `(leanVmCert prog input).D` on the
prefixes of the listed history, then `escapeCheck d` is `true` exactly when there is no collision
among the listed inputs and a group leaves doom over complete words. On a list with a collision
the committed words are a classical choice; that case is the event `Collision`, and the checker
answers `false`.

Proved: `Recursion.escapeCheckDecides_holds` (`Recursion/Check.lean`).
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

/-! ## The run with given words -/

section XRun

variable (H : Bytes → Option Digest) (F : KeccakState → Option KeccakState)
  (W : Digest → ℕ → ℕ → Word)

/-- leanVM's run with its history (`Compile.Rom.xrun`), every commitment holding the word `W`
gives its root and shape. -/
def xrunW {α : Type} : VerifierProgram α → VerifierProgramState → List Ev → Option (α ×
    VerifierProgramState × List Ev)
  | .ret a, s, h => some (a, s, h)
  | .fail, _, _ => none
  | .read k, s, h => match s.stream with
    | [] => none
    | x :: xs => (absorb (m := Option) F s.sponge x dsObserve).bind fun sp ↦
      xrunW (k x) { s with sponge := sp, stream := xs } (h ++ [Ev.read x])
  | .sample k, s, h => (squeeze (m := Option) F s.sponge).bind fun r ↦
      xrunW (k r.1) { s with sponge := r.2 } (h ++ [Ev.sample r.1])
  | .grind bits k, s, h => match s.stream with
    | [] => none
    | n :: xs => (absorb (m := Option) F s.sponge n dsPowNonce).bind fun sp ↦
      (squeeze (m := Option) F sp).bind fun r ↦
      if powOk bits r.1 then
        xrunW k { s with sponge := r.2, stream := xs } (h ++ [Ev.grind bits])
      else none
  | .commit height width k, s, h => match s.stream with
    | x0 :: x1 :: xs => (absorb (m := Option) F s.sponge x0 dsObserve).bind fun sp0 ↦
      (absorb (m := Option) F sp0 x1 dsObserve).bind fun sp1 ↦
      match digestFromHalves (x0, x1) with
      | some root =>
        xrunW k { s with sponge := sp1, stream := xs, roots := s.roots ++ [(root, height, width)] }
          (h ++ [Ev.commit height width (W root height width)])
      | none => none
    | _ => none
  | .query i ps k, s, h => match s.roots[i]?, s.openings with
    | some (root, height, width), phase :: rest =>
      match openPhaseWithHash H root height width ps phase with
      | some (some rows) => xrunW (k rows) { s with openings := rest } (h ++ [Ev.query rows])
      | _ => none
    | _, _ => none

end XRun

variable (prog : LeanIsaProgram) (input : PublicInput)

/-- **The listed history, computed**: the verifier's run with the hash answering what the list
explains, every commitment holding the word computed from the listed answers. -/
def historyC (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState)
    (L : List Bytes) (π : Proof) : List Ev :=
  match (seedOf prog input).run (listedTable prog hash L) perm with
  | some seed =>
    match xrunW (listedTable prog hash L) perm
        (Extraction.committedWordC (listedTable prog hash L) (ivInput prog :: L))
        (programOf prog input) ⟨⟨seed, []⟩, π.stream, π.openings, []⟩ [] with
    | some (_, _, hist) => hist
    | none => []
  | none => []

/-! ## The checks -/

/-- `Boundary`, computed. -/
def boundaryB (h : List Ev) : Bool :=
  match h with
  | [] => true
  | _ => match h.getLast? with
    | some (Ev.read _) => true
    | some (Ev.grind _) => true
    | some (Ev.commit _ _ _) => true
    | _ => false

/-- `Move`, computed. -/
def moveB : VerifierProgram Bool → Bool
  | .ret true => true
  | .read _ => true
  | .grind _ _ => true
  | .commit _ _ _ => true
  | _ => false

/-- `GroupEnd` from a prefix, computed: no boundary strictly past `h` up to `h_e`, and a move
at `h_e`. -/
def groupEndB (P : VerifierProgram Bool) (h h_e : List Ev) : Bool :=
  (List.range (h_e.length + 1)).all (fun n ↦ !(decide (h.length < n)) || !boundaryB (h_e.take n)) &&
    match P.after h_e with
    | some p => moveB p
    | none => false

/-- **Completeness, computed**: the top-down descent from the root reaches a leaf at every
position. -/
def completeB (pairs : List (Bytes × Digest)) (r : Digest × ℕ × ℕ) : Bool :=
  (List.range (2 ^ r.2.1)).all fun v ↦
    (Extraction.MerkleProofs.descend pairs r.2.2 r.2.1 r.1 v).isSome

/-- Two inputs with one digest, computed. -/
def sameDigestB (hash : Bytes → Option Digest) (x y : Bytes) : Bool :=
  match hash x, hash y with
  | some d, some d' => decide (d = d')
  | _, _ => false

/-- **A collision among the listed inputs, computed.** -/
def collisionB (hash : Bytes → Option Digest) (L : List Bytes) : Bool :=
  (ivInput prog :: L).any fun x ↦ (ivInput prog :: L).any fun y ↦
    decide (x ≠ y) && sameDigestB hash x y

/-- **The escape checker**, for the doom predicate `d`: no collision among the listed inputs, the
run accepts, and some group of the computed listed history leaves `d` from a boundary whose
committed words are complete. -/
def escapeCheck (d : List Ev → Bool) (hash : Bytes → Option Digest)
    (perm : KeccakState → Option KeccakState) (L : List Bytes) (π : Proof) : Bool :=
  !collisionB prog hash L &&
    decide (Rom.verify hash perm (seedOf prog input) (programOf prog input) π = some true) &&
    (historyC prog input hash perm L π).inits.any fun h_e ↦ h_e.inits.any fun h ↦
      boundaryB h && groupEndB (programOf prog input) h h_e && d h && !d h_e &&
        ((listedRoots prog input hash perm L π).take (commits h).length).all
          (completeB (Extraction.answerPairs (listedTable prog hash L) (ivInput prog :: L)))

/-- **The escape checker decides the escape over complete words**, given a doom predicate that
agrees with leanVM's on the listed history. -/
def EscapeCheckDecides : Prop :=
  ∀ (d : List Ev → Bool) (prog : LeanIsaProgram) (input : PublicInput)
    (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState) (L : List Bytes)
    (π : Proof),
    (∀ h, h <+: listedHistory prog input hash perm L π →
      (d h = true ↔ (LeanVM.Protocol.EndToEnd.Sound.leanVmCert prog input).D h)) →
    (escapeCheck prog input d hash perm L π = true ↔
      ¬ Collision prog hash L ∧ CompleteEscape prog input hash perm L π)

end
end Recursion
