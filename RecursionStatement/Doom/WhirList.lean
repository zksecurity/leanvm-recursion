/-
  RecursionStatement.Doom.WhirList

  The list of a WHIR level's interleaved codewords close to an oracle, enumerated: every field
  element and every message, executable.
-/

module

public import LeanVM.Protocol.Whir.Sound.Spec

/-!
# The WHIR lists, enumerated

leanVM's WHIR doom reads the list `iList P.code P.thr O` of a level's interleaved Reed–Solomon
codewords agreeing with an oracle `O` on a common set of at least `P.thr` positions (`Viol`,
`OodSep`, `QueryGood`), a classical filter over all words. Here it is enumerated: `allE` lists
every element of `E` (through its three `K` limbs), `allMsgs m κ` every interleaved message
`(Fin m → Bool) → (Fin κ → Bool) → E`, and a member of the list is the encoding of a message
whose encoding is close to `O` (`closeB`). The enumeration is exhaustive and executable, not fast.

* `violB κ R thr O Φ σ`: `Viol` at a level of `κ` message variables, rate `2^-R`, threshold `thr`.
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir

@[expose] public section

/-- Every element of `K`. -/
def allK : List K := (List.range (2 ^ 64)).map K.ofBits

/-- Every element of `E`, by its limbs. -/
def allE : List E := allK.flatMap fun a ↦ allK.flatMap fun b ↦ allK.map fun c ↦ E.ofLimbs a b c

/-- Every bit vector of length `κ`. -/
def allBits : (κ : ℕ) → List (Fin κ → Bool)
  | 0 => [Fin.elim0]
  | κ + 1 => (allBits κ).flatMap fun f ↦ [Fin.cons false f, Fin.cons true f]

/-- Every function from the listed domain to `E`, `0` off it. -/
def allFns {α : Type} [DecidableEq α] : List α → List (α → E)
  | [] => [fun _ ↦ 0]
  | a :: as => (allFns as).flatMap fun f ↦ allE.map fun v x ↦ if x = a then v else f x

/-- Every interleaved message on `m` row bits and `κ` message bits. -/
def allMsgs (m κ : ℕ) : List ((Fin m → Bool) → (Fin κ → Bool) → E) :=
  (allFns ((allBits m).flatMap fun u ↦ (allBits κ).map fun x ↦ (u, x))).map fun f u x ↦ f (u, x)

/-- Two interleaved words agree on a common set of at least `thr` positions. -/
def closeB {n m : ℕ} (thr : ℕ) (O U : (Fin m → Bool) → Fin n → E) : Bool :=
  decide (thr ≤ (agreeSet O U).card)

/-- **`Viol`, computed**: every message whose encoding is close to `O` violates `(Φ, σ)`. -/
def violB (κ R thr : ℕ) {m : ℕ} (O : (Fin m → Bool) → Fin (2 ^ (κ + R)) → E)
    (Φ : List E → E) (σ : E) : Bool :=
  (allMsgs m κ).all fun g ↦ !closeB thr O (fun u ↦ enc κ R (g u)) || decide (claimSum Φ g ≠ σ)

end
end Recursion.Doom
