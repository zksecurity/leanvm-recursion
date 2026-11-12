/-
  RecursionStatement.Doom.KeccakFam

  Executable copies of the Keccak reduction's sumcheck families, which leanVM states without
  code.
-/

module

public import LeanVM.Protocol.Keccak.Gkr

/-!
# The Keccak reduction's families, executable

leanVM states the Keccak reduction's families (`Fo`, `Fl`, `Fs`, `FP`, `FX`, `phi`, `Tk`) and the
layer polynomial's value (`Gpoly … .eval`) as `noncomputable` sums, the embedding `embP` as a
polynomial over `E`. Each definition below is the same sum, the embedding evaluated through its
coefficient bits (`evalBits`); they are proved equal to leanVM's.
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front
open Finset

@[expose] public section

/-- A binary polynomial, coefficients lowest first, evaluated at `s`. -/
def evalBits : List Bool → E → E
  | [], _ => 0
  | b :: l, s => bitE b + s * evalBits l s

/-- `emb_a` at `s`. -/
def embEval (a : ℕ) (s : E) : E := evalBits (bitsFrom (rmfeEmbed.getD a 0) 24) s

/-- `κ(s)`. -/
def kappaAtB (s : E) : E := ∑ i ∈ range 16, embEval i s

/-- A pack's state entering χ at `s` (`Shat0`). -/
def shat0B (T : States) (P : ℕ) (s : E) (z j : ℕ) : E :=
  ∑ i ∈ range 16, embEval i s * bitE (Lb (stAt T P z i) j)

/-- `Shat`. -/
def shatB (T : States) (P : ℕ) (s : E) (j : ℕ) (c : List E) : E :=
  ∑ z ∈ range (2 ^ (P + 1)), eqAt c z * shat0B T P s z j

/-- `gt`. -/
def gtB (T : States) (P : ℕ) (s : E) (w c : List E) : E :=
  ∑ j ∈ range 1600, w.getD j 0 * (kappaAtB s * shatB T P s j c +
    (kappaAtB s + shatB T P s (keccakAlong j 1) c) * shatB T P s (keccakAlong j 2) c)

/-- `FP`, the pack and segment rounds' family. -/
def fpB (T : States) (P : ℕ) (s : E) (w r acc : List E) : E :=
  ∑ z ∈ range (2 ^ (P + 1 - acc.length)), eqAt (r.drop acc.length) z *
    gtB T P s w (acc ++ bitsE z (P + 1 - acc.length))

/-- `Tk`. -/
def tkB (T : States) (P : ℕ) (s : E) (c : List E) (k : ℕ) (p : List E) : E :=
  ∑ j ∈ range 1600, eqAt p j * shatB T P s (keccakAlong j k) c

/-- `Wt`. -/
def wtB (w p : List E) : E := ∑ j ∈ range 1600, eqAt p j * w.getD j 0

/-- `phi`, the position rounds' summand. -/
def phiB (T : States) (P : ℕ) (s : E) (w c p : List E) : E :=
  wtB w p * (kappaAtB s * tkB T P s c 0 p + (kappaAtB s + tkB T P s c 1 p) * tkB T P s c 2 p)

/-- `FX`, the position rounds' family. -/
def fxB (T : States) (P : ℕ) (s : E) (w c : List E) (scale : E) (acc : List E) : E :=
  scale * ∑ u ∈ range (2 ^ (11 - acc.length)), phiB T P s w c (acc ++ bitsE u (11 - acc.length))

/-- The layer polynomial's value at `s` (`Gpoly … .eval s`, by `eval_Gpoly`). -/
def gEvalB (T : States) (P : ℕ) (point w : List E) (s : E) : E :=
  ∑ z ∈ range (2 ^ (P + 1)), eqAt point z * ∑ j ∈ range 1600, w.getD j 0 *
    (kappaAtB s * shat0B T P s z j + (kappaAtB s + shat0B T P s z (keccakAlong j 1)) *
      shat0B T P s z (keccakAlong j 2))

/-- `cubeSum`. -/
def cubeSumB (φ : List E → E) (n : ℕ) (acc : List E) : E :=
  ∑ u ∈ range (2 ^ (n - acc.length)), φ (acc ++ bitsE u (n - acc.length))

/-- `Wo`. -/
def woB (segment lanesPt pt : List E) : E :=
  ∑ o ∈ range (2 ^ 6), eqAt pt o * slotW (eqKernel segment) (firstWeights lanesPt) 1 1 o 0

/-- `Qo`. -/
def qoB (h : ℕ) (col : ℕ → K) (inst pt : List E) : E :=
  ∑ o ∈ range (2 ^ 6), eqAt pt o * stepMle h inst (fun x ↦ col (x + 2 ^ h * o))

/-- `Fo`, the committed opening's family. -/
def foB (h : ℕ) (col : ℕ → K) (inst segment lanesPt acc : List E) : E :=
  cubeSumB (fun pt ↦ woB segment lanesPt pt * qoB h col inst pt) 6 acc

/-- `MuT`. -/
def muTB (mu pt : List E) : E := ∑ i ∈ range (2 ^ 4), eqAt pt i * mu.getD i 0

/-- `PhiI`. -/
def phiIB (P : ℕ) (col : ℕ → K) (claim : KeccakClaim) (i : ℕ) : E :=
  ∑ z ∈ range (2 ^ (P + 1)), eqAt claim.point z *
    ∑ j ∈ range 1600, claim.weights.getD j 0 * bitE (stAt (statesAt (P + 4) col 12) P z i j)

/-- `PhiT`. -/
def phiTB (P : ℕ) (col : ℕ → K) (claim : KeccakClaim) (pt : List E) : E :=
  ∑ i ∈ range (2 ^ 4), eqAt pt i * phiIB P col claim i

/-- `Fl`, the instance rounds' family. -/
def flB (P : ℕ) (col : ℕ → K) (claim : KeccakClaim) (acc : List E) : E :=
  cubeSumB (fun pt ↦ muTB claim.mu pt * phiTB P col claim pt) 4 acc

/-- `sliceMle`. -/
def sliceMleB (P : ℕ) (col : ℕ → K) (a : List E) (o z : ℕ) : E :=
  ∑ x ∈ range (2 ^ (P + 4)), eqAt a x * bitE ((col (x + 2 ^ (P + 4) * o)).toBitVec.getLsbD z)

/-- `Ws`. -/
def wsB (P : ℕ) (claim : KeccakClaim) (z : ℕ) (pt : List E) : E :=
  ∑ o ∈ range (2 ^ 6), eqAt pt o * slotW (eqKernel (claim.point.drop P)) claim.weights 0 2 o z

/-- `Qs`. -/
def qsB (P : ℕ) (col : ℕ → K) (a : List E) (z : ℕ) (pt : List E) : E :=
  ∑ o ∈ range (2 ^ 6), eqAt pt o * sliceMleB P col a o z

/-- `Fs`, the slot rounds' family. -/
def fsB (P : ℕ) (col : ℕ → K) (claim : KeccakClaim) (low acc : List E) : E :=
  cubeSumB (fun pt ↦ muTB claim.mu low * ∑ z ∈ range 64,
    wsB P claim z pt * qsB P col (low ++ claim.point.take P) z pt) 6 acc

end
end Recursion.Doom
