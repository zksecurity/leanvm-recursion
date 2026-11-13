/-
  RecursionStatement.Doom.WhirInv

  The invariants of leanVM's WHIR doom, computed at the levels' certificates.
-/

module

public import RecursionStatement.Doom.WhirList
public import RecursionStatement.Doom.Pub
public import LeanVM.Protocol.Whir.Sound.LevelFinal
public import LeanVM.Protocol.Whir.Sound.LevelMidSpec

/-!
# The WHIR invariants, computed

A level's code is read off its certificate `c` (`Whir.Params.Cert`): `c.κ` message variables,
rate `2^-c.R`, and the agreement threshold `certThr c` (the ceiling of the Johnson agreement at the
certificate's slack, in integers). Each definition computes the WHIR invariant of the same name
with `B` (`FoldInv`, `FoldMid`, `AfterFold`, `MidC`, `OodC`, `GlueC`, `GlueFinC`, `TailInv`,
`TailMid`, `WhirPre`), the lists through the enumeration (`violC`, `oodSepC`), and the
multiaffinity of the running weights by exhausting the points (`isMultiaffineB`).
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir LeanVM.Protocol.Verifier

@[expose] public section

/-- A level's agreement threshold from its certificate. -/
def certThr (c : Params.Cert) : ℕ :=
  (Extraction.ceilSqrt (2 ^ 44 * c.D * c.n) + c.e * c.n + 2 ^ 22 - 1) / 2 ^ 22

/-- Every list of `n` elements of `E`. -/
def allLists : ℕ → List (List E)
  | 0 => [[]]
  | n + 1 => (allLists n).flatMap fun l ↦ allE.map fun x ↦ x :: l

/-- `IsMultiaffine`, computed over every point. -/
def isMultiaffineB (n : ℕ) (Φ : List E → E) : Bool :=
  (allLists n).all fun l ↦ (List.range n).all fun k ↦ allE.all fun X ↦
    decide (Φ (l.set k X) = (1 - X) * Φ (l.set k 0) + X * Φ (l.set k 1))

/-- `GluedOK`, computed. -/
def gluedOKB (μ : ℕ) (s : WhirStateT) : Bool :=
  s.glued.all fun c ↦ decide (c.foldStart ≤ s.folds.length) && isMultiaffineB (μ - c.foldStart) c.weightAt

/-- `QuadOK`, computed. -/
def quadOKB (quad : List E) (σ : E) : Bool :=
  match quad with
  | [_, _, _] => decide (polyEval quad 0 + polyEval quad 1 = σ)
  | _ => false

/-- The lane oracle of commitment `i`, integer-indexed (`laneO`). -/
def laneOI (i : ℕ) (cs : List (ℕ × ℕ × Word)) : ℕ → ℕ → E :=
  fun j v ↦ (lanesOf i (wordOf cs i v)).getD j 0

/-- `Viol` at the level of certificate `c`, for an integer-indexed oracle on the listed columns
`Λ`. -/
def violC (c : Params.Cert) (Λ : Finset (Fin (2 ^ (c.κ + c.R)))) {m : ℕ}
    (O : (Fin m → Bool) → ℕ → E) (Φ : List E → E) (σ : E) : Bool :=
  violB c.κ c.R (certThr c) Λ (fun u (x : Fin (2 ^ (c.κ + c.R))) ↦ O u x) Φ σ

/-- `OodSep` at the level of certificate `c`, for an integer-indexed oracle on the listed columns
`Λ`. -/
def oodSepC (c : Params.Cert) (Λ : Finset (Fin (2 ^ (c.κ + c.R)))) {m : ℕ}
    (Q : (Fin m → Bool) → ℕ → E) (z : List E) : Bool :=
  let Q' := fun u (x : Fin (2 ^ (c.κ + c.R))) ↦ Q u x
  (allMsgs m c.κ).all fun g ↦ (allMsgs m c.κ).all fun g' ↦
    !closeB (certThr c) Λ Q' (fun u ↦ enc c.κ c.R (g u)) ||
      !closeB (certThr c) Λ Q' (fun u ↦ enc c.κ c.R (g' u)) || decide (g = g') ||
      decide (oodVal z g ≠ oodVal z g')

/-- `ShapeOK` on partly shaped words, computed. -/
def shapeOKB (i ht wd : ℕ) (cs : List (ℕ × ℕ × Word)) : Bool :=
  decide (cs.length = i + 1) &&
    match cs[i]? with
    | some (ht', wd', _) => decide (ht' = ht) && decide (wd' = wd)
    | none => false

variable (μ ℓ₀ : ℕ) (w : List E → E) (i : ℕ) (c c' : Params.Cert) (ℓ ℓ' pre : ℕ)

/-- `FoldInv`, computed. -/
def foldInvB (s : WhirStateT) (lf : List E) (cs : List (ℕ × ℕ × Word)) : Bool :=
  decide (s.folds.length = pre + lf.length) && decide (lf.length ≤ ℓ) &&
    decide (c.κ + pre + ℓ = μ) && gluedOKB μ s && quadOKB s.quad s.target &&
    violC c (listedO i cs _) (Whir.Sound.rowsOf (ℓ - lf.length) (foldsN lf (laneOI i cs)))
      (runW w ℓ₀ s) s.target

/-- `FoldMid`, computed. -/
def foldMidB (s : WhirStateT) (lf : List E) (ch : E) (cs : List (ℕ × ℕ × Word)) : Bool :=
  decide (s.folds.length = pre + lf.length) && decide (lf.length < ℓ) &&
    decide (c.κ + pre + ℓ = μ) && gluedOKB μ s &&
    violC c (listedO i cs _) (Whir.Sound.rowsOf (ℓ - (lf.length + 1)) (foldsN (lf ++ [ch]) (laneOI i cs)))
      (fun r ↦ runW w ℓ₀ s (ch :: r)) (polyEval s.quad ch)

/-- `AfterFold`, computed on partly shaped words. -/
def afterFoldB (r : WhirStateT × List E) (cs : List (ℕ × ℕ × Word)) : Bool :=
  (foldInvB μ ℓ₀ w i c ℓ pre r.1 r.2 cs && shapeOKB i (c.κ + c.R) (wdOf i ℓ) cs) &&
    decide (r.2.length = ℓ)

/-- `MidC`, computed on partly shaped words. -/
def midCB (r : WhirStateT × List E) (cs : List (ℕ × ℕ × Word)) : Bool :=
  match cs.getLast? with
  | some (ht, wd, _) => decide (ht = c'.κ + c'.R) && decide (wd = 3 * 2 ^ ℓ') &&
      afterFoldB μ ℓ₀ w i c ℓ pre r cs.dropLast
  | none => false

/-- `OodC`, computed on partly shaped words. -/
def oodCB (r : WhirStateT × List E) (z : List E) (cs : List (ℕ × ℕ × Word)) : Bool :=
  midCB μ ℓ₀ w i c c' ℓ ℓ' pre r cs && decide (z.length = c.κ) &&
    oodSepC c' (listedO (i + 1) cs _) (Whir.Sound.rowsOf ℓ' (laneOI (i + 1) cs)) z

/-- `GlueC`, computed on partly shaped words. -/
def glueCB (r : WhirStateT × List E) (z : List E) (y : E) (hy : List E)
    (g : List ℕ × E × List (List K)) (cs : List (ℕ × ℕ × Word)) : Bool :=
  (quadOKB hy y && oodCB μ ℓ₀ w i c c' ℓ ℓ' pre r z cs) &&
    violC c' (listedO (i + 1) cs _) (Whir.Sound.rowsOf ℓ' (laneOI (i + 1) cs))
      (runW w ℓ₀ (glueMid μ i r z y hy g.1 g.2.1 g.2.2 []))
      (glueMid μ i r z y hy g.1 g.2.1 g.2.2 []).target

/-- `GlueFinC`, computed on partly shaped words. -/
def glueFinCB (r : WhirStateT × List E) (res : List E) (g : List ℕ × E × List (List K))
    (cs : List (ℕ × ℕ × Word)) : Bool :=
  (decide (res.length = 2 ^ (μ - r.1.folds.length)) && afterFoldB μ ℓ₀ w i c ℓ pre r cs) &&
    decide (∑ x : Fin c.κ → Bool, runW w ℓ₀ (glueFin μ i r g.1 g.2.1 g.2.2 []) (bitsL x) *
      resMsg res x ≠ (glueFin μ i r g.1 g.2.1 g.2.2 []).target)

variable (s : WhirStateT) (res : List E)

/-- `TailInv`, computed. -/
def tailInvB (τ : List E) (n : ℕ) (target : E) (quad : List E) : Bool :=
  decide (res.length = 2 ^ (τ.length + n)) && isMultiaffineB (τ.length + n) (runW w ℓ₀ s) &&
    quadOKB quad target &&
    decide (claimSum (fun r ↦ runW w ℓ₀ s (τ ++ r)) (tailMsg τ res n) ≠ target)

/-- `TailMid`, computed. -/
def tailMidB (τ : List E) (n : ℕ) (ch : E) (quad : List E) : Bool :=
  decide (res.length = 2 ^ (τ.length + 1 + n)) &&
    isMultiaffineB (τ.length + 1 + n) (runW w ℓ₀ s) &&
    decide (claimSum (fun r ↦ runW w ℓ₀ s ((τ ++ [ch]) ++ r)) (tailMsg (τ ++ [ch]) res n) ≠
      polyEval quad ch)

/-- `WhirPre` at the stack's level-0 code, computed on partly shaped words. -/
def whirPreB (R : ℕ) (t : E) (cs : List (ℕ × ℕ × Word)) : Bool :=
  shapeOKB 0 (μ - EndToEnd.laneBits + R) (2 ^ EndToEnd.laneBits) cs &&
    (candList μ R (wordOf cs 0)).all fun q ↦ !decide (EndToEnd.StackClaim.Holds μ (w, t) q)

end
end Recursion.Doom
