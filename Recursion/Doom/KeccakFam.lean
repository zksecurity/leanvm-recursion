/-
  Recursion.Doom.KeccakFam

  The executable copies of the Keccak reduction's families are leanVM's.
-/

module

public import RecursionStatement.Doom.KeccakFam

/-!
# The Keccak reduction's families

Each executable copy equals leanVM's family: by definition, and through `evalBits_eq` (a binary
polynomial evaluated through its bits) where the embedding is evaluated.
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front
open Finset Polynomial

@[expose] public section

theorem evalBits_eq : ∀ (l : List Bool) (s : E), (polyOfBits l).eval s = evalBits l s
  | [], s => by simp [polyOfBits, evalBits]
  | b :: l, s => by simp [polyOfBits, evalBits, evalBits_eq l s]

theorem embEval_eq (a : ℕ) (s : E) : (embP a).eval s = embEval a s := evalBits_eq _ s

theorem kappaAtB_eq (s : E) : kappaAtB s = kappaAt s := by
  simp only [kappaAtB, kappaAt, embEval_eq]

theorem shat0B_eq (T : States) (P : ℕ) (s : E) (z j : ℕ) : shat0B T P s z j = Shat0 T P s z j := by
  simp only [shat0B, Shat0, embEval_eq]

theorem shatB_eq (T : States) (P : ℕ) (s : E) (j : ℕ) (c : List E) :
    shatB T P s j c = Shat T P s j c := by
  simp only [shatB, Shat, shat0B_eq]

theorem gtB_eq (T : States) (P : ℕ) (s : E) (w c : List E) : gtB T P s w c = gt T P s w c := by
  simp only [gtB, gt, shatB_eq, kappaAtB_eq]

theorem fpB_eq (T : States) (P : ℕ) (s : E) (w r acc : List E) :
    fpB T P s w r acc = FP T P s w r acc := by
  simp only [fpB, FP, gtB_eq]

theorem tkB_eq (T : States) (P : ℕ) (s : E) (c : List E) (k : ℕ) (p : List E) :
    tkB T P s c k p = Tk T P s c k p := by
  simp only [tkB, Tk, shatB_eq]

theorem phiB_eq (T : States) (P : ℕ) (s : E) (w c p : List E) :
    phiB T P s w c p = phi T P s w c p := by
  simp only [phiB, phi, tkB_eq, kappaAtB_eq, wtB, Wt]

theorem fxB_eq (T : States) (P : ℕ) (s : E) (w c : List E) (scale : E) (acc : List E) :
    fxB T P s w c scale acc = FX T P s w c scale acc := by
  simp only [fxB, FX, phiB_eq]

theorem gEvalB_eq (T : States) (P : ℕ) (point w : List E) (s : E) :
    gEvalB T P point w s = (Gpoly T P point w).eval s := by
  rw [eval_Gpoly]
  simp only [gEvalB, shat0B_eq, kappaAtB_eq]

theorem foB_eq (h : ℕ) (col : ℕ → K) (inst segment lanesPt acc : List E) :
    foB h col inst segment lanesPt acc = Fo h col inst segment lanesPt acc := rfl

theorem flB_eq (P : ℕ) (col : ℕ → K) (claim : KeccakClaim) (acc : List E) :
    flB P col claim acc = Fl P col claim acc := rfl

theorem fsB_eq (P : ℕ) (col : ℕ → K) (claim : KeccakClaim) (low acc : List E) :
    fsB P col claim low acc = Fs P col claim low acc := rfl

end
end Recursion.Doom
