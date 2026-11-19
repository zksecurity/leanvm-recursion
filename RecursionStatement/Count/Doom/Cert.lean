/-
  RecursionStatement.Count.Doom.Cert

  leanVM's doom, counted.
-/

module

public import RecursionStatement.Count.Doom.Whir
public import RecursionStatement.Doom

/-!
# leanVM's doom, counted

Each definition counts the function of `RecursionStatement/Doom/Cert.lean` and
`RecursionStatement/Doom.lean` of the same name: the announced sizes, the stack's root, the bus
phase and the table sumcheck, the public input, the Keccak reduction, ring switching and the WHIR
levels, the stack's candidates from a counted source. **`leanVmDoom prog input h`** counts leanVM's
doom computed (`Recursion.leanVmDoom`), with the stack's candidates from the counted list decoder
(`stackCands`).
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open Recursion.Doom
open Recursion.Counted (step priced tick)

@[expose] public section

variable (prog : LeanIsaProgram) (input : PublicInput)

/-- **`restB`, counted.** -/
def restB (cands : CandSource prog) (s : Sizes) (ρ : ℕ)
    (dK : List Verifier.ColumnClaim → List Ev → List Ev → Counted Bool) :
    List Ev → List Ev → Counted Bool :=
  Steps.bindB ((CV.verifyBusBalanceC (verifierLayout prog s)).bind
      (CV.tablePhaseClaimsC (verifierLayout prog s)))
    (Steps.frameB (Steps.stackShapeB (verifierLayout prog s).stackLog ρ)
      (Steps.busTableB prog s (some (keccakRegion prog s))
        (fun W ↦ do
          let qs ← cands s ρ W
          priced (qs.length + 1) (qs.map fun q _ ↦ toI prog s q)) input)) fun cl ↦
    Steps.iteD (lenTest cl 545) (cl.length ≤ 545)
      (Steps.restPubB prog s ρ (Steps.firstCandsWith (cands s ρ)) input cl dK)

/-- **`realB`, counted.** -/
def realB (cands : CandSource prog) (s : Sizes) (ρ : ℕ)
    (dK : List Verifier.ColumnClaim → List Ev → List Ev → Counted Bool) :
    List Ev → List Ev → Counted Bool :=
  Steps.bindB (CV.commitStackC (verifierLayout prog s).stackLog ρ)
    (Steps.commitB prog input cands (verifierLayout prog s, ρ)) fun _ ↦
      Steps.restB prog input cands s ρ dK

/-- **`leanVmB`, counted**: the program built, then its parts at the sizes `s` read off the layout
the walk of the announced sizes returns; that layout is `verifierLayout prog s`
(`Recursion.Steps.readAnnouncedSizesC_layout`). -/
def leanVmB (cands : CandSource prog)
    (dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Counted Bool) :
    List Ev → List Ev → Counted Bool := fun h₀ l ↦ do
  tick (bytecodePrice prog)
  Steps.bindB (CV.verifyExecutionClaimsC (bytecodeWords prog) (publicInputDigest input))
    (Steps.bindB (CV.readAnnouncedSizesC (bytecodeWords prog)) (fun _ _ ↦ step false)
      fun a h₁ l₁ ↦ do
        tick 1
        match sizesOf a.1 with
        | some s => Steps.realB prog input cands s a.2 (dK s a.2) h₁ l₁
        | none => step false)
    (fun _ ↦ Steps.noneB) h₀ l

/-- **`doomFrom`, counted.** -/
def doomFrom (cands : CandSource prog)
    (dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Counted Bool)
    (h : List Ev) : Counted Bool :=
  Steps.leanVmB prog input cands dK [] h

/-- A counted doom after the stacked opening's batching challenge, ring switching's target, point
and coefficients given. -/
abbrev DoomTail : Type :=
  (s : Sizes) → ℕ → List ColumnClaim → E × List E × List E → E → List Ev → List Ev → Counted Bool

/-- **`stackClaims`, counted**, described: ring switching's claim and the claims on the stack, per
claim its placement looked up and its point on the stack. -/
def stackClaims (s : Sizes) (cl : List ColumnClaim) (y : E × List E × List E) :
    Counted (List (SDesc × E)) :=
  priced (cl.length * 240 + 200) (stackClaimsD (verifierLayout prog s) cl y.1 y.2.1 y.2.2)

/-- **`leanVmWith`, counted.** -/
def leanVmWith (cands : CandSource prog) (tail : DoomTail) (h : List Ev) : Counted Bool :=
  Steps.doomFrom prog input cands (fun s ρ ↦ Steps.keccakPartB prog s ρ
    (Steps.firstCandsWith (cands s ρ)) fun cl y h₀ l ↦ do
      let claims ← Steps.stackClaims prog s cl y
      Steps.stackedWithB (verifierLayout prog s).stackLog ρ claims (cands s ρ) (tail s ρ cl y) h₀ l)
    h

/-- **`whirTail`, counted.** -/
def whirTail : DoomTail := fun s ρ cl y ρ' h₀ l ↦ do
  let claims ← Steps.stackClaims prog s cl y
  let t ← Steps.batchedTC claims ρ'
  Steps.whirB (verifierLayout prog s).stackLog claims ρ' ρ t h₀ l

/-- **leanVM's doom, counted.** -/
def leanVmDoom (h : List Ev) : Counted Bool :=
  Steps.leanVmWith prog input (Steps.stackCands prog) (Steps.whirTail prog) h

end
end Recursion.Steps
