/-
  Recursion.Count.Doom.Cert

  The counted doom computes leanVM's doom computed.
-/

module

public import RecursionStatement.Count.Doom.Cert
public import Recursion.Count.Doom.Whir

/-!
# The counted doom's value

**`leanVmDoom_val`**: the counted doom computes `Recursion.leanVmDoom`, through the phases'
values (`restB_val₂`, `realB_val₂`, `leanVmB_val₂`, `leanVmWith_val`); **`escapeGame_val`**: the
counted escape checker at the counted doom computes the escape game.
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open Recursion.Doom
open Recursion.Counted

@[expose] public section

variable (prog : LeanIsaProgram) (input : PublicInput)

/-- The candidate source a counted source computes. -/
def valS (cands : Steps.CandSource prog) : Doom.CandSource prog := fun s ρ W ↦ (cands s ρ W).val

theorem restB_val₂ (cands : Steps.CandSource prog) (s : Sizes) (ρ : ℕ)
    (dK : List Verifier.ColumnClaim → List Ev → List Ev → Counted Bool) :
    val₂ (Steps.restB prog input cands s ρ dK) =
      Doom.restB prog input (valS prog cands) s ρ (fun cl ↦ val₂ (dK cl)) := by
  simp only [Steps.restB, Doom.restB, bindB_val₂, frameB_val₂, busTableB_val₂, bind_val,
    priced_val, iteD_val₂, restPubB_val₂, firstCandsWith_val, stackShapeB_val₁]
  rfl

theorem realB_val₂ (cands : Steps.CandSource prog) (s : Sizes) (ρ : ℕ)
    (dK : List Verifier.ColumnClaim → List Ev → List Ev → Counted Bool) :
    val₂ (Steps.realB prog input cands s ρ dK) =
      Doom.realB prog input (valS prog cands) s ρ (fun cl ↦ val₂ (dK cl)) := by
  simp only [Steps.realB, Doom.realB, bindB_val₂, commitB_val₂, restB_val₂]
  rfl

theorem leanVmB_val₂ (cands : Steps.CandSource prog)
    (dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Counted Bool) :
    val₂ (Steps.leanVmB prog input cands dK) =
      Doom.leanVmB prog input (valS prog cands) (fun s ρ cl ↦ val₂ (dK s ρ cl)) := by
  have e : val₂ (Steps.leanVmB prog input cands dK) =
      val₂ (Steps.bindB (verifyExecutionClaims computedBytecodeValue (bytecodeWords prog)
        (publicInputDigest input))
        (Steps.bindB (readAnnouncedSizes (bytecodeWords prog)) (fun _ _ ↦ step false)
          fun a h₁ l₁ ↦ do
            tick 1
            match sizesOf a.1 with
            | some s => Steps.realB prog input cands s a.2 (dK s a.2) h₁ l₁
            | none => step false)
        (fun _ ↦ Steps.noneB)) := rfl
  rw [e, bindB_val₂, bindB_val₂, noneB_val₂]
  unfold Doom.leanVmB
  congr 1
  congr 1
  funext a h₁ l₁
  simp only [val₂_apply, bind_val]
  cases sizesOf a.1 with
  | none => rfl
  | some s =>
    simp only
    rw [← val₂_apply, realB_val₂]

theorem doomFrom_val (cands : Steps.CandSource prog)
    (dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Counted Bool) (h : List Ev) :
    (Steps.doomFrom prog input cands dK h).val =
      Doom.doomFrom prog input (valS prog cands) (fun s ρ cl ↦ val₂ (dK s ρ cl)) h := by
  simp only [Steps.doomFrom, Doom.doomFrom]
  rw [← val₂_apply, leanVmB_val₂]

/-- **The stacked opening after ring switching**, at the target, point and coefficients `y`:
the stacked opening at ring switching's weight `ringWeight y.2.1 · y.2.2`. -/
theorem stackedTail_val (cands : Steps.CandSource prog) {tail : Steps.DoomTail}
    {tail' : Doom.DoomTail prog}
    (ht : ∀ s ρ cl y ρ', val₂ (tail s ρ cl y ρ') =
      tail' s ρ cl (y.1, fun r' ↦ ringWeight y.2.1 r' y.2.2) ρ')
    (s : Sizes) (ρ : ℕ) (cl : List ColumnClaim) (y : E × List E × List E) :
    val₂ (fun h₀ l ↦ (do
      let claims ← Steps.stackClaims prog s cl y
      Steps.stackedWithB (verifierLayout prog s).stackLog ρ claims (cands s ρ) (tail s ρ cl y) h₀
        l)) =
      Doom.stackedWithB (verifierLayout prog s).stackLog ρ
        (Doom.stackClaims prog s cl (y.1, fun r' ↦ ringWeight y.2.1 r' y.2.2)) (valS prog cands s ρ)
        (tail' s ρ cl (y.1, fun r' ↦ ringWeight y.2.1 r' y.2.2)) := by
  rw [Steps.stackClaims, val₂_priced_bind, stackedWithB_val₂, stackClaimsD_claims]
  simp only [ht]
  rfl

theorem leanVmWith_val (cands : Steps.CandSource prog) {tail : Steps.DoomTail}
    {tail' : Doom.DoomTail prog}
    (ht : ∀ s ρ cl y ρ', val₂ (tail s ρ cl y ρ') =
      tail' s ρ cl (y.1, fun r' ↦ ringWeight y.2.1 r' y.2.2) ρ') (h : List Ev) :
    (Steps.leanVmWith prog input cands tail h).val =
      Doom.leanVmWith prog input (valS prog cands) tail' h := by
  simp only [Steps.leanVmWith, Doom.leanVmWith, doomFrom_val]
  congr 1
  funext s ρ cl
  rw [keccakPartB_val₂ prog s ρ _ (dS' := fun cl y ↦ Doom.stackedWithB
    (verifierLayout prog s).stackLog ρ (Doom.stackClaims prog s cl y) (valS prog cands s ρ)
    (tail' s ρ cl y)) (stackedTail_val prog cands ht s ρ)]
  simp only [firstCandsWith_val]
  rfl

theorem whirTail_val (s : Sizes) (ρ : ℕ) (cl : List ColumnClaim) (y : E × List E × List E)
    (ρ' : E) : val₂ (Steps.whirTail prog s ρ cl y ρ') =
      Doom.whirTail prog s ρ cl (y.1, fun r' ↦ ringWeight y.2.1 r' y.2.2) ρ' := by
  funext h₀ l
  simp only [val₂_apply, Steps.whirTail, Doom.whirTail, bind_val, Steps.stackClaims, priced_val,
    batchedTC_val, stackClaimsD_claims]
  rw [← val₂_apply, whirB_val₂]
  simp only [bW, stackClaimsD_claims]
  rfl

theorem stackCands_valS : valS prog (Steps.stackCands prog) = Doom.stackCands prog := by
  funext s ρ W
  exact stackCands_val prog s ρ W

/-- **The counted doom computes leanVM's doom computed.** -/
theorem leanVmDoom_val (h : List Ev) :
    (Steps.leanVmDoom prog input h).val = Recursion.leanVmDoom prog input h := by
  rw [Steps.leanVmDoom, leanVmWith_val prog input _ (whirTail_val prog), stackCands_valS]
  rfl

/-- **The counted escape game computes the escape game**: the counted escape checker at the
counted doom. -/
theorem escapeGame_val (L : List Bytes) (π : Proof) :
    (Steps.escapeCheck prog input (Steps.leanVmDoom prog input) L π).val =
      escapeGame prog input keccakAnswers keccakPermAnswers L π := by
  rw [escapeCheck_val, escapeGame]
  congr 1
  funext h
  exact leanVmDoom_val prog input h

end
end Recursion.Steps
