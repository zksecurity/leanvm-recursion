/-
  Recursion.Count.Doom.Whir

  The counted WHIR opening computes its doom.
-/

module

public import RecursionStatement.Count.Doom.Whir
public import Recursion.Count.Doom.Keccak

/-!
# The counted WHIR opening's values

Each counted definition of `RecursionStatement/Count/Doom/Whir.lean` computes the function of the
same name at its parts' values (`violB_val`, …, `stackedWithB_val₂`).
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.LeanIsa
open Recursion.Doom VerifierProgram
open Recursion.Counted

@[expose] public section

theorem decodeMsgs_val (κ R A m : ℕ) (O : (Fin m → Bool) → ℕ → E) :
    (Steps.decodeMsgs κ R A m O).val = Doom.decodeMsgs κ R A m O := rfl

theorem closeB_val {n m : ℕ} (thr : ℕ) (Λ : Finset (Fin n)) (O U : (Fin m → Bool) → Fin n → E) :
    (Steps.closeB thr Λ O U).val = Doom.closeB thr Λ O U := rfl

theorem violB_val (κ R thr : ℕ) {m : ℕ} (Λ : Finset (Fin (2 ^ (κ + R))))
    (O : (Fin m → Bool) → Fin (2 ^ (κ + R)) → E) (Φ : List E → E) (σ : E) :
    (Steps.violB κ R thr Λ O Φ σ).val = Doom.violB κ R thr Λ O Φ σ := by
  simp only [Steps.violB, Doom.violB, bind_val, decodeMsgs_val, all_val, orC_val, notC_val,
    closeB_val, step_val]

theorem violC_val (c : Params.Cert) (Λ : Finset (Fin (2 ^ (c.κ + c.R)))) {m : ℕ}
    (O : (Fin m → Bool) → ℕ → E) (Φ : List E → E) (σ : E) :
    (Steps.violC c Λ O Φ σ).val = Doom.violC c Λ O Φ σ := by
  simp only [Steps.violC, Doom.violC, bind_val, violB_val]

theorem oodSepC_val (c : Params.Cert) (Λ : Finset (Fin (2 ^ (c.κ + c.R)))) {m : ℕ}
    (Q : (Fin m → Bool) → ℕ → E) (z : List E) :
    (Steps.oodSepC c Λ Q z).val = Doom.oodSepC c Λ Q z := by
  simp only [Steps.oodSepC, Doom.oodSepC, bind_val, decodeMsgs_val, all_val, orC_val, notC_val,
    closeB_val, step_val]

theorem quadOKB_val (quad : List E) (σ : E) : (Steps.quadOKB quad σ).val = Doom.quadOKB quad σ :=
  rfl

theorem shapeOKB_val (i ht wd : ℕ) (cs : List (ℕ × ℕ × Word)) :
    (Steps.shapeOKB i ht wd cs).val = Doom.shapeOKB i ht wd cs := rfl

variable (μ ℓ₀ : ℕ) (w : List E → E) (i : ℕ) (c c' : Params.Cert) (ℓ ℓ' pre : ℕ)

theorem foldInvB_val (s : WhirStateT) (lf : List E) (cs : List (ℕ × ℕ × Word)) :
    (Steps.foldInvB μ ℓ₀ w i c ℓ pre s lf cs).val = Doom.foldInvB μ ℓ₀ w i c ℓ pre s lf cs := by
  simp only [Steps.foldInvB, Doom.foldInvB, andC_val, andThen_val, quadOKB_val, bind_val,
    step_val, violC_val]

theorem foldMidB_val (s : WhirStateT) (lf : List E) (ch : E) (cs : List (ℕ × ℕ × Word)) :
    (Steps.foldMidB μ ℓ₀ w i c ℓ pre s lf ch cs).val =
      Doom.foldMidB μ ℓ₀ w i c ℓ pre s lf ch cs := by
  simp only [Steps.foldMidB, Doom.foldMidB, andThen_val, bind_val, step_val, violC_val]

theorem afterFoldB_val (r : WhirStateT × List E) (cs : List (ℕ × ℕ × Word)) :
    (Steps.afterFoldB μ ℓ₀ w i c ℓ pre r cs).val = Doom.afterFoldB μ ℓ₀ w i c ℓ pre r cs := by
  simp only [Steps.afterFoldB, Doom.afterFoldB, andC_val, foldInvB_val, shapeOKB_val, step_val]

theorem midCB_val (r : WhirStateT × List E) (cs : List (ℕ × ℕ × Word)) :
    (Steps.midCB μ ℓ₀ w i c c' ℓ ℓ' pre r cs).val = Doom.midCB μ ℓ₀ w i c c' ℓ ℓ' pre r cs := by
  simp only [Steps.midCB, Doom.midCB, bind_val, getLast?_val]
  split <;> (rename_i heq; simp only [heq, andThen_val, bind_val, priced_val, afterFoldB_val,
    step_val])

theorem oodCB_val (r : WhirStateT × List E) (z : List E) (cs : List (ℕ × ℕ × Word)) :
    (Steps.oodCB μ ℓ₀ w i c c' ℓ ℓ' pre r z cs).val = Doom.oodCB μ ℓ₀ w i c c' ℓ ℓ' pre r z cs := by
  simp only [Steps.oodCB, Doom.oodCB, andC_val, midCB_val, bind_val, step_val,
    oodSepC_val]

theorem glueCB_val (r : WhirStateT × List E) (z : List E) (y : E) (hy : List E)
    (g : List ℕ × E × List (List K)) (cs : List (ℕ × ℕ × Word)) :
    (Steps.glueCB μ ℓ₀ w i c c' ℓ ℓ' pre r z y hy g cs).val =
      Doom.glueCB μ ℓ₀ w i c c' ℓ ℓ' pre r z y hy g cs := by
  simp only [Steps.glueCB, Doom.glueCB, andC_val, quadOKB_val, oodCB_val, bind_val, step_val,
    violC_val]

theorem glueFinCB_val (r : WhirStateT × List E) (res : List E) (g : List ℕ × E × List (List K))
    (cs : List (ℕ × ℕ × Word)) :
    (Steps.glueFinCB μ ℓ₀ w i c ℓ pre r res g cs).val = Doom.glueFinCB μ ℓ₀ w i c ℓ pre r res g cs := by
  simp only [Steps.glueFinCB, Doom.glueFinCB, andC_val, andThen_val, afterFoldB_val, step_val]

theorem tailMidB_val (s : WhirStateT) (res : List E) (τ : List E) (n : ℕ) (ch : E)
    (quad : List E) :
    (Steps.tailMidB ℓ₀ w s res τ n ch quad).val = Doom.tailMidB ℓ₀ w s res τ n ch quad := by
  simp only [Steps.tailMidB, Doom.tailMidB, andThen_val, step_val]

theorem whirPreWithB_val (R : ℕ) (t : E) (pc : Word → Counted (List (Column μ)))
    (cs : List (ℕ × ℕ × Word)) :
    (Steps.whirPreWithB μ w R t pc cs).val = Doom.whirPreWithB μ w R t (fun W ↦ (pc W).val) cs := by
  simp only [Steps.whirPreWithB, Doom.whirPreWithB, andC_val, shapeOKB_val, bind_val, all_val,
    step_val]

theorem readInvB_val₂ (I : CInvB) :
    val₂ (Steps.readInvB I) = Doom.readInvB fun cs ↦ (I cs).val := by
  simp only [Steps.readInvB, Doom.readInvB, readB_val₂, bind_val, priced_val]

theorem readNInvB_val₂ (I : CInvB) : ∀ n,
    val₂ (Steps.readNInvB I n) = Doom.readNInvB (fun cs ↦ (I cs).val) n
  | 0 => noneB_val₂
  | n + 1 => by
    simp only [Steps.readNInvB, Doom.readNInvB, bindB_val₂, readInvB_val₂, noneB_val₂,
      readNInvB_val₂ I n]

theorem roundPolyInvB_val₂ (I : CInvB) :
    val₂ (Steps.roundPolyInvB I) = Doom.roundPolyInvB fun cs ↦ (I cs).val := by
  simp only [Steps.roundPolyInvB, Doom.roundPolyInvB, bindB_val₂, readInvB_val₂, readNInvB_val₂,
    noneB_val₂]

theorem oneInvB_val₂ (I : CInvB) :
    val₂ (Steps.oneInvB I) = Doom.oneInvB fun cs ↦ (I cs).val := by
  simp only [Steps.oneInvB, Doom.oneInvB, oneB_val₂]
  rfl

theorem foldRoundsB_val₂ (X : CInvB) : ∀ n s lf,
    val₂ (Steps.foldRoundsB μ ℓ₀ w i c ℓ pre X n s lf) =
      Doom.foldRoundsB μ ℓ₀ w i c ℓ pre (fun cs ↦ (X cs).val) n s lf
  | 0, _, _ => noneB_val₂
  | n + 1, s, lf => by
    simp only [Steps.foldRoundsB, Doom.foldRoundsB, bindB_val₂, sampleB_val₂, bind_val, priced_val,
      andC_val, foldMidB_val, roundPolyInvB_val₂, foldRoundsB_val₂ X n, step_val]

theorem tailB_val₂ (s : WhirStateT) (res : List E) : ∀ n τ x quad,
    val₂ (Steps.tailB ℓ₀ w s res n τ x quad) = Doom.tailB ℓ₀ w s res n τ x quad
  | 0, _, _, _ => noneB_val₂
  | n + 1, τ, x, quad => by
    simp only [Steps.tailB, Doom.tailB, bindB_val₂, sampleB_val₂, tailMidB_val, iteE_val₂,
      noneB_val₂, roundPolyInvB_val₂, tailB_val₂ s res n]

section Level

variable (level next : Whir.Level)

theorem midQueryB_val₂ (K : WhirStateT → List Ev → List Ev → Counted Bool)
    (r : WhirStateT × List E) (z : List E) (y : E) (hy : List E) :
    val₂ (Steps.midQueryB μ ℓ₀ w i c c' level next pre K r z y hy) =
      Doom.midQueryB μ ℓ₀ w i c c' level next pre (fun s ↦ val₂ (K s)) r z y hy := by
  simp only [Steps.midQueryB, Doom.midQueryB, bindB_val₂, noMoveB_val₂, bind_val, priced_val,
    glueCB_val, roundPolyInvB_val₂]

theorem midTailB_val₂ (K : WhirStateT → List Ev → List Ev → Counted Bool)
    (r : WhirStateT × List E) :
    val₂ (Steps.midTailB μ ℓ₀ w i c c' level next pre K r) =
      Doom.midTailB μ ℓ₀ w i c c' level next pre (fun s ↦ val₂ (K s)) r := by
  simp only [Steps.midTailB, Doom.midTailB, bindB_val₂, oneInvB_val₂, midCB_val, noMoveB_val₂,
    bind_val, priced_val, oodCB_val, readInvB_val₂, roundPolyInvB_val₂, andC_val, quadOKB_val,
    midQueryB_val₂]

theorem midB_val₂ (K : WhirStateT → List Ev → List Ev → Counted Bool) (s : WhirStateT) :
    val₂ (Steps.midB μ ℓ₀ w i c c' level next pre K s) =
      Doom.midB μ ℓ₀ w i c c' level next pre (fun s ↦ val₂ (K s)) s := by
  simp only [Steps.midB, Doom.midB, bindB_val₂, foldRoundsB_val₂, shapeOKB_val, midTailB_val₂]

theorem finQueryB_val₂ (r : WhirStateT × List E) (res : List E) :
    val₂ (Steps.finQueryB μ ℓ₀ w i c level pre r res) = Doom.finQueryB μ ℓ₀ w i c level pre r res := by
  simp only [Steps.finQueryB, Doom.finQueryB, bindB_val₂, noMoveB_val₂, bind_val, priced_val,
    glueFinCB_val, roundPolyInvB_val₂, tailB_val₂, noneB_val₂]

theorem finTailB_val₂ (r : WhirStateT × List E) :
    val₂ (Steps.finTailB μ ℓ₀ w i c level pre r) = Doom.finTailB μ ℓ₀ w i c level pre r := by
  simp only [Steps.finTailB, Doom.finTailB, bindB_val₂, readNInvB_val₂, afterFoldB_val,
    oneInvB_val₂, andThen_val, finQueryB_val₂]

theorem finB_val₂ (s : WhirStateT) :
    val₂ (Steps.finB μ ℓ₀ w i c level pre s) = Doom.finB μ ℓ₀ w i c level pre s := by
  simp only [Steps.finB, Doom.finB, bindB_val₂, foldRoundsB_val₂, shapeOKB_val, finTailB_val₂]

end Level

theorem levelsB_val₂ (cert : ℕ → Params.Cert) : ∀ levels i pre s,
    val₂ (Steps.levelsB μ ℓ₀ w cert levels i pre s) = Doom.levelsB μ ℓ₀ w cert levels i pre s
  | [], _, _, _ => noneB_val₂
  | [level], i, pre, s => finB_val₂ μ ℓ₀ w i (cert i) pre level s
  | level :: next :: rest, i, pre, s => by
    simp only [Steps.levelsB, Doom.levelsB, midB_val₂, levelsB_val₂ cert (next :: rest)]

theorem whirB_val₂ (R : ℕ) (t : E) : val₂ (Steps.whirB μ w R t) = Doom.whirB μ w R t := by
  funext h₀ l
  simp only [val₂_apply, Steps.whirB, Doom.whirB, bind_val]
  split
  · rename_i heq
    simp only [heq]
    rw [← val₂_apply, bindB_val₂]
    simp only [roundPolyInvB_val₂, whirPreWithB_val, candList_val, levelsB_val₂]
    rfl
  · rename_i heq
    rcases hl : Whir.ladder μ R with _ | ⟨_ | ⟨level, rest⟩⟩
    · rfl
    · rfl
    · exact absurd hl (heq level rest)

theorem stackedWithB_val₂ (R : ℕ) (claims : List StackClaim) (pc : Word → Counted (List (Column μ)))
    (tail : E → List Ev → List Ev → Counted Bool) :
    val₂ (Steps.stackedWithB μ R claims pc tail) =
      Doom.stackedWithB μ R claims (fun W ↦ (pc W).val) (fun ρ ↦ val₂ (tail ρ)) := by
  simp only [Steps.stackedWithB, Doom.stackedWithB, bindB_val₂, sampleB_val₂, bind_val, priced_val,
    whirPreWithB_val]

end
end Recursion.Steps
