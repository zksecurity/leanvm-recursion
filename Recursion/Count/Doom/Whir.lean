/-
  Recursion.Count.Doom.Whir

  The counted WHIR opening computes its doom.
-/

module

public import RecursionStatement.Count.Doom.Whir
public import Recursion.Count.Doom.Keccak
public import Recursion.Count.Doom.WhirList
public import Recursion.Count.Doom.WhirWeight

/-!
# The counted WHIR opening's values

Each counted definition of `RecursionStatement/Count/Doom/Whir.lean` computes the function of the
same name at its parts' values, the weight batched from the described claims `bc` at `bρ`
(`bW bc bρ`), on a state whose glued weights are described (`GluedD`): `foldInvB_val`, …,
`levelsB_val₂`, `whirB_val₂`, `stackedWithB_val₂`. The walk keeps the states described
(`Recursion/Count/Doom/WhirWeight.lean`).
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.LeanIsa
open Recursion.Doom VerifierProgram
open Recursion.Counted

@[expose] public section

theorem quadOKB_val (quad : List E) (σ : E) : (Steps.quadOKB quad σ).val = Doom.quadOKB quad σ :=
  rfl

theorem shapeOKB_val (i ht wd : ℕ) (cs : List (ℕ × ℕ × Word)) :
    (Steps.shapeOKB i ht wd cs).val = Doom.shapeOKB i ht wd cs := rfl

theorem gluePriced_val {α : Type} (s : WhirStateT) (a : α) : (gluePriced s a).val = a := rfl

variable (μ ℓ₀ : ℕ) (bc : List (SDesc × E)) (bρ : E) (i : ℕ) (c c' : Params.Cert) (ℓ ℓ' pre : ℕ)

theorem foldInvB_val {s : WhirStateT} {ds : List WDesc} (hs : GluedD s ds) (lf : List E)
    (cs : List (ℕ × ℕ × Word)) :
    (Steps.foldInvB μ ℓ₀ bc bρ i c ℓ pre s ds lf cs).val =
      Doom.foldInvB μ ℓ₀ (bW bc bρ) i c ℓ pre s lf cs := by
  simp only [Steps.foldInvB, Doom.foldInvB, andC_val, andThen_val, quadOKB_val, bind_val,
    listedOC_val, violC_val (hΦ := runWC_val bc bρ ℓ₀ hs), foldsNC_laneOIC]

theorem foldMidB_val {s : WhirStateT} {ds : List WDesc} (hs : GluedD s ds) (lf : List E) (ch : E)
    (cs : List (ℕ × ℕ × Word)) :
    (Steps.foldMidB μ ℓ₀ bc bρ i c ℓ pre s ds lf ch cs).val =
      Doom.foldMidB μ ℓ₀ (bW bc bρ) i c ℓ pre s lf ch cs := by
  simp only [Steps.foldMidB, Doom.foldMidB, andThen_val, bind_val, listedOC_val,
    violC_val (hΦ := fun r ↦ runWC_val bc bρ ℓ₀ hs (ch :: r)), foldsNC_laneOIC]

theorem afterFoldB_val {r : WhirStateT × List E} {ds : List WDesc} (hr : GluedD r.1 ds)
    (cs : List (ℕ × ℕ × Word)) :
    (Steps.afterFoldB μ ℓ₀ bc bρ i c ℓ pre r ds cs).val =
      Doom.afterFoldB μ ℓ₀ (bW bc bρ) i c ℓ pre r cs := by
  simp only [Steps.afterFoldB, Doom.afterFoldB, andC_val, foldInvB_val μ ℓ₀ bc bρ i c ℓ pre hr,
    shapeOKB_val, priced_val]

theorem midCB_val {r : WhirStateT × List E} {ds : List WDesc} (hr : GluedD r.1 ds)
    (cs : List (ℕ × ℕ × Word)) :
    (Steps.midCB μ ℓ₀ bc bρ i c c' ℓ ℓ' pre r ds cs).val =
      Doom.midCB μ ℓ₀ (bW bc bρ) i c c' ℓ ℓ' pre r cs := by
  simp only [Steps.midCB, Doom.midCB, bind_val, getLast?_val]
  split <;> (rename_i heq; simp only [heq, andThen_val, bind_val, priced_val,
    afterFoldB_val μ ℓ₀ bc bρ i c ℓ pre hr, step_val])

theorem oodCB_val {r : WhirStateT × List E} {ds : List WDesc} (hr : GluedD r.1 ds) (z : List E)
    (cs : List (ℕ × ℕ × Word)) :
    (Steps.oodCB μ ℓ₀ bc bρ i c c' ℓ ℓ' pre r ds z cs).val =
      Doom.oodCB μ ℓ₀ (bW bc bρ) i c c' ℓ ℓ' pre r z cs := by
  simp only [Steps.oodCB, Doom.oodCB, andC_val, midCB_val μ ℓ₀ bc bρ i c c' ℓ ℓ' pre hr, bind_val,
    priced_val, listedOC_val, oodSepC_val, laneOIC_fun]

theorem glueCB_val {r : WhirStateT × List E} {ds : List WDesc} (hr : GluedD r.1 ds) (z : List E)
    (y : E) (hy : List E) (g : List ℕ × E × List (List K)) (cs : List (ℕ × ℕ × Word)) :
    (Steps.glueCB μ ℓ₀ bc bρ i c c' ℓ ℓ' pre r ds z y hy g cs).val =
      Doom.glueCB μ ℓ₀ (bW bc bρ) i c c' ℓ ℓ' pre r z y hy g cs := by
  unfold Steps.glueCB Doom.glueCB
  rw [andC_val, andC_val, quadOKB_val, oodCB_val μ ℓ₀ bc bρ i c c' ℓ ℓ' pre hr, bind_val,
    bind_val, listedOC_val, gluePriced_val,
    violC_val (hΦ := runWC_val bc bρ ℓ₀ (gluedD_glueMid μ i hr z y hy g [])), laneOIC_fun]

theorem glueFinCB_val {r : WhirStateT × List E} {ds : List WDesc} (hr : GluedD r.1 ds)
    (res : List E) (g : List ℕ × E × List (List K)) (cs : List (ℕ × ℕ × Word)) :
    (Steps.glueFinCB μ ℓ₀ bc bρ i c ℓ pre r ds res g cs).val =
      Doom.glueFinCB μ ℓ₀ (bW bc bρ) i c ℓ pre r res g cs := by
  simp only [Steps.glueFinCB, Doom.glueFinCB, andC_val, andThen_val,
    afterFoldB_val μ ℓ₀ bc bρ i c ℓ pre hr, step_val, bind_val, gluePriced_val, sumCube_val,
    priced_val, runWC_val bc bρ ℓ₀ (gluedD_glueFin μ i hr g []), Counted.getD, resMsg]
  rfl

theorem tailMidB_val {s : WhirStateT} {ds : List WDesc} (hs : GluedD s ds) (res : List E)
    (τ : List E) (n : ℕ) (ch : E) (quad : List E) :
    (Steps.tailMidB ℓ₀ bc bρ s ds res τ n ch quad).val =
      Doom.tailMidB ℓ₀ (bW bc bρ) s res τ n ch quad := by
  simp only [Steps.tailMidB, Doom.tailMidB, andThen_val, bind_val, step_val]
  rw [wClaimSumC_val (fun r ↦ runWC_val bc bρ ℓ₀ hs ((τ ++ [ch]) ++ r))
    (g' := tailMsg (τ ++ [ch]) res n) ?_]
  intro u _
  simp only [bind_val, priced_val, tailFoldC_val, tailMsg]

theorem whirPreWithB_val (R : ℕ) (t : E) (pc : Word → Counted (List (Column μ)))
    (cs : List (ℕ × ℕ × Word)) :
    (Steps.whirPreWithB μ bc bρ R t pc cs).val =
      Doom.whirPreWithB μ (bW bc bρ) R t (fun W ↦ (pc W).val) cs := by
  simp only [Steps.whirPreWithB, Doom.whirPreWithB, andC_val, shapeOKB_val, bind_val, all_val,
    notC_val, stackHoldsC_val]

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

theorem foldRoundsB_val₂ (X : CInvB) (ds : List WDesc) : ∀ n s lf, GluedD s ds →
    val₂ (Steps.foldRoundsB μ ℓ₀ bc bρ i c ℓ pre X ds n s lf) =
      Doom.foldRoundsB μ ℓ₀ (bW bc bρ) i c ℓ pre (fun cs ↦ (X cs).val) n s lf
  | 0, _, _, _ => noneB_val₂
  | n + 1, s, lf, hs => by
    have ih : ∀ ch quad, val₂ (Steps.foldRoundsB μ ℓ₀ bc bρ i c ℓ pre X ds n
        { s with target := polyEval s.quad ch, quad := quad, folds := s.folds ++ [ch] }
        (lf ++ [ch])) = Doom.foldRoundsB μ ℓ₀ (bW bc bρ) i c ℓ pre (fun cs ↦ (X cs).val) n
        { s with target := polyEval s.quad ch, quad := quad, folds := s.folds ++ [ch] }
        (lf ++ [ch]) := fun ch quad ↦
      foldRoundsB_val₂ X ds n
        { s with target := polyEval s.quad ch, quad := quad, folds := s.folds ++ [ch] }
        (lf ++ [ch]) hs
    simp only [Steps.foldRoundsB, Doom.foldRoundsB, bindB_val₂, sampleB_val₂, bind_val, priced_val,
      andC_val, foldMidB_val μ ℓ₀ bc bρ i c ℓ pre hs, roundPolyInvB_val₂, ih]

theorem tailB_val₂ {s : WhirStateT} {ds : List WDesc} (hs : GluedD s ds) (res : List E) :
    ∀ n τ x quad,
    val₂ (Steps.tailB ℓ₀ bc bρ s ds res n τ x quad) = Doom.tailB ℓ₀ (bW bc bρ) s res n τ x quad
  | 0, _, _, _ => noneB_val₂
  | n + 1, τ, x, quad => by
    simp only [Steps.tailB, Doom.tailB, bindB_val₂, sampleB_val₂, tailMidB_val ℓ₀ bc bρ hs,
      iteE_val₂, noneB_val₂, roundPolyInvB_val₂, tailB_val₂ hs res n]

section Level

variable (level next : Whir.Level)

theorem midQueryB_val₂ {Kc : WhirStateT → List WDesc → List Ev → List Ev → Counted Bool}
    {K' : WhirStateT → List Ev → List Ev → Bool} (hK : ∀ s ds, GluedD s ds → val₂ (Kc s ds) = K' s)
    {r : WhirStateT × List E} {ds : List WDesc} (hr : GluedD r.1 ds) (z : List E) (y : E)
    (hy : List E) :
    val₂ (Steps.midQueryB μ ℓ₀ bc bρ i c c' level next pre Kc r ds z y hy) =
      Doom.midQueryB μ ℓ₀ (bW bc bρ) i c c' level next pre K' r z y hy := by
  have hK' : ∀ (g : List ℕ × E × List (List K)) hq,
      val₂ (Kc (glueMid μ i r z y hy g.1 g.2.1 g.2.2 hq) (Steps.midDescs μ r ds z g)) =
        K' (glueMid μ i r z y hy g.1 g.2.1 g.2.2 hq) := fun g hq ↦
    hK _ _ (gluedD_glueMid μ i hr z y hy g hq)
  simp only [Steps.midQueryB, Doom.midQueryB, bindB_val₂, noMoveB_val₂, bind_val, priced_val,
    glueCB_val μ ℓ₀ bc bρ i c c' _ _ pre hr, roundPolyInvB_val₂, hK']

theorem midTailB_val₂ {Kc : WhirStateT → List WDesc → List Ev → List Ev → Counted Bool}
    {K' : WhirStateT → List Ev → List Ev → Bool} (hK : ∀ s ds, GluedD s ds → val₂ (Kc s ds) = K' s)
    {r : WhirStateT × List E} {ds : List WDesc} (hr : GluedD r.1 ds) :
    val₂ (Steps.midTailB μ ℓ₀ bc bρ i c c' level next pre Kc r ds) =
      Doom.midTailB μ ℓ₀ (bW bc bρ) i c c' level next pre K' r := by
  simp only [Steps.midTailB, Doom.midTailB, bindB_val₂, oneInvB_val₂,
    midCB_val μ ℓ₀ bc bρ i c c' _ _ pre hr, noMoveB_val₂, bind_val, priced_val,
    oodCB_val μ ℓ₀ bc bρ i c c' _ _ pre hr, readInvB_val₂, roundPolyInvB_val₂, andC_val,
    quadOKB_val, midQueryB_val₂ μ ℓ₀ bc bρ i c c' pre level next hK hr]

theorem midB_val₂ {Kc : WhirStateT → List WDesc → List Ev → List Ev → Counted Bool}
    {K' : WhirStateT → List Ev → List Ev → Bool} (hK : ∀ s ds, GluedD s ds → val₂ (Kc s ds) = K' s)
    {s : WhirStateT} {ds : List WDesc} (hs : GluedD s ds) :
    val₂ (Steps.midB μ ℓ₀ bc bρ i c c' level next pre Kc s ds) =
      Doom.midB μ ℓ₀ (bW bc bρ) i c c' level next pre K' s := by
  unfold Steps.midB Doom.midB
  rw [bindB_val₂_of _ _ fun l a l₁ l₂ h ↦
    midTailB_val₂ μ ℓ₀ bc bρ i c c' pre level next hK (gluedD_foldRoundsT hs h),
    foldRoundsB_val₂ μ ℓ₀ bc bρ i c _ pre _ ds _ _ _ hs]
  rfl

theorem finQueryB_val₂ {r : WhirStateT × List E} {ds : List WDesc} (hr : GluedD r.1 ds)
    (res : List E) :
    val₂ (Steps.finQueryB μ ℓ₀ bc bρ i c level pre r ds res) =
      Doom.finQueryB μ ℓ₀ (bW bc bρ) i c level pre r res := by
  have ht : ∀ (g : List ℕ × E × List (List K)) hq, val₂ (Steps.tailB ℓ₀ bc bρ
      (glueFin μ i r g.1 g.2.1 g.2.2 hq) (Steps.finDescs μ r ds g) res (μ - r.1.folds.length) []
      (glueFin μ i r g.1 g.2.1 g.2.2 hq).target (glueFin μ i r g.1 g.2.1 g.2.2 hq).quad) =
      Doom.tailB ℓ₀ (bW bc bρ) (glueFin μ i r g.1 g.2.1 g.2.2 hq) res (μ - r.1.folds.length) []
        (glueFin μ i r g.1 g.2.1 g.2.2 hq).target (glueFin μ i r g.1 g.2.1 g.2.2 hq).quad :=
    fun g hq ↦ tailB_val₂ ℓ₀ bc bρ (gluedD_glueFin μ i hr g hq) res _ _ _ _
  simp only [Steps.finQueryB, Doom.finQueryB, bindB_val₂, noMoveB_val₂, bind_val, priced_val,
    glueFinCB_val μ ℓ₀ bc bρ i c _ pre hr, roundPolyInvB_val₂, ht, noneB_val₂]

theorem finTailB_val₂ {r : WhirStateT × List E} {ds : List WDesc} (hr : GluedD r.1 ds) :
    val₂ (Steps.finTailB μ ℓ₀ bc bρ i c level pre r ds) =
      Doom.finTailB μ ℓ₀ (bW bc bρ) i c level pre r := by
  simp only [Steps.finTailB, Doom.finTailB, bindB_val₂, readNInvB_val₂,
    afterFoldB_val μ ℓ₀ bc bρ i c _ pre hr, oneInvB_val₂, andThen_val,
    finQueryB_val₂ μ ℓ₀ bc bρ i c pre level hr]

theorem finB_val₂ {s : WhirStateT} {ds : List WDesc} (hs : GluedD s ds) :
    val₂ (Steps.finB μ ℓ₀ bc bρ i c level pre s ds) =
      Doom.finB μ ℓ₀ (bW bc bρ) i c level pre s := by
  unfold Steps.finB Doom.finB
  rw [bindB_val₂_of _ _ fun l a l₁ l₂ h ↦
    finTailB_val₂ μ ℓ₀ bc bρ i c pre level (gluedD_foldRoundsT hs h),
    foldRoundsB_val₂ μ ℓ₀ bc bρ i c _ pre _ ds _ _ _ hs]
  rfl

end Level

theorem levelsB_val₂ (cert : ℕ → Params.Cert) : ∀ levels i pre s ds, GluedD s ds →
    val₂ (Steps.levelsB μ ℓ₀ bc bρ cert levels i pre s ds) =
      Doom.levelsB μ ℓ₀ (bW bc bρ) cert levels i pre s
  | [], _, _, _, _, _ => noneB_val₂
  | [level], i, pre, _, _, hs => finB_val₂ μ ℓ₀ bc bρ i (cert i) pre level hs
  | level :: next :: rest, i, pre, _, _, hs =>
    midB_val₂ μ ℓ₀ bc bρ i (cert i) (cert (i + 1)) pre level next
      (fun s' ds' h ↦ levelsB_val₂ cert (next :: rest) (i + 1) (pre + level.fold) s' ds' h) hs

theorem whirB_val₂ (R : ℕ) (t : E) :
    val₂ (Steps.whirB μ bc bρ R t) = Doom.whirB μ (bW bc bρ) R t := by
  funext h₀ l
  simp only [val₂_apply, Steps.whirB, Doom.whirB, bind_val]
  split
  · rename_i level rest heq
    simp only [heq]
    rw [← val₂_apply, bindB_val₂]
    have hl : ∀ quad, val₂ (Steps.levelsB μ laneBits bc bρ (Params.certOf μ R) (level :: rest) 0 0
        ⟨t, quad, [], []⟩ []) = Doom.levelsB μ laneBits (bW bc bρ) (Params.certOf μ R)
          (level :: rest) 0 0 ⟨t, quad, [], []⟩ := fun quad ↦
      levelsB_val₂ μ laneBits bc bρ _ _ 0 0 _ [] rfl
    simp only [roundPolyInvB_val₂, whirPreWithB_val, candList_val, hl]
    rfl
  · rename_i heq
    rcases hl : Whir.ladder μ R with _ | ⟨_ | ⟨level, rest⟩⟩
    · rfl
    · rfl
    · exact absurd hl (heq level rest)

theorem stackedWithB_val₂ (R : ℕ) (claims : List (SDesc × E))
    (pc : Word → Counted (List (Column μ))) (tail : E → List Ev → List Ev → Counted Bool) :
    val₂ (Steps.stackedWithB μ R claims pc tail) =
      Doom.stackedWithB μ R (claims.map SDesc.claim) (fun W ↦ (pc W).val)
        (fun ρ ↦ val₂ (tail ρ)) := by
  simp only [Steps.stackedWithB, Doom.stackedWithB, bindB_val₂, sampleB_val₂, bind_val, priced_val,
    whirPreWithB_val, batchedTC_val]
  rfl

end
end Recursion.Steps
