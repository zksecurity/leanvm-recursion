/-
  Recursion.Count.Doom.WhirCost

  The counted WHIR opening and the stacked opening within their constants.
-/

module

public import Recursion.Count.Doom.Whir
public import Recursion.Count.Doom.KeccakCost
public import Recursion.Count.Doom.WhirList
public import Recursion.Count.Doom.WhirWeight
public import Recursion.Count.WhirShapes
public import Recursion.Count.Doom.Walks

/-!
# The WHIR opening's steps

A commitment invariant is read at the history's commitments (`InvWithin`). The weights are
counted from their descriptions: on at most `551` described claims (`BcFits`), a state of at most
`48` folds and `16` glued claims, and at most `35` coordinates, the running weight is within
`whirWPrice` (`runWC_le_whirW`). The walk keeps a state's sizes within the room its remaining
levels leave (`Room`): at most `8` levels, each folding at most `6` variables and gluing at most
two claims, at most `256` queries a level (`LeanVM.Wire.ladder_wire`, `queryFrag_length`). The
level invariants read at most three of a level's list tests, each within
`whirListPrice N Lw whirWPrice` at a `WhirLevelOk` level folding at most `6` variables
(`violC_level_le`, `oodSepC_level_le`), `GlueFinC`'s sum within `glueSumPrice` and `TailMid`
within `tailClaimPrice`; the stack's invariant reads the stack's candidates and a stack claim on
each, within `N + Cand + M·(holdPrice + 2) + 4`. All are within `WI = whirInv N Lw Cand M`, and the
reads that check them within `RI = 2N + 3 + WI`. Every level of an admissible ladder is such a
level (`whirShapeOkB_of_admissible`). Each definition of
`RecursionStatement/Count/Doom/Whir.lean` is within `RI + j·S`; the levels recurse through the
next level's commitment, an event, and keep their constant `RI + 16·S`.
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.LeanIsa
open Recursion.Doom VerifierProgram
open Recursion.Counted

@[expose] public section

variable {N Lw : ℕ}

/-- **A commitment invariant within `C` steps** at the commitments of every good history. -/
def InvWithin (N Lw C : ℕ) (I : CInvB) : Prop :=
  ∀ h, GoodHist N Lw h → (I (commits h)).steps ≤ C

theorem length_commits_le : ∀ h : List Ev, (commits h).length ≤ h.length
  | [] => le_refl _
  | e :: es => by
    have := length_commits_le es
    cases e <;> simp only [commits, List.length_cons] <;> omega

theorem InvWithin.mono {I : CInvB} {C C' : ℕ} (h : InvWithin N Lw C I) (hC : C ≤ C') :
    InvWithin N Lw C' I := fun x hx ↦ (h x hx).trans hC

/-! ## The sizes along the walk -/

/-- **A state's room**, `k` levels on: its folds, glued claims and descriptions within what the
remaining levels leave, each description fitting. -/
structure Room (s : WhirStateT) (ds : List WDesc) (k : ℕ) : Prop where
  quad : s.quad.length ≤ 5
  folds : s.folds.length + 6 * k ≤ 48
  glued : s.glued.length + 2 * k ≤ 16
  descs : ds.length + 2 * k ≤ 16
  fits : ∀ d ∈ ds, d.Fits

theorem fits_midDescs {μ : ℕ} (hμ : μ ≤ 30) {r : WhirStateT × List E} {ds : List WDesc}
    (hds : ∀ d ∈ ds, d.Fits) (z : List E) {g : List ℕ × E × List (List K)}
    (hq : g.1.length ≤ 256) : ∀ d ∈ Steps.midDescs μ r ds z g, d.Fits := by
  intro d hd
  simp only [Steps.midDescs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with hd | rfl | rfl
  · exact hds d hd
  · trivial
  · exact ⟨by omega, hq⟩

theorem fits_finDescs {μ : ℕ} (hμ : μ ≤ 30) {r : WhirStateT × List E} {ds : List WDesc}
    (hds : ∀ d ∈ ds, d.Fits) {g : List ℕ × E × List (List K)} (hq : g.1.length ≤ 256) :
    ∀ d ∈ Steps.finDescs μ r ds g, d.Fits := by
  intro d hd
  simp only [Steps.finDescs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with hd | rfl
  · exact hds d hd
  · exact ⟨by omega, hq⟩

theorem glueMid_folds (μ i : ℕ) (r : WhirStateT × List E) (z : List E) (y : E) (hy : List E)
    (g : List ℕ × E × List (List K)) (hq : List E) :
    (glueMid μ i r z y hy g.1 g.2.1 g.2.2 hq).folds = r.1.folds := glueT_folds _ _ _

theorem glueMid_glued (μ i : ℕ) (r : WhirStateT × List E) (z : List E) (y : E) (hy : List E)
    (g : List ℕ × E × List (List K)) (hq : List E) :
    (glueMid μ i r z y hy g.1 g.2.1 g.2.2 hq).glued.length = r.1.glued.length + 2 :=
  glueT_glued_length _ _ _

theorem glueT_quad (lam : E) : ∀ (pending : List (E × List E × (List E → E))) (s : WhirStateT),
    (glueT lam s pending).quad.length ≤ s.quad.length := by
  intro pending s
  unfold glueT
  generalize (1 : E) = x
  induction pending generalizing s x with
  | nil => exact le_rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    refine (ih _ _).trans ?_
    simp only [List.length_zipWith]
    omega

theorem glueMid_quad (μ i : ℕ) (r : WhirStateT × List E) (z : List E) (y : E) (hy : List E)
    (g : List ℕ × E × List (List K)) (hq : List E) :
    (glueMid μ i r z y hy g.1 g.2.1 g.2.2 hq).quad.length ≤ r.1.quad.length := glueT_quad _ _ _

theorem glueFin_quad (μ i : ℕ) (r : WhirStateT × List E) (g : List ℕ × E × List (List K))
    (hq : List E) : (glueFin μ i r g.1 g.2.1 g.2.2 hq).quad.length ≤ r.1.quad.length :=
  glueT_quad _ _ _

theorem glueFin_folds (μ i : ℕ) (r : WhirStateT × List E) (g : List ℕ × E × List (List K))
    (hq : List E) : (glueFin μ i r g.1 g.2.1 g.2.2 hq).folds = r.1.folds := glueT_folds _ _ _

theorem glueFin_glued (μ i : ℕ) (r : WhirStateT × List E) (g : List ℕ × E × List (List K))
    (hq : List E) : (glueFin μ i r g.1 g.2.1 g.2.2 hq).glued.length = r.1.glued.length + 1 :=
  glueT_glued_length _ _ _

/-! ## The level invariants -/

section Inv

variable (μ ℓ₀ : ℕ) (bc : List (SDesc × E)) (bρ : E) (i : ℕ) (c c' : Params.Cert) (ℓ ℓ' pre : ℕ)

theorem andC_steps_le_of (a b : Counted Bool) {A B : ℕ} (ha : a.steps ≤ A)
    (hb : a.val = true → b.steps ≤ B) : (Steps.andC a b).steps ≤ A + B + 1 := by
  simp only [Steps.andC, bind_steps]
  split
  · have := hb (by assumption); omega
  · simp only [step_steps]; omega

theorem andThen_steps_le_of (n : ℕ) (a : Bool) (b : Counted Bool) {B : ℕ}
    (hb : a = true → b.steps ≤ B) : (Steps.andThen n a b).steps ≤ n + B + 1 := by
  cases a
  · simp [Steps.andThen]
  · have := hb rfl; simp only [Steps.andThen, bind_steps, tick_steps, ↓reduceIte]; omega

theorem wordOf_rows_of {cs : List (ℕ × ℕ × Word)} (hW : ∀ c ∈ cs, ∀ v, (c.2.2 v).length ≤ Lw)
    (i : ℕ) : ∀ v, (wordOf cs i v).length ≤ Lw := by
  intro v
  unfold wordOf
  rcases hc : cs[i]? with _ | c
  · simp
  · simp only [Option.map_some, Option.getD_some]
    exact hW c (List.mem_of_getElem? hc) v

theorem wordOf_rows {h : List Ev} (hg : GoodHist N Lw h) (i : ℕ) :
    ∀ v, (wordOf (commits h) i v).length ≤ Lw := by
  intro v
  unfold wordOf
  rcases hc : (commits h)[i]? with _ | c
  · simp
  · simp only [Option.map_some, Option.getD_some]
    exact hg.2.1 c (List.mem_of_getElem? hc) v

variable {bc} (hbc : BcFits bc) {c c' ℓ ℓ'} (hc : WhirLevelOk c) (hℓ : ℓ ≤ 6)
  {cs : List (ℕ × ℕ × Word)} (hN : cs.length ≤ N) (hW : ∀ c ∈ cs, ∀ v, (c.2.2 v).length ≤ Lw)
include hbc hc hℓ hN hW

theorem foldInvB_steps {s : WhirStateT} {ds : List WDesc} (hF : s.folds.length ≤ 48)
    (hD : ds.length ≤ 16) (hds : ∀ d ∈ ds, d.Fits) (lf : List E) :
    (Steps.foldInvB μ ℓ₀ bc bρ i c ℓ pre s ds lf cs).steps ≤
      whirListPrice N Lw whirWPrice + 90 := by
  unfold Steps.foldInvB
  have := lenTest_le lf ℓ
  have := lenTest_le_length s.folds (pre + ℓ)
  refine (andC_steps_le_of _ _ (A := lenTest lf ℓ + lenTest s.folds (pre + ℓ) + 6 + 20 + 1)
    (B := whirListPrice N Lw whirWPrice + 1) ?_ fun hg ↦ ?_).trans (by omega)
  · refine (andThen_steps_le _ _ _).trans ?_
    simp only [Steps.quadOKB, priced_steps, le_refl]
  · simp only [andThen_val, Bool.and_eq_true, decide_eq_true_eq] at hg
    simp only [bind_steps]
    have hκ : c.κ ≤ 28 := by have := hc.2.2.2.2.1; omega
    have := violC_level_le hc (listedOC i cs (2 ^ (c.κ + c.R))).val (m := ℓ - lf.length) lf
      (by omega) i cs hN (wordOf_rows_of hW i) (W := whirWPrice)
      (fun p hp ↦ runWC_le_whirW hbc bρ ℓ₀ hF hD hds (x := p) (by omega)) s.target
    have := listedOC_steps_le i cs (n := 2 ^ (c.κ + c.R)) (pow_le_pow_two hc.2.2.2.2.1) hN
      (wordOf_rows_of hW i)
    have : whirListPrice N Lw whirWPrice = listedPrice N Lw + whirTestPrice N Lw whirWPrice := rfl
    omega

theorem foldMidB_steps {s : WhirStateT} {ds : List WDesc} (hF : s.folds.length ≤ 48)
    (hD : ds.length ≤ 16) (hds : ∀ d ∈ ds, d.Fits) (lf : List E) (ch : E) :
    (Steps.foldMidB μ ℓ₀ bc bρ i c ℓ pre s ds lf ch cs).steps ≤
      whirListPrice N Lw whirWPrice + 70 := by
  unfold Steps.foldMidB
  have := lenTest_le lf ℓ
  have := lenTest_le_length s.folds (pre + ℓ)
  refine (andThen_steps_le_of _ _ _ (B := whirListPrice N Lw whirWPrice + 1) fun hg ↦ ?_).trans
    (by omega)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  simp only [bind_steps]
  have hκ : c.κ ≤ 28 := by have := hc.2.2.2.2.1; omega
  have := violC_level_le hc (listedOC i cs (2 ^ (c.κ + c.R))).val (m := ℓ - (lf.length + 1))
    (lf ++ [ch]) (by simp only [List.length_append, List.length_singleton]; omega) i cs hN
    (wordOf_rows_of hW i) (W := whirWPrice)
    (fun p hp ↦ runWC_le_whirW hbc bρ ℓ₀ hF hD hds (x := ch :: p)
      (by simp only [List.length_cons]; omega)) (polyEval s.quad ch)
  have := listedOC_steps_le i cs (n := 2 ^ (c.κ + c.R)) (pow_le_pow_two hc.2.2.2.2.1) hN
    (wordOf_rows_of hW i)
  have : whirListPrice N Lw whirWPrice = listedPrice N Lw + whirTestPrice N Lw whirWPrice := rfl
  omega

theorem afterFoldB_steps {r : WhirStateT × List E} {ds : List WDesc} (hF : r.1.folds.length ≤ 48)
    (hD : ds.length ≤ 16) (hds : ∀ d ∈ ds, d.Fits) :
    (Steps.afterFoldB μ ℓ₀ bc bρ i c ℓ pre r ds cs).steps ≤
      whirListPrice N Lw whirWPrice + 2 * cs.length + 110 := by
  unfold Steps.afterFoldB
  have := andC_steps_le (Steps.andC (Steps.foldInvB μ ℓ₀ bc bρ i c ℓ pre r.1 ds r.2 cs)
      (Steps.shapeOKB i (c.κ + c.R) (wdOf i ℓ) cs))
      (priced (lenTest r.2 ℓ) (decide (r.2.length = ℓ)))
  have := andC_steps_le (Steps.foldInvB μ ℓ₀ bc bρ i c ℓ pre r.1 ds r.2 cs)
      (Steps.shapeOKB i (c.κ + c.R) (wdOf i ℓ) cs)
  have := foldInvB_steps μ ℓ₀ bρ i pre hbc hc hℓ hN hW hF hD hds r.2
  have := lenTest_le_length cs (i + 1)
  have := lenTest_le r.2 ℓ
  simp only [Steps.shapeOKB, priced_steps] at *
  omega

theorem midCB_steps (hl' : ℓ' ≤ 6) {r : WhirStateT × List E} {ds : List WDesc}
    (hF : r.1.folds.length ≤ 48) (hD : ds.length ≤ 16) (hds : ∀ d ∈ ds, d.Fits) :
    (Steps.midCB μ ℓ₀ bc bρ i c c' ℓ ℓ' pre r ds cs).steps ≤
      4 * cs.length + 130 + whirListPrice N Lw whirWPrice := by
  unfold Steps.midCB
  simp only [bind_steps, getLast?_steps]
  split
  · simp only [Steps.andThen, bind_steps, tick]
    have := afterFoldB_steps (N := N) μ ℓ₀ bρ i pre hbc hc hℓ (cs := cs.dropLast)
      (by rw [List.length_dropLast]; omega)
      (fun c hc v ↦ hW c ((List.dropLast_sublist cs).subset hc) v) hF hD hds
    have := List.length_dropLast (xs := cs)
    split
    · simp only [bind_steps, priced_steps, priced_val]; omega
    · simp only [step_steps]; omega
  · simp only [step_steps]; omega

variable (hc' : WhirLevelOk c') (hℓ' : ℓ' ≤ 6)
include hc' hℓ'

theorem oodCB_steps {r : WhirStateT × List E} {ds : List WDesc} (hF : r.1.folds.length ≤ 48)
    (hD : ds.length ≤ 16) (hds : ∀ d ∈ ds, d.Fits) (z : List E) :
    (Steps.oodCB μ ℓ₀ bc bρ i c c' ℓ ℓ' pre r ds z cs).steps ≤
      4 * cs.length + 170 + 2 * whirListPrice N Lw whirWPrice := by
  unfold Steps.oodCB
  have := andC_steps_le (Steps.andC (Steps.midCB μ ℓ₀ bc bρ i c c' ℓ ℓ' pre r ds cs)
      (priced (lenTest z c.κ) (decide (z.length = c.κ)))) (do
    let Λ ← listedOC (i + 1) cs (2 ^ (c'.κ + c'.R))
    Steps.oodSepC c' Λ ℓ' (laneOIC (i + 1) cs) z)
  have := andC_steps_le (Steps.midCB μ ℓ₀ bc bρ i c c' ℓ ℓ' pre r ds cs)
    (priced (lenTest z c.κ) (decide (z.length = c.κ)))
  have := midCB_steps μ ℓ₀ bρ i pre hbc hc hℓ hN hW (c' := c') hℓ' hF hD hds
  have := lenTest_le z c.κ
  have hκ : c.κ ≤ 28 := by have := hc.2.2.2.2.1; omega
  have := oodSepC_level_le hc' (listedOC (i + 1) cs (2 ^ (c'.κ + c'.R))).val hℓ' (i + 1) cs hN
    (wordOf_rows_of hW (i + 1)) z whirWPrice
  have := listedOC_steps_le (i + 1) cs (n := 2 ^ (c'.κ + c'.R)) (pow_le_pow_two hc'.2.2.2.2.1) hN
    (wordOf_rows_of hW (i + 1))
  have : whirListPrice N Lw whirWPrice = listedPrice N Lw + whirTestPrice N Lw whirWPrice := rfl
  simp only [bind_steps, priced_steps] at *
  omega

theorem glueCB_steps (hμ : μ ≤ 30) {r : WhirStateT × List E} {ds : List WDesc}
    (hF : r.1.folds.length ≤ 48) (hG : r.1.glued.length ≤ 14) (hD : ds.length ≤ 14)
    (hds : ∀ d ∈ ds, d.Fits) (z : List E) (y : E) (hy : List E) {g : List ℕ × E × List (List K)}
    (hq : g.1.length ≤ 256) :
    (Steps.glueCB μ ℓ₀ bc bρ i c c' ℓ ℓ' pre r ds z y hy g cs).steps ≤
      4 * cs.length + 250 + 3 * whirListPrice N Lw whirWPrice := by
  unfold Steps.glueCB
  have := andC_steps_le (Steps.andC (Steps.quadOKB hy y)
    (Steps.oodCB μ ℓ₀ bc bρ i c c' ℓ ℓ' pre r ds z cs)) (do
    let Λ ← listedOC (i + 1) cs (2 ^ (c'.κ + c'.R))
    let st ← Steps.gluePriced r.1 (glueMid μ i r z y hy g.1 g.2.1 g.2.2 [])
    Steps.violC c' Λ ℓ' (laneOIC (i + 1) cs) (runWC bc bρ ℓ₀ st (Steps.midDescs μ r ds z g))
      st.target)
  have := andC_steps_le (Steps.quadOKB hy y) (Steps.oodCB μ ℓ₀ bc bρ i c c' ℓ ℓ' pre r ds z cs)
  have := oodCB_steps μ ℓ₀ bρ i pre hbc hc hℓ hN hW hc' hℓ' hF (by omega) hds z
  have hκ : c'.κ ≤ 28 := by have := hc'.2.2.2.2.1; omega
  have hfo := glueMid_folds μ i r z y hy g []
  have := violC_level_le hc' (listedOC (i + 1) cs (2 ^ (c'.κ + c'.R))).val (m := ℓ') []
    (by simpa using hℓ') (i + 1) cs hN (wordOf_rows_of hW (i + 1)) (W := whirWPrice)
    (fun p hp ↦ runWC_le_whirW hbc bρ ℓ₀ (s := glueMid μ i r z y hy g.1 g.2.1 g.2.2 [])
      (ds := Steps.midDescs μ r ds z g) (by rw [hfo]; exact hF)
      (by simp only [Steps.midDescs, List.length_append, List.length_cons, List.length_nil]; omega)
      (fits_midDescs hμ (r := r) hds z hq) (x := p) (by omega))
    (glueMid μ i r z y hy g.1 g.2.1 g.2.2 []).target
  simp only [foldsNC] at this
  have := listedOC_steps_le (i + 1) cs (n := 2 ^ (c'.κ + c'.R)) (pow_le_pow_two hc'.2.2.2.2.1) hN
    (wordOf_rows_of hW (i + 1))
  have : whirListPrice N Lw whirWPrice = listedPrice N Lw + whirTestPrice N Lw whirWPrice := rfl
  simp only [Steps.quadOKB, Steps.gluePriced, bind_steps, priced_steps, priced_val] at *
  omega

omit hc' hℓ'

theorem glueFinCB_steps (hμ : μ ≤ 30) {r : WhirStateT × List E} {ds : List WDesc}
    (hF : r.1.folds.length ≤ 48) (hG : r.1.glued.length ≤ 15) (hD : ds.length ≤ 15)
    (hds : ∀ d ∈ ds, d.Fits) (res : List E) {g : List ℕ × E × List (List K)}
    (hq : g.1.length ≤ 256) :
    (Steps.glueFinCB μ ℓ₀ bc bρ i c ℓ pre r ds res g cs).steps ≤
      whirListPrice N Lw whirWPrice + 2 * cs.length + 2 ^ 30 + 200 + glueSumPrice := by
  unfold Steps.glueFinCB
  have hA := (andThen_steps_le (r.1.folds.length + μ + 4 + lenTest res (2 ^ (μ - r.1.folds.length)))
    (decide (res.length = 2 ^ (μ - r.1.folds.length)))
    (Steps.afterFoldB μ ℓ₀ bc bρ i c ℓ pre r ds cs)).trans (Nat.add_le_add_right
      (Nat.add_le_add_left (afterFoldB_steps μ ℓ₀ bρ i pre hbc hc hℓ hN hW hF (by omega) hds) _) 1)
  have hp : 2 ^ (μ - r.1.folds.length) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have := lenTest_le res (2 ^ (μ - r.1.folds.length))
  refine (andC_steps_le_of _ _ hA (B := glueSumPrice) fun hg ↦ ?_).trans (by omega)
  simp only [andThen_val, Bool.and_eq_true, decide_eq_true_eq] at hg
  have hres : res.length ≤ 2 ^ 30 := by
    rw [hg.1]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hκ : c.κ ≤ 28 := by have := hc.2.2.2.2.1; omega
  have hfo := glueFin_folds μ i r g []
  have hs := sumCube_steps_le (m := c.κ) (B := 29 + whirWPrice + 57 + (2 ^ 30 + 1) + 2)
    (f := fun x ↦ do
      let p ← priced (c.κ + 1) (bitsL x)
      let a ← runWC bc bρ ℓ₀ (glueFin μ i r g.1 g.2.1 g.2.2 []) (Steps.finDescs μ r ds g) p
      let j ← priced (2 * c.κ + 1) (bitsToNat x)
      let b ← Counted.getD res j 0
      priced 2 (a * b)) fun x ↦ by
    have := runWC_le_whirW hbc bρ ℓ₀ (s := glueFin μ i r g.1 g.2.1 g.2.2 [])
      (ds := Steps.finDescs μ r ds g) (by rw [hfo]; exact hF)
      (by simp only [Steps.finDescs, List.length_append, List.length_cons, List.length_nil]; omega)
      (fits_finDescs hμ hds hq) (x := bitsL x) (by simp [bitsL]; omega)
    have := getD_steps_le res (bitsToNat x) 0
    simp only [bind_steps, priced_steps, priced_val]
    omega
  have : 2 ^ c.κ * (29 + whirWPrice + 57 + (2 ^ 30 + 1) + 2 + 1) ≤
      2 ^ 28 * (29 + whirWPrice + 57 + (2 ^ 30 + 1) + 2 + 1) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hκ)
  have hY := hs.trans (Nat.add_le_add_right this 1)
  clear hs this hres hg hA hp
  simp only [Steps.gluePriced, bind_steps, priced_steps, priced_val, step_steps]
  refine (Nat.add_le_add (Nat.add_le_add_right hG 40) (Nat.add_le_add_right hY 1)).trans ?_
  clear hY
  unfold glueSumPrice
  generalize 2 ^ 28 * (29 + whirWPrice + 57 + (2 ^ 30 + 1) + 2 + 1) = X
  omega

omit hc hℓ hN hW

theorem tailMidB_steps {s : WhirStateT} {ds : List WDesc} (hF : s.folds.length ≤ 48)
    (hD : ds.length ≤ 16) (hds : ∀ d ∈ ds, d.Fits) (res τ : List E) (n : ℕ)
    (hτ : τ.length + 1 + n ≤ 30) (ch : E) (quad : List E) :
    (Steps.tailMidB ℓ₀ bc bρ s ds res τ n ch quad).steps ≤ tailClaimPrice := by
  unfold Steps.tailMidB
  have hp : 2 ^ (τ.length + 1 + n) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hτ
  have := lenTest_le res (2 ^ (τ.length + 1 + n))
  refine (andThen_steps_le_of _ _ _
    (B := wClaimPrice 30 0 whirWPrice (61 + 2 ^ 30 * (2 ^ 30 + 1 + 4)) + 1) fun hg ↦ ?_).trans
    (by unfold tailClaimPrice; omega)
  simp only [decide_eq_true_eq] at hg
  have hres : res.length ≤ 2 ^ 30 := by
    rw [hg]; exact Nat.pow_le_pow_right (by norm_num) hτ
  have hw := wClaimSumC_steps_le (m := n) (κ := 0) (W := whirWPrice)
    (G := 61 + 2 ^ 30 * (2 ^ 30 + 1 + 4))
    (Φ := fun r ↦ runWC bc bρ ℓ₀ s ds ((τ ++ [ch]) ++ r))
    (fun p hp ↦ runWC_le_whirW hbc bρ ℓ₀ hF hD hds
      (by simp only [List.length_append, List.length_singleton]; omega))
    (g := fun u (_ : Fin 0 → Bool) ↦ do
      let j ← priced (2 * n + 1) (bitsToNat u)
      tailFoldC (τ ++ [ch]) res j) fun u _ ↦ by
    have hf := foldsNC_steps_le (τ ++ [ch]) (fun j _ ↦ getD res j 0) (res.length + 1)
      (fun j _ ↦ getD_steps_le res j 0) (bitsToNat u) 0
    have : 2 ^ (τ ++ [ch]).length * (res.length + 1 + 4) ≤ 2 ^ 30 * (2 ^ 30 + 1 + 4) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num)
        (by simp only [List.length_append, List.length_singleton]; omega)) (by omega)
    simp only [bind_steps, priced_steps, priced_val, tailFoldC]
    omega
  have := wClaimPrice_mono (m := n) (m' := 30) (κ := 0) (κ' := 0) (W := whirWPrice)
    (W' := whirWPrice) (G := 61 + 2 ^ 30 * (2 ^ 30 + 1 + 4))
    (G' := 61 + 2 ^ 30 * (2 ^ 30 + 1 + 4)) (by omega) (le_refl _) (le_refl _) (le_refl _)
  simp only [bind_steps, step_steps]
  exact Nat.add_le_add_right (hw.trans this) 1

theorem whirPreWithB_inv (hμ : μ ≤ 30) (R : ℕ) (t : E) {pc : Word → Counted (List (Column μ))}
    {Cand M : ℕ} (hpc : CandsWithin Lw Cand M pc) :
    InvWithin N Lw (N + Cand + M * (holdPrice + 2) + 12) (Steps.whirPreWithB μ bc bρ R t pc) :=
  fun h hg ↦ by
  have hN := hg.len
  have hl := length_commits_le h
  have hp := hpc _ (wordOf_rows hg 0)
  have := lenTest_le (commits h) (0 + 1)
  unfold Steps.whirPreWithB
  refine (andC_steps_le _ _).trans ?_
  simp only [Steps.shapeOKB, priced_steps, bind_steps, tick]
  have := all_steps_le (fun q ↦ notC (stackHoldsC μ bc bρ t q)) (holdPrice + 1)
    (pc (wordOf (commits h) 0)).val fun q _ ↦
      (notC_steps_le _).trans (Nat.add_le_add_right (stackHoldsC_steps_le hμ hbc bρ t q) 1)
  have : (pc (wordOf (commits h) 0)).val.length * (holdPrice + 1 + 1) ≤ M * (holdPrice + 2) :=
    Nat.mul_le_mul_right _ hp.2
  omega

end Inv

/-! ## The reads keeping an invariant -/

section Rules

variable {WI : ℕ}

theorem readInvB_le {I : CInvB} (hI : InvWithin N Lw WI I) :
    Within N Lw (2 * N + 3 + WI) (Steps.readInvB I) :=
  readB_le (P := N + 1 + WI) (fun _ h hg ↦ by
    have := hI h hg; have := hg.len
    simp only [bind_steps, priced_steps, priced_val]; omega) (by omega)

theorem oneInvB_le {I : CInvB} (hI : InvWithin N Lw WI I) :
    Within N Lw (2 * N + 3 + WI) (Steps.oneInvB I) :=
  oneB_le (P := N + 1 + WI) (fun h hg ↦ by
    have := hI h hg; have := hg.len
    simp only [bind_steps, priced_steps, priced_val]; omega) (by omega)

theorem readNInvB_le {I : CInvB} (hI : InvWithin N Lw WI I) :
    ∀ n, Within N Lw (2 * N + 3 + WI + 2 * (3 * N + 4)) (Steps.readNInvB I n)
  | 0 => noneB_le (by omega)
  | n + 1 => bindB_le_consumes walk_readScalar consumes_readScalar (readInvB_le hI)
      (fun _ ↦ bindB_le (walk_readScalars _) (C := 2 * N + 3 + WI + 3 * (3 * N + 4))
        (readNInvB_le hI n)
        (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega)) (by omega) (by unfold doomK; omega)

theorem roundPolyInvB_le {I : CInvB} (hI : InvWithin N Lw WI I) :
    Within N Lw (2 * N + 3 + WI + 4 * (3 * N + 4)) (Steps.roundPolyInvB I) :=
  bindB_le walk_readScalar (C₂ := 2 * N + 3 + WI + 3 * (3 * N + 4)) (readInvB_le hI)
    (fun _ ↦ bindB_le (walk_readScalars _) (readNInvB_le hI 1) (fun _ ↦ noneB_le (le_refl 1))
      (by omega) (by omega))
    (by omega) (by omega)

end Rules

/-! ## The levels -/

variable (μ ℓ₀ : ℕ) {bc : List (SDesc × E)} (hbc : BcFits bc) (bρ : E) {Cand M : ℕ}

/-- The level invariants and the stack's, within `WI`. -/
abbrev whirInv (N Lw Cand M : ℕ) : ℕ :=
  4 * N + Cand + M * (holdPrice + 2) + 2000 + 2 ^ 30 + 3 * whirListPrice N Lw whirWPrice +
    glueSumPrice + tailClaimPrice

include hbc

theorem foldRoundsB_le (i : ℕ) (c : Params.Cert) (ℓ pre : ℕ) (hc : WhirLevelOk c) (hℓ : ℓ ≤ 6)
    {ds : List WDesc} (hD : ds.length ≤ 16) (hds : ∀ d ∈ ds, d.Fits) :
    ∀ n s lf, s.folds.length + n ≤ 48 →
      Within N Lw (2 * N + 3 + whirInv N Lw Cand M + 5 * (3 * N + 4))
        (Steps.foldRoundsB μ ℓ₀ bc bρ i c ℓ pre (Steps.shapeOKB i (c.κ + c.R) (wdOf i ℓ)) ds n s
          lf)
  | 0, _, _, _ => noneB_le (by omega)
  | n + 1, s, lf, hF => by
    unfold Steps.foldRoundsB
    have hI : ∀ ch, InvWithin N Lw (whirInv N Lw Cand M) (fun cs ↦ Steps.andC (Steps.andC
        (Steps.foldMidB μ ℓ₀ bc bρ i c ℓ pre s ds lf ch cs)
          (Steps.shapeOKB i (c.κ + c.R) (wdOf i ℓ) cs))
        (priced (lenTest lf ℓ + 2) (decide (lf.length + (n + 1) = ℓ)))) := fun ch h hg ↦ by
      dsimp only
      have := andC_steps_le (Steps.andC (Steps.foldMidB μ ℓ₀ bc bρ i c ℓ pre s ds lf ch (commits h))
        (Steps.shapeOKB i (c.κ + c.R) (wdOf i ℓ) (commits h)))
        (priced (lenTest lf ℓ + 2) (decide (lf.length + (n + 1) = ℓ)))
      have := andC_steps_le (Steps.foldMidB μ ℓ₀ bc bρ i c ℓ pre s ds lf ch (commits h))
        (Steps.shapeOKB i (c.κ + c.R) (wdOf i ℓ) (commits h))
      have := foldMidB_steps μ ℓ₀ bρ i pre hbc hc hℓ (cs := commits h)
        ((length_commits_le h).trans hg.len) hg.2.1 (s := s) (by omega) hD hds lf ch
      have := length_commits_le h; have := hg.len
      have := lenTest_le_length (commits h) (i + 1)
      have := lenTest_le lf ℓ
      simp only [Steps.shapeOKB, priced_steps, whirInv] at *
      omega
    refine bindB_le_consumes walk_sampleChallenge consumes_sampleChallenge
      (sampleB_le (C := 2 * N + 3 + whirInv N Lw Cand M) (P := N + 1 + whirInv N Lw Cand M)
        (fun ch h hg ↦ by
          have h1 := hI ch h hg; have := hg.len
          dsimp only at h1
          simp only [bind_steps, priced_steps, priced_val]; omega) (by omega))
      (fun ch ↦ bindB_le (walk_sumcheckRoundPolyC (by norm_num) _ _)
        (C := 2 * N + 3 + whirInv N Lw Cand M + 6 * (3 * N + 4))
        (roundPolyInvB_le (hI ch))
        (fun quad ↦ foldRoundsB_le i c ℓ pre hc hℓ hD hds n _ _
          (by simp only [List.length_append, List.length_singleton]; omega)) (by omega)
          (by omega)) (by omega)
      (by unfold doomK; omega)

theorem tailB_le {s : WhirStateT} {ds : List WDesc} (hF : s.folds.length ≤ 48)
    (hD : ds.length ≤ 16) (hds : ∀ d ∈ ds, d.Fits) (res : List E) : ∀ n τ x quad,
    τ.length + n ≤ 30 →
    Within N Lw (2 * N + 3 + whirInv N Lw Cand M + 5 * (3 * N + 4))
      (Steps.tailB ℓ₀ bc bρ s ds res n τ x quad)
  | 0, _, _, _, _ => noneB_le (by omega)
  | n + 1, τ, x, quad, hτ => by
    unfold Steps.tailB
    have ht := fun ch ↦ tailMidB_steps ℓ₀ bρ hbc hF hD hds res τ n (by omega) ch quad
    have hI : ∀ ch, InvWithin N Lw (whirInv N Lw Cand M)
        (fun _ ↦ Steps.tailMidB ℓ₀ bc bρ s ds res τ n ch quad) := fun ch h _ ↦ by
      dsimp only
      have := ht ch; simp only [whirInv]; omega
    refine bindB_le_consumes walk_sampleChallenge consumes_sampleChallenge
      (sampleB_le (C := 2 * N + 3 + whirInv N Lw Cand M) (P := tailClaimPrice)
        (fun ch h _ ↦ ht ch) (by simp only [whirInv]; omega))
      (fun ch ↦ iteE_le 1 _ (C₁ := 1) (C₂ := 2 * N + 3 + whirInv N Lw Cand M + 7 * (3 * N + 4))
        (noneB_le (le_refl 1))
        (bindB_le_ret (walk_sumcheckRoundPolyC (by norm_num) _ _) (roundPolyInvB_le (hI ch))
          (fun quad' l₁ hl₁ ha ↦ bindB_le (walk_tailRoundsTC _ _ (by
            have := (CV.pays_sumcheckRoundPolyC (count := 3) (by norm_num) _ _).ret_of_after hl₁ ha
            omega))
          (C := 2 * N + 3 + whirInv N Lw Cand M + 6 * (3 * N + 4))
          (tailB_le hF hD hds res n (τ ++ [ch]) (polyEval quad ch) quad'
            (by simp only [List.length_append, List.length_singleton]; omega))
          (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega)) (by omega) (by omega)) (by omega)
          (le_refl _))
      (by omega) (by unfold doomK; omega)

section Level

variable (i : ℕ) (c c' : Params.Cert) (level next : Whir.Level) (pre : ℕ)

theorem midQueryB_le (hμ : μ ≤ 30) (hc : WhirLevelOk c) (hℓ : level.fold ≤ 6)
    (hc' : WhirLevelOk c') (hℓ' : next.fold ≤ 6) (hlq : level.queries ≤ 256) {k : ℕ}
    {Kc : WhirStateT → List WDesc → List Ev → List Ev → Counted Bool} {CK : ℕ}
    (hK : ∀ s ds, Room s ds k → Within N Lw CK (Kc s ds))
    (hCK : 2 * N + 3 + whirInv N Lw Cand M + 4 * (3 * N + 4) ≤ CK) {r : WhirStateT × List E}
    {ds : List WDesc} (hQ : r.1.quad.length ≤ 5) (hF : r.1.folds.length + 6 * k ≤ 48)
    (hG : r.1.glued.length + 2 * (k + 1) ≤ 16) (hD : ds.length + 2 * (k + 1) ≤ 16)
    (hds : ∀ d ∈ ds, d.Fits) (z : List E) (y : E) (hy : List E) :
    Within N Lw (CK + 2 * (3 * N + 4))
      (Steps.midQueryB μ ℓ₀ bc bρ i c c' level next pre Kc r ds z y hy) := by
  unfold Steps.midQueryB
  have hI : ∀ g : List ℕ × E × List (List K), g.1.length ≤ 256 → InvWithin N Lw
      (whirInv N Lw Cand M)
        (Steps.glueCB μ ℓ₀ bc bρ i c c' level.fold next.fold pre r ds z y hy g) :=
    fun g hq h hg ↦ by
    have := glueCB_steps μ ℓ₀ bρ i pre hbc hc hℓ (cs := commits h)
      ((length_commits_le h).trans hg.len) hg.2.1 hc' hℓ' hμ (r := r) (ds := ds) (by omega)
      (by omega)
      (by omega) hds z y hy hq
    have := length_commits_le h; have := hg.len
    simp only [whirInv]; omega
  refine bindB_le_ret (walk_queryFragC _ hlq i) (C₂ := CK + (3 * N + 4))
    (noMoveB_le_ret (walk_queryFragC _ hlq i) (P := N + 1 + whirInv N Lw Cand M)
      (fun g l _ hl h hg ↦ by
      rw [CV.erase_queryFragC] at hl
      have := hI g ((queryFrag_length hl).trans hlq) h hg; have := hg.len
      simp only [bind_steps, priced_steps, priced_val]; omega) (le_refl _)) (fun g l _ hl ↦ ?_)
    (by omega) (by omega)
  rw [CV.erase_queryFragC] at hl
  have hq := (queryFrag_length hl).trans hlq
  refine bindB_le (walk_sumcheckRoundPolyC (by norm_num) _ _) (roundPolyInvB_le (hI g hq))
    (fun hq' ↦ hK _ _ ?_) (by omega) (by omega)
  refine ⟨(glueMid_quad _ _ _ _ _ _ _ _).trans hQ, ?_, ?_, ?_, fits_midDescs hμ hds z hq⟩
  · rw [glueMid_folds]; exact hF
  · rw [glueMid_glued]; omega
  · simp only [Steps.midDescs, List.length_append, List.length_cons, List.length_nil]; omega

theorem midTailB_le (hμ : μ ≤ 30) (hc : WhirLevelOk c) (hℓ : level.fold ≤ 6)
    (hc' : WhirLevelOk c') (hℓ' : next.fold ≤ 6) (hlq : level.queries ≤ 256) {k : ℕ}
    {Kc : WhirStateT → List WDesc → List Ev → List Ev → Counted Bool} {CK C : ℕ}
    (hK : ∀ s ds, Room s ds k → Within N Lw CK (Kc s ds))
    (hCK : 2 * N + 3 + whirInv N Lw Cand M + 4 * (3 * N + 4) ≤ CK)
    (h1 : 2 * N + 3 + whirInv N Lw Cand M + (3 * N + 4) ≤ C)
    (h2 : CK + 7 * (3 * N + 4) ≤ C + doomK N) {r : WhirStateT × List E} {ds : List WDesc}
    (hQ : r.1.quad.length ≤ 5)
    (hF : r.1.folds.length + 6 * k ≤ 48) (hG : r.1.glued.length + 2 * (k + 1) ≤ 16)
    (hD : ds.length + 2 * (k + 1) ≤ 16) (hds : ∀ d ∈ ds, d.Fits) :
    Within N Lw C (Steps.midTailB μ ℓ₀ bc bρ i c c' level next pre Kc r ds) := by
  unfold Steps.midTailB
  have hmid : InvWithin N Lw (whirInv N Lw Cand M)
      (Steps.midCB μ ℓ₀ bc bρ i c c' level.fold next.fold pre r ds) := fun h hg ↦ by
    have := midCB_steps μ ℓ₀ bρ i pre hbc hc hℓ (cs := commits h)
      ((length_commits_le h).trans hg.len) hg.2.1 (c' := c') (ℓ' := next.fold) hℓ' (r := r)
      (ds := ds) (by omega) (by omega) hds
    have := length_commits_le h; have := hg.len
    simp only [whirInv]; omega
  have hood : ∀ z, InvWithin N Lw (whirInv N Lw Cand M)
      (Steps.oodCB μ ℓ₀ bc bρ i c c' level.fold next.fold pre r ds z) := fun z h hg ↦ by
    have := oodCB_steps μ ℓ₀ bρ i pre hbc hc hℓ (cs := commits h)
      ((length_commits_le h).trans hg.len) hg.2.1 hc' hℓ' (r := r) (ds := ds) (by omega) (by omega)
      hds z
    have := length_commits_le h; have := hg.len
    simp only [whirInv]; omega
  have hw64 : 2 ^ next.fold ≤ 64 := (Nat.pow_le_pow_right (by omega) hℓ').trans (by norm_num)
  refine bindB_le_consumes (walk_readCommitment _ (by omega)) (C₂ := CK + 6 * (3 * N + 4))
    (consumes_readCommitment _ _)
    (oneInvB_le hmid) (fun _ ↦ ?_) h1 (by omega)
  refine bindB_le (walk_sampleChallenges _) (C₂ := CK + 5 * (3 * N + 4))
    (noMoveB_le (walk_sampleChallenges _) (P := N + 1 + whirInv N Lw Cand M) (fun z h hg ↦ by
      have := hood z h hg; have := hg.len
      simp only [bind_steps, priced_steps, priced_val]; omega) (le_refl _)) (fun z ↦ ?_)
    (by omega) (by omega)
  refine bindB_le walk_readScalar (C₂ := CK + 4 * (3 * N + 4)) (readInvB_le (hood z))
    (fun y ↦ ?_) (by omega) (by omega)
  refine bindB_le (walk_sumcheckRoundPolyC (by norm_num) _ _) (C₂ := CK + 3 * (3 * N + 4))
    (roundPolyInvB_le (hood z)) (fun hy ↦ ?_) (by omega) (by omega)
  have hq : InvWithin N Lw (whirInv N Lw Cand M) (fun cs ↦ Steps.andC (Steps.quadOKB hy y)
      (Steps.oodCB μ ℓ₀ bc bρ i c c' level.fold next.fold pre r ds z cs)) := fun h hg ↦ by
    dsimp only
    have := andC_steps_le (Steps.quadOKB hy y)
      (Steps.oodCB μ ℓ₀ bc bρ i c c' level.fold next.fold pre r ds z (commits h))
    have := oodCB_steps μ ℓ₀ bρ i pre hbc hc hℓ (cs := commits h)
      ((length_commits_le h).trans hg.len) hg.2.1 hc' hℓ' (r := r) (ds := ds) (by omega) (by omega)
      hds z
    have := length_commits_le h; have := hg.len
    simp only [Steps.quadOKB, priced_steps, whirInv] at *; omega
  exact bindB_le (walk_grindProofOfWork _) (oneInvB_le hq) (fun _ ↦ midQueryB_le μ ℓ₀ hbc bρ i c
      c' level next pre hμ hc hℓ hc' hℓ' hlq hK hCK hQ hF hG hD hds _ _ _)
    (by omega) (by omega)

theorem finQueryB_le (hμ : μ ≤ 30) (hc : WhirLevelOk c) (hℓ : level.fold ≤ 6)
    (hlq : level.queries ≤ 256) {r : WhirStateT × List E} {ds : List WDesc}
    (hQ : r.1.quad.length ≤ 5)
    (hF : r.1.folds.length ≤ 48) (hG : r.1.glued.length ≤ 14) (hD : ds.length ≤ 14)
    (hds : ∀ d ∈ ds, d.Fits) (res : List E) :
    Within N Lw (2 * N + 3 + whirInv N Lw Cand M + 8 * (3 * N + 4))
      (Steps.finQueryB μ ℓ₀ bc bρ i c level pre r ds res) := by
  unfold Steps.finQueryB
  have hI : ∀ g : List ℕ × E × List (List K), g.1.length ≤ 256 → InvWithin N Lw
      (whirInv N Lw Cand M) (Steps.glueFinCB μ ℓ₀ bc bρ i c level.fold pre r ds res g) :=
    fun g hq h hg ↦ by
    have := glueFinCB_steps μ ℓ₀ bρ i pre hbc hc hℓ (cs := commits h)
      ((length_commits_le h).trans hg.len) hg.2.1 hμ hF (by omega) (by omega) hds res hq
    have := length_commits_le h; have := hg.len
    simp only [whirInv]; omega
  refine bindB_le_ret (walk_queryFragC _ hlq i)
    (C₂ := 2 * N + 3 + whirInv N Lw Cand M + 7 * (3 * N + 4))
    (noMoveB_le_ret (walk_queryFragC _ hlq i) (P := N + 1 + whirInv N Lw Cand M)
      (fun g l _ hl h hg ↦ by
      rw [CV.erase_queryFragC] at hl
      have := hI g ((queryFrag_length hl).trans hlq) h hg; have := hg.len
      simp only [bind_steps, priced_steps, priced_val]; omega) (le_refl _)) (fun g l _ hl ↦ ?_)
    (by omega) (by omega)
  rw [CV.erase_queryFragC] at hl
  have hq := (queryFrag_length hl).trans hlq
  exact bindB_le (walk_sumcheckRoundPolyC (by norm_num) _ _) (roundPolyInvB_le (hI g hq))
    (fun hq' ↦ bindB_le (walk_tailRoundsTC _ _ ((glueFin_quad _ _ _ _ _).trans hQ))
    (C := 2 * N + 3 + whirInv N Lw Cand M + 6 * (3 * N + 4))
    (tailB_le (Cand := Cand) (M := M) ℓ₀ hbc bρ (by rw [glueFin_folds]; exact hF)
      (by simp only [Steps.finDescs, List.length_append, List.length_cons, List.length_nil]; omega)
      (fits_finDescs hμ hds hq) res _ _ _ _ (by simp only [List.length_nil]; omega))
    (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega)) (by omega) (by omega)

theorem finB_le (hμ : μ ≤ 30) (hc : WhirLevelOk c) (hℓ : level.fold ≤ 6)
    (hlq : level.queries ≤ 256) {s : WhirStateT} {ds : List WDesc} (hs : Room s ds 1) :
    Within N Lw (2 * N + 3 + whirInv N Lw Cand M + 11 * (3 * N + 4))
      (Steps.finB μ ℓ₀ bc bρ i c level pre s ds) := by
  unfold Steps.finB Steps.finTailB
  obtain ⟨hQ, hF, hG, hD, hds⟩ := hs
  refine bindB_le_ret (walk_foldRoundsTC hQ (by omega) (by simp; omega))
    (C₂ := 2 * N + 3 + whirInv N Lw Cand M + 10 * (3 * N + 4))
    (foldRoundsB_le (Cand := Cand) (M := M) μ ℓ₀ hbc bρ i c _ pre hc hℓ (by omega) hds _ _ _
      (by omega)) (fun r l hl₀ hl ↦ ?_) (by omega) (by omega)
  have hrQ := ((CV.pays_foldRoundsTC level.fold s [] hQ (by omega) (by simp; omega)).ret_of_after
    hl₀ hl).1
  rw [CV.erase_foldRoundsTC] at hl
  have hrF : r.1.folds.length ≤ 48 := by rw [foldRoundsT_folds hl]; omega
  have hrG : r.1.glued.length ≤ 14 := by rw [foldRoundsT_glued _ _ _ hl]; omega
  have hA : InvWithin N Lw (whirInv N Lw Cand M)
      (Steps.afterFoldB μ ℓ₀ bc bρ i c level.fold pre r ds) := fun h hg ↦ by
    have := afterFoldB_steps μ ℓ₀ bρ i pre hbc hc hℓ (cs := commits h)
      ((length_commits_le h).trans hg.len) hg.2.1 hrF (by omega) hds
    have := length_commits_le h; have := hg.len
    simp only [whirInv]; omega
  refine bindB_le (walk_readScalars _) (C₂ := 2 * N + 3 + whirInv N Lw Cand M + 9 * (3 * N + 4))
    (readNInvB_le hA _) (fun res ↦ ?_) (by omega) (by omega)
  have hA' : InvWithin N Lw (whirInv N Lw Cand M) (fun cs ↦ Steps.andThen
      (r.1.folds.length + μ + 4 + lenTest res (2 ^ (μ - r.1.folds.length)))
      (decide (res.length = 2 ^ (μ - r.1.folds.length)))
      (Steps.afterFoldB μ ℓ₀ bc bρ i c level.fold pre r ds cs)) := fun h hg ↦ by
    dsimp only
    have := andThen_steps_le (r.1.folds.length + μ + 4 + lenTest res (2 ^ (μ - r.1.folds.length)))
      (decide (res.length = 2 ^ (μ - r.1.folds.length)))
      (Steps.afterFoldB μ ℓ₀ bc bρ i c level.fold pre r ds (commits h))
    have := afterFoldB_steps μ ℓ₀ bρ i pre hbc hc hℓ (cs := commits h)
      ((length_commits_le h).trans hg.len) hg.2.1 hrF (by omega) hds
    have := length_commits_le h; have := hg.len
    have hp : 2 ^ (μ - r.1.folds.length) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := lenTest_le res (2 ^ (μ - r.1.folds.length))
    simp only [whirInv]; omega
  exact bindB_le (walk_grindProofOfWork _) (oneInvB_le hA') (fun _ ↦ finQueryB_le (Cand := Cand)
      (M := M) μ ℓ₀ hbc bρ i c level pre hμ hc hℓ hlq hrQ hrF hrG (by omega) hds res)
    (by omega) (by omega)

theorem midB_le (hμ : μ ≤ 30) (hc : WhirLevelOk c) (hℓ : level.fold ≤ 6) (hc' : WhirLevelOk c')
    (hℓ' : next.fold ≤ 6) (hlq : level.queries ≤ 256) {k : ℕ}
    {Kc : WhirStateT → List WDesc → List Ev → List Ev → Counted Bool} {CK : ℕ}
    (hK : ∀ s ds, Room s ds k → Within N Lw CK (Kc s ds))
    (hCK : 2 * N + 3 + whirInv N Lw Cand M + 16 * (3 * N + 4) = CK) {s : WhirStateT}
    {ds : List WDesc} (hs : Room s ds (k + 1)) :
    Within N Lw CK (Steps.midB μ ℓ₀ bc bρ i c c' level next pre Kc s ds) := by
  obtain ⟨hQ, hF, hG, hD, hds⟩ := hs
  unfold Steps.midB
  exact bindB_le_ret (walk_foldRoundsTC hQ (by omega) (by simp; omega))
    (C₂ := 2 * N + 3 + whirInv N Lw Cand M + 15 * (3 * N + 4))
    (foldRoundsB_le (Cand := Cand) (M := M) μ ℓ₀ hbc bρ i c _ pre hc hℓ (by omega) hds _ _ _
      (by omega))
    (fun r l hl₀ hl ↦ midTailB_le (Cand := Cand) (M := M) μ ℓ₀ hbc bρ i c c' level next pre hμ hc
      hℓ hc' hℓ' hlq hK (by omega) (by omega) (by unfold doomK; omega)
      ((CV.pays_foldRoundsTC level.fold s [] hQ (by omega) (by simp; omega)).ret_of_after hl₀
        hl).1
      (by rw [CV.erase_foldRoundsTC] at hl; rw [foldRoundsT_folds hl]; omega)
      (by rw [CV.erase_foldRoundsTC] at hl; rw [foldRoundsT_glued _ _ _ hl]; omega)
      (by omega) hds) (by omega) (by omega)

end Level

theorem levelsB_le (hμ : μ ≤ 30) (cert : ℕ → Params.Cert) : ∀ levels i pre s ds,
    whirLevelsOkB cert i levels = true → (∀ l ∈ levels, l.queries ≤ 256) →
    Room s ds levels.length →
    Within N Lw (2 * N + 3 + whirInv N Lw Cand M + 16 * (3 * N + 4))
      (Steps.levelsB μ ℓ₀ bc bρ cert levels i pre s ds)
  | [], _, _, _, _, _, _, _ => noneB_le (by omega)
  | [level], i, pre, s, ds, hok, hq, hs => by
    simp only [whirLevelsOkB, Bool.and_true, decide_eq_true_eq] at hok
    exact (finB_le (Cand := Cand) (M := M) μ ℓ₀ hbc bρ i (cert i) level pre hμ hok.1 hok.2
      (hq level (by simp)) hs).mono (by omega)
  | level :: next :: rest, i, pre, s, ds, hok, hq, hs => by
    have hok' := hok
    simp only [whirLevelsOkB, Bool.and_eq_true, decide_eq_true_eq] at hok'
    exact midB_le μ ℓ₀ hbc bρ i (cert i) (cert (i + 1)) level next pre hμ hok'.1.1 hok'.1.2
      hok'.2.1.1 hok'.2.1.2 (hq level (by simp)) (k := (next :: rest).length)
      (fun s' ds' hs' ↦ levelsB_le hμ cert (next :: rest) (i + 1) (pre + level.fold) s' ds'
        (by simp only [whirLevelsOkB, Bool.and_eq_true, decide_eq_true_eq]; exact hok'.2)
        (fun l hl ↦ hq l (List.mem_cons_of_mem _ hl)) hs') rfl hs

/-- **The WHIR opening** at an admissible shape, the stack's candidates by the list decoder. -/
theorem whirB_le {R : ℕ} (hadm : Whir.Admissible μ R) (t : E) :
    Within N Lw (2 * N + 4 + whirInv N Lw (stackCandPrice Lw) (2 ^ 12) + 17 * (3 * N + 4))
      (Steps.whirB μ bc bρ R t) := by
  intro h₀ l hl
  have hμ : μ ≤ 30 := hadm.2.1
  simp only [Steps.whirB, bind_steps, tick]
  split
  · rename_i level rest hlad
    have hok : whirLevelsOkB (Params.certOf μ R) 0 (level :: rest) = true := by
      have := whirShapeOkB_of_admissible hadm
      simpa only [whirShapeOkB, hlad] using this
    have hw := LeanVM.Wire.ladder_wire μ R _ hlad
    have hlen : (level :: rest).length ≤ 8 := hw.1
    have hc : CandsWithin Lw (stackCandPrice Lw) (2 ^ 12) (Steps.candList μ R) :=
      fun W hW ↦ candList_le hadm hW
    have := bindB_le_ret (p := CV.sumcheckRoundPolyC 3 t none) (walk_sumcheckRoundPolyC
      (by norm_num) _ _)
      (C := 2 * N + 3 + whirInv N Lw (stackCandPrice Lw) (2 ^ 12) + 17 * (3 * N + 4))
      (roundPolyInvB_le ((whirPreWithB_inv μ bρ hbc hμ R t hc).mono
        (C' := whirInv N Lw (stackCandPrice Lw) (2 ^ 12)) (by simp only [whirInv]; omega)))
      (fun quad l₁ hl₁ ha ↦ levelsB_le (Cand := stackCandPrice Lw) (M := 2 ^ 12) μ laneBits hbc
        bρ hμ (Params.certOf μ R) (level :: rest) 0 0 ⟨t, quad, [], []⟩ [] hok
        (levelsWired_queries μ _ hw.2.1)
        ⟨by have := (CV.pays_sumcheckRoundPolyC (count := 3) (by norm_num) t none).ret_of_after
              hl₁ ha
            exact this, by simp only [List.length_nil]; omega,
          by simp only [List.length_nil]; omega,
          by simp only [List.length_nil]; omega, by simp⟩) (by omega) (by omega) h₀ l hl
    omega
  · simp only [step_steps]; exact le_bound_succ (by omega)

/-- **The stacked opening**, followed by `tail`. -/
theorem stackedWithB_le (hμ : μ ≤ 30) {R : ℕ} {pc : Word → Counted (List (Column μ))}
    (hpc : CandsWithin Lw Cand M pc) {tail : E → List Ev → List Ev → Counted Bool} {CT : ℕ}
    (hT : ∀ ρ, Within N Lw CT (tail ρ)) (hCT : 2 * N + 3 + whirInv N Lw Cand M ≤ CT) :
    Within N Lw (CT + (3 * N + 4)) (Steps.stackedWithB μ R bc pc tail) :=
  bindB_le walk_sampleChallenge (sampleB_le (P := N + 1 + whirInv N Lw Cand M) (fun ρ h hg ↦ by
      have := (whirPreWithB_inv μ ρ hbc hμ R (batchedTC bc ρ).val hpc) h hg
      have := hg.len
      have hb : (batchedTC bc ρ).steps ≤ 1655 := by
        simp only [batchedTC, priced_steps]; have := hbc.1; omega
      simp only [bind_steps, priced_steps, priced_val, whirInv] at *; omega) (le_refl _))
    hT (by omega) (le_refl _)

end
end Recursion.Steps
