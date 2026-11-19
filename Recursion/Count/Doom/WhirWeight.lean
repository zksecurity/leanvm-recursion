/-
  Recursion.Count.Doom.WhirWeight

  The described weights are the verifier's: their counted evaluations compute the weights, and the
  doom's walk keeps every state's glued weights described.
-/

module

public import RecursionStatement.Count.Doom.Whir
public import Recursion.Count.Doom.WhirList
public import Recursion.Count.Doom.Rules
public import Recursion.Count.Doom.Within
public import LeanVM.Protocol.EndToEnd.Sound.Frame
public import LeanVM.Wire.HonestShape

/-!
# The described weights

* `SDesc.evalC_val`, `stackClaimsD_claims`: a described stack claim's counted weight is its
  weight, and the described claims of the stacked opening are `Doom.stackClaims` at ring
  switching's weight `ringWeight point · coefficients`; `batchedWC_val`, `stackHoldsC_val`.
* `runWC_val`: on a state whose glued weights are described by `ds` (`GluedD`), the counted
  running weight is `runW`; `tailFoldC_val`.
* The invariant along the walk: the levels start with no glued claim; the fold rounds keep the
  glued claims (`foldRoundsT_glued`, at every return of `foldRoundsT`); the end of a level glues
  the out-of-domain point's and the queries' weights (`gluedD_glueMid`, `gluedD_glueFin`).
* `bindB_val₂_of`: a sequence's doom from its continuation's at the values the first part returns.
* The weights' steps: a described claim within `sdescPrice P` at a point of at most `P`
  coordinates (`SDesc.Fits`: at most `64` Frobenius coefficients), a glued weight within
  `inducedPrice 30 256 P` (`WDesc.Fits`: induced on at most `30` coordinates by at most `256`
  queries), the batched weight within `batchedPrice C P`, the running weight within
  `runWPrice C D P` (`runWC_steps_le`), a stack claim on a candidate within `holdPrice`.
* The sizes the walk keeps: a level's queries at most its count (`queryFrag_length`), the fold
  rounds add their folds and keep the glued claims, the end of a level keeps the folds
  (`glueT_folds`).
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Whir
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front Recursion.Doom Recursion.Counted

@[expose] public section

/-- A described stack claim as a stack claim. -/
def SDesc.claim (c : SDesc × E) : StackClaim := (c.1.eval, c.2)

/-- The batched weight of described claims. -/
def bW (bc : List (SDesc × E)) (bρ : E) : List E → E := batchedW (bc.map SDesc.claim) bρ

theorem zip_take_length {α β : Type} : ∀ (l : List α) (l' : List β),
    (l.take l'.length).zip l' = l.zip l'
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: l, b :: l' => by simp [zip_take_length l l']

theorem ringWeight_fold_take (r' : List E) : ∀ (cf : List E) (a : E) (l : List E),
    (cf.foldl (fun (acc : E × List E) c ↦
      ((acc.1 + (List.zip acc.2 r').foldl (fun product (value, challenge) ↦
        product * (1 + value + challenge)) c), acc.2.map (· ^ 2))) (a, l.take r'.length)).1 =
    (cf.foldl (fun (acc : E × List E) c ↦
      ((acc.1 + (List.zip acc.2 r').foldl (fun product (value, challenge) ↦
        product * (1 + value + challenge)) c), acc.2.map (· ^ 2))) (a, l)).1
  | [], _, _ => rfl
  | c :: cf, a, l => by
    rw [List.foldl_cons, List.foldl_cons]
    dsimp only
    rw [zip_take_length, List.map_take]
    exact ringWeight_fold_take r' cf _ _

theorem ringWeight_take (r r' cf : List E) :
    ringWeight (r.take r'.length) r' cf = ringWeight r r' cf :=
  ringWeight_fold_take r' cf 0 r

theorem SDesc.evalC_val (d : SDesc) (x : List E) : (d.evalC x).val = d.eval x := by
  cases d with
  | col p => rfl
  | ring pl r cf =>
    show pl.eqAbove x * ringWeight (r.take (x.take pl.variableCount).length)
      (x.take pl.variableCount) cf = _
    rw [ringWeight_take]
    rfl

theorem WDesc.evalC_val (d : WDesc) (x : List E) : (d.evalC x).val = d.eval x := by
  cases d <;> rfl

theorem stackClaimsD_claims (layout : Layout) (cl : List ColumnClaim) (t : E) (r cf : List E) :
    (stackClaimsD layout cl t r cf).map SDesc.claim =
      ringSwitchClaim layout t (fun r' ↦ ringWeight r r' cf) :: cl.map (·.stackClaim layout) := by
  simp only [stackClaimsD, List.map_cons, List.map_map]
  rfl

theorem batchedWC_val (claims : List (SDesc × E)) (ρ : E) (x : List E) :
    (batchedWC claims ρ x).val = bW claims ρ x := by
  simp only [batchedWC, bind_val, priced_val, map_val, SDesc.evalC_val, bW, batchedW,
    List.length_map, List.map_map]
  rfl

theorem batchedTC_val (claims : List (SDesc × E)) (ρ : E) :
    (batchedTC claims ρ).val = batchedT (claims.map SDesc.claim) ρ := by
  simp only [batchedTC, priced_val, batchedT, List.length_map, List.map_map]
  rfl

theorem stackHoldsC_val (μ : ℕ) (claims : List (SDesc × E)) (ρ t : E) (q : Column μ) :
    (stackHoldsC μ claims ρ t q).val = decide (StackClaim.Holds μ (bW claims ρ, t) q) := by
  simp only [stackHoldsC, bind_val, sumFin_val, priced_val, batchedWC_val, step_val,
    StackClaim.Holds]

/-! ## Running weights -/

theorem foldl_zip_eq (f : E → GluedClaim → E) (f' : E → GluedClaim × WDesc → E)
    (h : ∀ acc c d, c.weightAt = d.eval → f' acc (c, d) = f acc c) :
    ∀ (gs : List GluedClaim) (ds : List WDesc), gs.map (·.weightAt) = ds.map WDesc.eval →
      ∀ acc, (gs.zip ds).foldl f' acc = gs.foldl f acc
  | [], [], _, _ => rfl
  | [], _ :: _, hm, _ => by simp at hm
  | _ :: _, [], hm, _ => by simp at hm
  | gl :: gs, d :: ds, hm, acc => by
    simp only [List.map_cons, List.cons.injEq] at hm
    simp only [List.zip_cons_cons, List.foldl_cons, h acc gl d hm.1]
    exact foldl_zip_eq f f' h gs ds hm.2 _

theorem runWC_val (bc : List (SDesc × E)) (bρ : E) (ℓ₀ : ℕ) {s : WhirStateT} {ds : List WDesc}
    (hs : GluedD s ds) (x : List E) :
    (runWC bc bρ ℓ₀ s ds x).val = runW (bW bc bρ) ℓ₀ s x := by
  simp only [runWC, bind_val, priced_val, foldl_val, batchedWC_val, WDesc.evalC_val, runW]
  exact foldl_zip_eq _ _ (fun acc c d hcd ↦ by rw [hcd]) s.glued ds hs _

theorem foldsNC_val_gen : ∀ (τ : List E) {O : ℕ → ℕ → Counted E} {O' : ℕ → Unit → E},
    (∀ j v, (O j v).val = O' j ()) → ∀ j v, (foldsNC τ O j v).val = foldsN τ O' j ()
  | [], O, O', h, j, v => by simp only [foldsNC, foldsN, List.foldl_nil, h]
  | c :: τ, O, O', h, j, v => by
    rw [foldsNC, foldsN, List.foldl_cons]
    exact foldsNC_val_gen τ (fun j v ↦ by
      simp only [bind_val, priced_val, h, foldN]) j v

theorem tailFoldC_val (τ res : List E) (j : ℕ) :
    (tailFoldC τ res j).val = foldsN τ (resO res) j () :=
  foldsNC_val_gen τ (fun _ _ ↦ rfl) j 0

/-! ## The invariant along the walk -/

theorem glueT_glued_aux (lam : E) :
    ∀ (pending : List (E × List E × (List E → E))) (acc : WhirStateT × E),
      ((pending.foldl (fun (acc : WhirStateT × E) (value, intro, weightAt) ↦
        let scalar := acc.2 * lam
        let s := acc.1
        ({ s with quad := List.zipWith (fun q i ↦ q + scalar * i) s.quad intro,
                  target := s.target + scalar * value,
                  glued := s.glued ++ [⟨scalar, s.folds.length, weightAt⟩] }, scalar))
        acc).1.glued.map (·.weightAt)) = acc.1.glued.map (·.weightAt) ++ pending.map (·.2.2)
  | [], _ => by simp
  | p :: pending, acc => by
    rw [List.foldl_cons, glueT_glued_aux lam pending]
    simp

theorem glueT_glued (lam : E) (s : WhirStateT) (pending : List (E × List E × (List E → E))) :
    (glueT lam s pending).glued.map (·.weightAt) =
      s.glued.map (·.weightAt) ++ pending.map (·.2.2) :=
  glueT_glued_aux lam pending (s, 1)

theorem gluedD_glueMid (μ i : ℕ) {r : WhirStateT × List E} {ds : List WDesc} (hr : GluedD r.1 ds)
    (z : List E) (y : E) (hy : List E) (g : List ℕ × E × List (List K)) (hq : List E) :
    GluedD (glueMid μ i r z y hy g.1 g.2.1 g.2.2 hq) (midDescs μ r ds z g) := by
  unfold GluedD at *
  rw [glueMid, glueT_glued, hr]
  simp only [midDescs, List.map_append, List.map_cons, List.map_nil]
  rfl

theorem gluedD_glueFin (μ i : ℕ) {r : WhirStateT × List E} {ds : List WDesc} (hr : GluedD r.1 ds)
    (g : List ℕ × E × List (List K)) (hq : List E) :
    GluedD (glueFin μ i r g.1 g.2.1 g.2.2 hq) (finDescs μ r ds g) := by
  unfold GluedD at *
  rw [glueFin, glueT_glued, hr]
  simp only [finDescs, List.map_append, List.map_cons, List.map_nil, List.nil_append]
  rfl

theorem foldRoundsT_glued : ∀ (n : ℕ) (s : WhirStateT) (lf : List E) {l : List Ev}
    {a : WhirStateT × List E}, (foldRoundsT n s lf).after l = some (.ret a) → a.1.glued = s.glued
  | 0, s, lf, l, a, h => by
    cases l with
    | nil =>
      simp only [foldRoundsT, VerifierProgram.after, Option.some.injEq] at h
      obtain rfl : (s, lf) = a := VerifierProgram.ret.inj h
      rfl
    | cons e es => simp [foldRoundsT, VerifierProgram.after] at h
  | n + 1, s, lf, l, a, h => by
    unfold foldRoundsT at h
    obtain ⟨ch, l₁, l₂, -, -, h2⟩ := Sound.after_bind_ret h
    obtain ⟨quad, l₃, l₄, -, -, h4⟩ := Sound.after_bind_ret h2
    have := foldRoundsT_glued n _ _ h4
    exact this

theorem gluedD_foldRoundsT {n : ℕ} {s : WhirStateT} {lf : List E} {ds : List WDesc}
    (hs : GluedD s ds) {l : List Ev} {a : WhirStateT × List E} {l₁ l₂ : List Ev}
    (h : (foldRoundsT n s lf).retSplit l = some (a, l₁, l₂)) : GluedD a.1 ds := by
  have := foldRoundsT_glued n s lf (VerifierProgram.retSplit_spec _ _ h).2
  unfold GluedD at *
  rw [this, hs]

variable {α : Type}

/-- **A sequence's doom** from its continuation's at the values the first part returns. -/
theorem bindB_val₂_of (p : CProgram α) {q : VerifierProgram α} [hq : Erases p q]
    (dS : List Ev → List Ev → Counted Bool)
    {dF : α → List Ev → List Ev → Counted Bool} {dF' : α → List Ev → List Ev → Bool}
    (hF : ∀ l a l₁ l₂, q.retSplit l = some (a, l₁, l₂) → val₂ (dF a) = dF' a) :
    val₂ (Steps.bindB p dS dF) = Doom.bindB q (val₂ dS) dF' := by
  funext h₀ l
  simp only [val₂, Steps.bindB, Doom.bindB, bind_val, retSplit_val, hq.eq]
  rcases hr : q.retSplit l with _ | ⟨a, l₁, l₂⟩
  · rfl
  · simp only [bind_val]
    split
    · rfl
    · simp only [bind_val, append_val]
      rw [← hF l a l₁ l₂ hr]
      rfl

/-! ## The weights' steps -/

/-- A described stack claim of at most `64` Frobenius coefficients. -/
def SDesc.Fits : SDesc → Prop
  | .col _ => True
  | .ring _ _ cf => cf.length ≤ 64

/-- A glued weight induced on at most `30` coordinates by at most `256` queries. -/
def WDesc.Fits : WDesc → Prop
  | .eq _ => True
  | .induced n qs _ => n ≤ 30 ∧ qs.length ≤ 256

/-- **The described claims of the stacked opening**: at most `551`, each fitting. -/
def BcFits (bc : List (SDesc × E)) : Prop := bc.length ≤ 551 ∧ ∀ d ∈ bc, d.1.Fits

theorem foldl_steps_le {α β : Type} (f : β → α → Counted β) (B : ℕ) : ∀ (b : β) (l : List α),
    (∀ acc, ∀ a ∈ l, (f acc a).steps ≤ B) → (Counted.foldl f b l).steps ≤ l.length * (B + 1) + 1
  | b, [], _ => by simp [Counted.foldl]
  | b, a :: l, h => by
    have := h b a (by simp)
    have ih := foldl_steps_le f B (f b a).val l fun acc a' ha' ↦ h acc a' (by simp [ha'])
    simp only [Counted.foldl, bind_steps, tick_steps, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem SDesc.evalC_steps_le {d : SDesc} (hd : d.Fits) {x : List E} {P : ℕ} (hx : x.length ≤ P) :
    (d.evalC x).steps ≤ sdescPrice P := by
  unfold sdescPrice
  cases d with
  | col p => simp only [SDesc.evalC, priced_steps]; omega
  | ring pl r cf =>
    simp only [SDesc.evalC, priced_steps]
    have : cf.length * (5 * x.length + 5) ≤ 64 * (5 * P + 5) := Nat.mul_le_mul hd (by omega)
    omega

theorem inducedPrice_mono {n n' Q Q' P P' : ℕ} (hn : n ≤ n') (hQ : Q ≤ Q') (hP : P ≤ P') :
    inducedPrice n Q P ≤ inducedPrice n' Q' P' := by
  unfold inducedPrice
  have : 4 * n * n ≤ 4 * n' * n' := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hn) hn
  have : Q * (12 * P + 8) ≤ Q' * (12 * P' + 8) := Nat.mul_le_mul hQ (by omega)
  omega

theorem WDesc.evalC_steps_le {d : WDesc} (hd : d.Fits) {x : List E} {P : ℕ} (hx : x.length ≤ P) :
    (d.evalC x).steps ≤ inducedPrice 30 256 P := by
  cases d with
  | eq z => simp only [WDesc.evalC, priced_steps]; unfold inducedPrice; omega
  | induced n qs lam =>
    simp only [WDesc.evalC, priced_steps]
    exact inducedPrice_mono hd.1 hd.2 hx

theorem batchedWC_steps_le {claims : List (SDesc × E)} {C : ℕ} (hC : claims.length ≤ C)
    (hf : ∀ d ∈ claims, d.1.Fits) (ρ : E) {x : List E} {P : ℕ} (hx : x.length ≤ P) :
    (batchedWC claims ρ x).steps ≤ batchedPrice C P := by
  have hm := map_steps_le (fun c ↦ c.1.evalC x) (sdescPrice P) claims fun d hd ↦
    SDesc.evalC_steps_le (hf d hd) hx
  have : claims.length * (sdescPrice P + 1) ≤ C * (sdescPrice P + 1) := Nat.mul_le_mul_right _ hC
  simp only [batchedWC, bind_steps, priced_steps, batchedPrice] at *
  omega

theorem runWC_steps_le {bc : List (SDesc × E)} {C : ℕ} (hC : bc.length ≤ C)
    (hf : ∀ d ∈ bc, d.1.Fits) (bρ : E) (ℓ₀ : ℕ) {s : WhirStateT} {ds : List WDesc} {D : ℕ}
    (hD : ds.length ≤ D) (hds : ∀ d ∈ ds, d.Fits) {x : List E} {P : ℕ}
    (hP : s.folds.length + x.length ≤ P) :
    (runWC bc bρ ℓ₀ s ds x).steps ≤ runWPrice C D P := by
  have hb := batchedWC_steps_le hC hf bρ (x := rotL ℓ₀ (s.folds ++ x)) (P := P)
    (by rw [length_rotL, List.length_append]; exact hP)
  have hz : (s.glued.zip ds).length ≤ D := by rw [List.length_zip]; omega
  have hl := foldl_steps_le (fun acc (cd : GluedClaim × WDesc) ↦ do
      let pt ← priced (s.folds.length + x.length + 2) (s.folds.drop cd.1.foldStart ++ x)
      let v ← cd.2.evalC pt
      priced 2 (acc + cd.1.scalar * v)) (P + 2 + inducedPrice 30 256 P + 2)
    (batchedWC bc bρ (rotL ℓ₀ (s.folds ++ x))).val (s.glued.zip ds) fun acc cd hcd ↦ by
      have := WDesc.evalC_steps_le (hds cd.2 (List.of_mem_zip hcd).2)
        (x := s.folds.drop cd.1.foldStart ++ x) (P := P)
        (by simp only [List.length_append, List.length_drop]; omega)
      simp only [bind_steps, priced_steps, priced_val]
      omega
  have : (s.glued.zip ds).length * (P + 2 + inducedPrice 30 256 P + 2 + 1) ≤
      D * (P + 2 + inducedPrice 30 256 P + 2 + 1) := Nat.mul_le_mul_right _ hz
  simp only [runWC, bind_steps, priced_steps, priced_val, runWPrice] at *
  omega

theorem runWPrice_mono {C C' D D' P P' : ℕ} (hC : C ≤ C') (hD : D ≤ D') (hP : P ≤ P') :
    runWPrice C D P ≤ runWPrice C' D' P' := by
  unfold runWPrice batchedPrice sdescPrice
  have : C * (10 * P + 20 + 64 * (5 * P + 5) + 1) ≤ C' * (10 * P' + 20 + 64 * (5 * P' + 5) + 1) :=
    Nat.mul_le_mul hC (by omega)
  have := inducedPrice_mono (n := 30) (Q := 256) (le_refl _) (le_refl _) hP
  have : D * (P + 2 + inducedPrice 30 256 P + 2 + 1) ≤
      D' * (P' + 2 + inducedPrice 30 256 P' + 2 + 1) := Nat.mul_le_mul hD (by omega)
  omega

/-- **The running weight at the doom's points**: at most `551` claims and `16` glued claims, at
most `48` folds and `35` coordinates. -/
theorem runWC_le_whirW {bc : List (SDesc × E)} (hbc : BcFits bc) (bρ : E) (ℓ₀ : ℕ)
    {s : WhirStateT} {ds : List WDesc} (hF : s.folds.length ≤ 48) (hD : ds.length ≤ 16)
    (hds : ∀ d ∈ ds, d.Fits) {x : List E} (hx : x.length ≤ 35) :
    (runWC bc bρ ℓ₀ s ds x).steps ≤ whirWPrice := by
  rw [whirWPrice]
  exact runWC_steps_le hbc.1 hbc.2 bρ ℓ₀ hD hds (by omega)

theorem stackHoldsC_steps_le {μ : ℕ} (hμ : μ ≤ 30) {claims : List (SDesc × E)}
    (hbc : BcFits claims) (ρ t : E) (q : Column μ) :
    (stackHoldsC μ claims ρ t q).steps ≤ holdPrice := by
  have hb : ∀ x, (batchedWC claims ρ (boolPoint μ x)).steps ≤ batchedPrice 551 83 := fun x ↦
    batchedWC_steps_le hbc.1 hbc.2 ρ (by rw [length_boolPoint]; omega)
  have hs := sumFin_steps_le (n := 2 ^ μ) (B := 31 + batchedPrice 551 83 + 3)
    (f := fun x ↦ do
      let b ← priced (μ + 1) (boolPoint μ x)
      let w ← batchedWC claims ρ b
      priced 3 (w * ofK (q.values.getD x 0))) fun x ↦ by
    have := hb x
    simp only [bind_steps, priced_steps, priced_val]
    omega
  have h30 : 2 ^ μ ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hμ
  have := Nat.mul_le_mul_right (31 + batchedPrice 551 83 + 3 + 1) h30
  simp only [stackHoldsC, bind_steps, step_steps]
  unfold holdPrice
  omega

/-! ## The sizes the walk keeps -/

/-- **A level's queries**: at most the level's count. -/
theorem queryFrag_length {depth t i : ℕ} {l : List Ev} {g : List ℕ × E × List (List K)}
    (h : (queryFrag depth t i).after l = some (.ret g)) : g.1.length ≤ t := by
  have hr := returns_of_after _ _ h
  unfold queryFrag at hr
  obtain ⟨qs, hqs, hr⟩ := VerifierProgram.returns_bind hr
  obtain ⟨lam, -, hr⟩ := VerifierProgram.returns_bind hr
  obtain ⟨words, -, hr⟩ := VerifierProgram.returns_bind hr
  rw [VerifierProgram.returns_ret hr]
  exact (LeanVM.Wire.sampleQueriesAux_returns depth t t hqs).1

/-- **The fold rounds** add their folds. -/
theorem foldRoundsT_folds {n : ℕ} {s : WhirStateT} {lf : List E} {l : List Ev}
    {a : WhirStateT × List E} (h : (foldRoundsT n s lf).after l = some (.ret a)) :
    a.1.folds.length = s.folds.length + n :=
  LeanVM.Wire.foldRoundsT_returns n s lf (returns_of_after _ _ h)

theorem glueT_folds_aux (lam : E) :
    ∀ (pending : List (E × List E × (List E → E))) (acc : WhirStateT × E),
      (pending.foldl (fun (acc : WhirStateT × E) (value, intro, weightAt) ↦
        let scalar := acc.2 * lam
        let s := acc.1
        ({ s with quad := List.zipWith (fun q i ↦ q + scalar * i) s.quad intro,
                  target := s.target + scalar * value,
                  glued := s.glued ++ [⟨scalar, s.folds.length, weightAt⟩] }, scalar))
        acc).1.folds = acc.1.folds
  | [], _ => rfl
  | p :: pending, acc => by
    rw [List.foldl_cons, glueT_folds_aux lam pending]

/-- **The end of a level** keeps the folds. -/
theorem glueT_folds (lam : E) (s : WhirStateT) (pending : List (E × List E × (List E → E))) :
    (glueT lam s pending).folds = s.folds :=
  glueT_folds_aux lam pending (s, 1)

theorem glueT_glued_length (lam : E) (s : WhirStateT)
    (pending : List (E × List E × (List E → E))) :
    (glueT lam s pending).glued.length = s.glued.length + pending.length := by
  have := congrArg List.length (glueT_glued lam s pending)
  simpa only [List.length_map, List.length_append] using this

/-- **A level's queries in an admissible ladder**: at most `256`. -/
theorem levelsWired_queries : ∀ (μ : ℕ) (levels : List Whir.Level),
    LeanVM.Wire.levelsWired μ levels = true → ∀ l ∈ levels, l.queries ≤ 256
  | _, [], _, _, hl => by simp at hl
  | μ, level :: rest, h, l, hl => by
    simp only [LeanVM.Wire.levelsWired, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 hl with rfl | hl
    · exact h.1.1.2.1
    · exact levelsWired_queries _ rest h.2 l hl

end
end Recursion.Steps
