/-
  Recursion.NodeExtractor.WhirCost

  The price of the WHIR opening, state-passing and compiled.
-/

module

public import Recursion.NodeExtractor.WhirInv

/-!
# The price of the WHIR opening

Prices of the compiled opening (`Recursion/NodeExtractor/WhirC.lean`) on states of the invariant
(`Inv L`), for opening states of bounded data (`WhirOk`), claims of bounded data (`StackD.Ok 64`)
and ladders of bounded shape (`LadderOk`), the hash a closure of price at most `Hc` on inputs of at
most `512` bytes:

* the running weight at the terminal point (`runWDPrice`), a level's fold rounds (`foldPrice`) and
  the tail rounds (`tailPrice`), the pending claims glued (`glueOnePrice`, `glueTwoPrice`);
* a level with a next commitment after its fold rounds (`midStepPrice`), the last level's moves
  and finish (`finStepPrice`, `finFinishPrice`);
* **the opening** (`whirPrice n Hc L`, `whirSC_cost`), `n` stacked claims.
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Cost.Library LeanVM.Parameters
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Whir.Sound

@[expose] public section

/-! ## The opening's state -/

/-- **The opening's state has bounded data**: a quadratic of at most three coefficients, at most
`30` fold challenges, at most `16` glued claims, each glued after at most `30` fold challenges with
a weight of data within `30` coordinates and `256` positions. -/
def WhirOk (d : WhirD) : Prop :=
  d.quad.length ≤ 3 ∧ d.folds.length ≤ 30 ∧ d.glued.length ≤ 14 ∧
    ∀ c ∈ d.glued, c.foldStart ≤ 30 ∧ c.weight.Ok 30 256

variable (P : MachineProgram)

/-! ## The running weight -/

/-- **The running weight at the terminal point**, `n` claims, `G` glued claims, a tail of at most
`5` challenges. -/
def runWDPrice (n G : ℕ) : ℕ :=
  batchedWDPrice n 64 35 + (weightEvalPrice 30 256 35 + 1700) * G + 3100

theorem runWDC_cost (hP : Includes P runWDC.costDeps) (cs : List StackD) (ρ : E) (ℓ₀ : ℕ) (d : WhirD)
    (x : List E) (hn : cs.length < 2 ^ 63) (hc : ∀ c ∈ cs, c.Ok 64) (hℓ : ℓ₀ ≤ 64) (hd : WhirOk d)
    (hx : x.length ≤ 5) :
    machineCost P runWDC.costIdx [encodeValue cs, encodeValue ρ, encodeValue ℓ₀, encodeValue d,
      encodeValue x] ≤ runWDPrice cs.length d.glued.length := by
  rw [runWDC.costEq P hP]
  obtain ⟨-, hf, hg, hgl⟩ := hd
  have h1 := append_cost P (by includes) d.folds x
  have h2 := rotDC_cost P (by includes) ℓ₀ (d.folds ++ x) hℓ
  rw [List.length_append] at h2
  have hrl : (rotD ℓ₀ (d.folds ++ x)).length ≤ 35 := by
    simp only [rotD, List.length_append, List.length_drop, List.length_take]; omega
  have h3 := batchedWDC_cost P (by includes) 64 cs ρ (rotD ℓ₀ (d.folds ++ x)) hn hc (by omega)
  have h3' : batchedWDPrice cs.length 64 (rotD ℓ₀ (d.folds ++ x)).length ≤ batchedWDPrice cs.length 64 35 := by
    unfold batchedWDPrice stackWeightPrice
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
  have h4 := listFoldl_le P (by includes)
    (fun weight (c : GluedD) ↦ weight + c.scalar * c.weight.eval (d.folds.drop c.foldStart ++ x))
    (.closure runWDC.lam0.costIdx [encodeValue d, encodeValue x])
    (fun a b ↦ RunsApp.of_spec (runWDC.lam0.costSpec P (by includes) d x a b))
    (weightEvalPrice 30 256 35 + 1680) (fun _ ↦ True) d.glued (batchedWD cs ρ (rotD ℓ₀ (d.folds ++ x)))
    trivial
    (fun acc _ c hc' ↦ ⟨trivial, by
      rw [appCost_fn, List.cons_append, List.cons_append, List.nil_append,
        runWDC.lam0.costEq P (by includes)]
      obtain ⟨hfs, hw⟩ := hgl c hc'
      have a1 := drop_cost P (by includes) c.foldStart d.folds (by omega)
      have a2 := append_cost P (by includes) (d.folds.drop c.foldStart) x
      have hl : (d.folds.drop c.foldStart ++ x).length ≤ 35 := by
        simp only [List.length_append, List.length_drop]; omega
      have a3 := weightEvalC_cost P (by includes) 30 256 c.weight (d.folds.drop c.foldStart ++ x) hw
        (by omega)
      have a4 : weightEvalPrice 30 256 (d.folds.drop c.foldStart ++ x).length ≤
          weightEvalPrice 30 256 35 := by
        unfold weightEvalPrice inducedWeightPrice inducedProductPrice
        have := Nat.mul_le_mul_left (30 * (62 + 1) + 2900) hl
        nlinarith
      rw [List.length_drop] at a2
      simp only [List.length_cons, List.length_nil]
      omega⟩)
  unfold runWDPrice
  have e : (weightEvalPrice 30 256 35 + 1680 + 11) * d.glued.length ≤
      (weightEvalPrice 30 256 35 + 1700) * d.glued.length := Nat.mul_le_mul_right _ (by omega)
  omega

/-! ## The fold rounds and the tail rounds -/

/-- **A level's fold rounds**, `n` rounds. -/
def foldPrice (n : ℕ) : ℕ := n * (sampleSPrice + roundPrice 3 + 9000) + 20

theorem foldRoundsS_spec : ∀ (n : ℕ) (d : WhirD) (lf : List E) (s : VerifierProgramState) {L : ℕ}
    {r : (WhirD × List E) × VerifierProgramState}, Inv L s → d.quad.length ≤ 3 →
    foldRoundsS n d lf s = some r →
    Inv L r.2 ∧ r.2.roots = s.roots ∧ r.1.1.quad.length ≤ 3 ∧
      r.1.1.folds.length = d.folds.length + n ∧ r.1.1.glued = d.glued ∧ r.1.2.length = lf.length + n
  | 0, d, lf, s, L, r, h, hq, hr => by
    simp only [foldRoundsS, Option.some.injEq] at hr; subst hr; exact ⟨h, rfl, hq, rfl, rfl, rfl⟩
  | n + 1, d, lf, s, L, r, h, hq, hr => by
    simp only [foldRoundsS] at hr
    rcases h2 : roundPlainS 3 (polyEval d.quad (sampleS s).1) (sampleS s).2 with _ | ⟨quad, s2⟩
    · simp [h2] at hr
    · simp only [h2] at hr
      obtain ⟨i1, e1⟩ := sampleS_inv h
      obtain ⟨i2, e2⟩ := roundPlainS_inv i1 h2
      have hl := roundPlainS_length (by norm_num) h2
      obtain ⟨i3, e3, q3, f3, g3, l3⟩ := foldRoundsS_spec n _ _ _ i2 (by simp only at hl ⊢; omega) hr
      simp only [List.length_append, List.length_singleton] at f3 l3 g3
      exact ⟨i3, e3.trans (e2.trans e1), q3, by omega, g3, by omega⟩

theorem foldRoundsS_cost (hP : Includes P Auto.Recursion.NodeExtractor.foldRoundsS.c1273.costDeps) :
    ∀ (n : ℕ) (d : WhirD) (lf : List E) (s : VerifierProgramState) {L : ℕ}, Inv L s →
      d.quad.length ≤ 3 → d.folds.length + n ≤ 64 → lf.length + n ≤ 64 →
      machineCost P Auto.Recursion.NodeExtractor.foldRoundsS.c1273.costIdx
        [encodeValue n, encodeValue d, encodeValue lf, encodeValue s] ≤ foldPrice n
  | 0, d, lf, s, L, _, _, _, _ => by
    rw [Auto.Recursion.NodeExtractor.foldRoundsS.c1273.costEq_zero P hP]; unfold foldPrice; omega
  | n + 1, d, lf, s, L, h, hq, hf, hl => by
    rw [Auto.Recursion.NodeExtractor.foldRoundsS.c1273.costEq_succ P hP,
      limbs_of_lt (by omega : n + 1 < 2 ^ 64)]
    have h1 := sampleSC_cost P (by includes) s h.1
    rcases hs : sampleS s with ⟨c, s1⟩
    have i1 : Inv L s1 := by have := (sampleS_inv h).1; rw [hs] at this; exact this
    simp only
    have p1 := polyEvalC_cost P (by includes) d.quad c
    have r1 := roundPlainSC_cost P (by includes) 3 (polyEval d.quad c) s1 (by norm_num) i1.1
    have e : (n + 1) * (sampleSPrice + roundPrice 3 + 9000) =
        n * (sampleSPrice + roundPrice 3 + 9000) + (sampleSPrice + roundPrice 3 + 9000) := by ring
    unfold foldPrice
    rcases h2 : roundPlainS 3 (polyEval d.quad c) s1 with _ | ⟨quad, s2⟩
    · simp only; omega
    · simp only
      obtain ⟨i2, -⟩ := roundPlainS_inv i1 h2
      have hl2 := roundPlainS_length (by norm_num) h2
      have a1 := append_cost P (by includes) d.folds [c]
      have a2 := append_cost P (by includes) lf [c]
      have hrec := foldRoundsS_cost hP n ⟨polyEval d.quad c, quad, d.folds ++ [c], d.glued⟩ (lf ++ [c]) s2 i2
        (by simp only at hl2 ⊢; omega) (by simp only [List.length_append, List.length_singleton]; omega)
        (by simp only [List.length_append, List.length_singleton]; omega)
      unfold foldPrice at hrec
      simp only at hl2
      omega

/-- **The tail rounds**, `n` rounds. -/
def tailPrice (n : ℕ) : ℕ := n * (sampleSPrice + roundPrice 3 + 9000) + 20

theorem tailRoundsS_spec : ∀ (n : ℕ) (target : E) (quad : List E) (s : VerifierProgramState) {L : ℕ}
    {r : (List E × E) × VerifierProgramState}, Inv L s → tailRoundsS n target quad s = some r →
    Inv L r.2 ∧ r.1.1.length ≤ n
  | 0, _, _, _, L, r, h, hr => by
    simp only [tailRoundsS, Option.some.injEq] at hr; subst hr; exact ⟨h, le_rfl⟩
  | n + 1, target, quad, s, L, r, h, hr => by
    simp only [tailRoundsS] at hr
    obtain ⟨i1, -⟩ := sampleS_inv h
    split at hr
    · obtain rfl := Option.some.inj hr; exact ⟨i1, by simp⟩
    · rcases h2 : roundPlainS 3 (polyEval quad (sampleS s).1) (sampleS s).2 with _ | ⟨quad', s2⟩
      · simp [h2] at hr
      · simp only [h2] at hr
        obtain ⟨i2, -⟩ := roundPlainS_inv i1 h2
        obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
        obtain ⟨i3, l3⟩ := tailRoundsS_spec n _ _ _ i2 ht
        exact ⟨i3, by simp only [List.length_cons]; omega⟩

theorem tailRoundsS_cost (hP : Includes P Auto.Recursion.NodeExtractor.tailRoundsS.c1276.costDeps) :
    ∀ (n : ℕ) (target : E) (quad : List E) (s : VerifierProgramState) {L : ℕ}, Inv L s →
      quad.length ≤ 3 → n < 2 ^ 64 →
      machineCost P Auto.Recursion.NodeExtractor.tailRoundsS.c1276.costIdx
        [encodeValue n, encodeValue target, encodeValue quad, encodeValue s] ≤ tailPrice n
  | 0, _, _, _, L, _, _, _ => by
    rw [Auto.Recursion.NodeExtractor.tailRoundsS.c1276.costEq_zero P hP]; unfold tailPrice; omega
  | n + 1, target, quad, s, L, h, hq, hn => by
    rw [Auto.Recursion.NodeExtractor.tailRoundsS.c1276.costEq_succ P hP, limbs_of_lt hn,
      limbs_of_lt (by omega : n < 2 ^ 64)]
    have h1 := sampleSC_cost P (by includes) s h.1
    rcases hs : sampleS s with ⟨c, s1⟩
    have i1 : Inv L s1 := by have := (sampleS_inv h).1; rw [hs] at this; exact this
    simp only
    have p1 := polyEvalC_cost P (by includes) quad c
    have e : (n + 1) * (sampleSPrice + roundPrice 3 + 9000) =
        n * (sampleSPrice + roundPrice 3 + 9000) + (sampleSPrice + roundPrice 3 + 9000) := by ring
    unfold tailPrice
    split
    · have : 0 ≤ n * (sampleSPrice + roundPrice 3 + 9000) := Nat.zero_le _
      omega
    · have r1 := roundPlainSC_cost P (by includes) 3 (polyEval quad c) s1 (by norm_num) i1.1
      rcases h2 : roundPlainS 3 (polyEval quad c) s1 with _ | ⟨quad', s2⟩
      · simp only; omega
      · simp only
        obtain ⟨i2, -⟩ := roundPlainS_inv i1 h2
        have hl2 := roundPlainS_length (by norm_num) h2
        have hrec := tailRoundsS_cost hP n (polyEval quad c) quad' s2 i2 (by simp only at hl2; omega) (by omega)
        have m1 := optionMap_cost P (by includes) _ (.closure tailRoundsSC.lam0.costIdx [encodeValue c])
          (fun r ↦ RunsApp.of_spec (tailRoundsSC.lam0.costSpec P (by includes) c r)) 40
          (tailRoundsS n (polyEval quad c) quad' s2) (fun r _ ↦ by
            rw [appCost_fn, List.cons_append, List.nil_append, tailRoundsSC.lam0.costEq P (by includes)]
            simp)
        unfold tailPrice at hrec
        omega

/-! ## The glue -/

/-- **One pending claim glued.** -/
def glueStepPrice : ℕ := 25000

theorem glueTD_step_cost (hP : Includes P glueTDC.costDeps) (lam : E) (acc : WhirD × E)
    (c : E × List E × WeightD) (hq : acc.1.quad.length ≤ 3) (hf : acc.1.folds.length ≤ 30)
    (hg : acc.1.glued.length ≤ 17) :
    appCost P (.closure glueTDC.lam0.costIdx [encodeValue lam]) [encodeValue acc, encodeValue c] ≤
      glueStepPrice := by
  simp only [appCost_fn, List.cons_append, List.nil_append]
  rw [glueTDC.lam0.costEq P (by includes)]
  obtain ⟨d, sc⟩ := acc
  obtain ⟨v, intro, w⟩ := c
  simp only at hq hf hg ⊢
  have h1 := listZipWith_le P (by includes) (fun q i : E ↦ q + sc * lam * i)
    (.closure glueTDC.lam0.lam0.costIdx [encodeValue sc, encodeValue lam])
    (fun a b ↦ RunsApp.of_spec (glueTDC.lam0.lam0.costSpec P (by includes) sc lam a b)) 6000 d.quad intro
    (fun a _ b _ ↦ by
      rw [appCost_fn, List.cons_append, List.cons_append, List.nil_append,
        glueTDC.lam0.lam0.costEq P (by includes)]
      norm_num)
  have h2 := length_cost P (by includes) d.folds (by omega)
  have h3 := append_cost P (by includes) d.glued [⟨sc * lam, d.folds.length, w⟩]
  have : min d.quad.length intro.length ≤ 3 := le_trans (min_le_left _ _) hq
  unfold glueStepPrice
  simp only [List.length_cons, List.length_nil]
  omega

theorem glueMidD_quad (μ i : ℕ) (d : WhirD) (lf : List E) (m : MidValues) :
    (glueMidD μ i d lf m).quad.length ≤ d.quad.length := by
  simp only [glueMidD, glueTD, List.foldl_cons, List.foldl_nil, List.length_zipWith]
  omega

theorem glueMidD_folds (μ i : ℕ) (d : WhirD) (lf : List E) (m : MidValues) :
    (glueMidD μ i d lf m).folds = d.folds := rfl

theorem glueMidD_glued (μ i : ℕ) (d : WhirD) (lf : List E) (m : MidValues) :
    ∃ a b, (glueMidD μ i d lf m).glued = d.glued ++
      [⟨a, d.folds.length, .ood m.z⟩,
        ⟨b, d.folds.length, .induced (μ - d.folds.length) m.qs (powers m.lam m.qs.length)⟩] :=
  ⟨1 * m.lam, 1 * m.lam * m.lam, by
    simp only [glueMidD, glueTD, List.foldl_cons, List.foldl_nil, List.append_assoc, List.cons_append,
      List.nil_append]⟩

theorem glueFinD_quad (μ i : ℕ) (d : WhirD) (lf : List E) (qs : List ℕ) (lam : E)
    (rows : List (List K)) (hq : List E) :
    (glueFinD μ i d lf qs lam rows hq).quad.length ≤ d.quad.length := by
  simp only [glueFinD, glueTD, List.foldl_cons, List.foldl_nil, List.length_zipWith]
  omega

theorem glueFinD_folds (μ i : ℕ) (d : WhirD) (lf : List E) (qs : List ℕ) (lam : E)
    (rows : List (List K)) (hq : List E) :
    (glueFinD μ i d lf qs lam rows hq).folds = d.folds := rfl

theorem glueFinD_glued (μ i : ℕ) (d : WhirD) (lf : List E) (qs : List ℕ) (lam : E)
    (rows : List (List K)) (hq : List E) :
    ∃ a, (glueFinD μ i d lf qs lam rows hq).glued = d.glued ++
      [⟨a, d.folds.length, .induced (μ - d.folds.length) qs (powers lam qs.length)⟩] :=
  ⟨1 * lam, rfl⟩

/-- **Pending claims glued** (`glueTD`). -/
theorem glueTDC_cost (hP : Includes P glueTDC.costDeps) (lam : E) (d : WhirD)
    (pending : List (E × List E × WeightD)) (hq : d.quad.length ≤ 3) (hf : d.folds.length ≤ 30)
    (hg : d.glued.length + pending.length ≤ 17) :
    machineCost P glueTDC.costIdx [encodeValue lam, encodeValue d, encodeValue pending] ≤
      (glueStepPrice + 11) * pending.length + 20 := by
  rw [glueTDC.costEq P hP]
  have := listFoldl_le_idx P (by includes) _ (.closure glueTDC.lam0.costIdx [encodeValue lam])
    (fun a b ↦ RunsApp.of_spec (glueTDC.lam0.costSpec P (by includes) lam a b)) glueStepPrice
    (fun k (acc : WhirD × E) ↦ acc.1.quad.length ≤ 3 ∧ acc.1.folds.length ≤ 30 ∧
      acc.1.glued.length + k ≤ 17) pending
    (fun k acc hacc c _ ↦ by
      refine ⟨?_, glueTD_step_cost P hP lam acc c hacc.1 hacc.2.1 (by omega)⟩
      obtain ⟨d', sc⟩ := acc
      obtain ⟨v, intro, w⟩ := c
      obtain ⟨q1, f1, g1⟩ := hacc
      simp only [List.length_zipWith, List.length_append, List.length_singleton] at q1 f1 g1 ⊢
      omega) pending (d, 1) (fun b hb ↦ hb) ⟨hq, hf, by simpa using hg⟩
  omega

/-- **The state glued at a level with a next commitment** (`glueMidD`), `n` positions. -/
def glueMidPrice (n : ℕ) : ℕ := enfOfPrice 6 n + 330 * n + 2 * glueStepPrice + 500

theorem glueMidDC_cost (hP : Includes P glueMidDC.costDeps) (μ i : ℕ) (d : WhirD) (lf : List E)
    (m : MidValues) (hμ : μ < 2 ^ 64) (hi : i < 2 ^ 64) (hd : WhirOk d) (hlf : lf.length ≤ 6)
    (hq : m.qs.length ≤ 226) (hw : ∀ row ∈ m.rows, row.length ≤ 64) (hn : m.rows.length ≤ m.qs.length) :
    machineCost P glueMidDC.costIdx [encodeValue μ, encodeValue i, encodeValue d, encodeValue lf,
      encodeValue m] ≤ glueMidPrice m.qs.length := by
  obtain ⟨hdq, hdf, hdg, -⟩ := hd
  rw [glueMidDC.costEq P hP, limbs_of_lt hμ, limbs_of_lt (by omega : d.folds.length < 2 ^ 64)]
  have h1 := enfOfC_cost P (by includes) i lf m.qs m.lam m.rows hi (by omega) hw hn
  have h1' : enfOfPrice lf.length m.qs.length ≤ enfOfPrice 6 m.qs.length := by
    unfold enfOfPrice enforcedSumPrice
    have a := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hlf
    have b := Nat.mul_le_mul hlf (show 2100 * 2 ^ lf.length + 40 ≤ 2100 * 2 ^ 6 + 40 by omega)
    have c := Nat.mul_le_mul_right m.qs.length (show 9000 * 2 ^ lf.length + 1400 ≤ 9000 * 2 ^ 6 + 1400 by omega)
    omega
  have h2 := length_cost P (by includes) d.folds (by omega)
  have h3 := length_cost P (by includes) m.qs (by omega)
  have h4 := powersC_cost P (by includes) m.lam m.qs.length (by omega)
  have g := glueTDC_cost P (by includes) m.lam d
    [(m.y, m.hy, .ood m.z), (enfOf i lf m.qs m.lam m.rows, m.hq,
      .induced (μ - d.folds.length) m.qs (powers m.lam m.qs.length))] hdq hdf
    (by simp only [List.length_cons, List.length_nil]; omega)
  simp only [List.length_cons, List.length_nil] at g
  unfold glueMidPrice
  omega

/-- **The state glued at the last level** (`glueFinD`), `n` positions. -/
def glueFinPrice (n : ℕ) : ℕ := enfOfPrice 6 n + 330 * n + glueStepPrice + 500

theorem glueFinDC_cost (hP : Includes P glueFinDC.costDeps) (μ i : ℕ) (d : WhirD) (lf : List E)
    (qs : List ℕ) (lam : E) (rows : List (List K)) (hq' : List E) (hμ : μ < 2 ^ 64) (hi : i < 2 ^ 64)
    (hd : WhirOk d) (hlf : lf.length ≤ 6) (hq : qs.length ≤ 226) (hw : ∀ row ∈ rows, row.length ≤ 64)
    (hn : rows.length ≤ qs.length) :
    machineCost P glueFinDC.costIdx [encodeValue μ, encodeValue i, encodeValue d, encodeValue lf,
      encodeValue qs, encodeValue lam, encodeValue rows, encodeValue hq'] ≤ glueFinPrice qs.length := by
  obtain ⟨hdq, hdf, hdg, -⟩ := hd
  rw [glueFinDC.costEq P hP, limbs_of_lt hμ, limbs_of_lt (by omega : d.folds.length < 2 ^ 64)]
  have h1 := enfOfC_cost P (by includes) i lf qs lam rows hi (by omega) hw hn
  have h1' : enfOfPrice lf.length qs.length ≤ enfOfPrice 6 qs.length := by
    unfold enfOfPrice enforcedSumPrice
    have a := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hlf
    have b := Nat.mul_le_mul hlf (show 2100 * 2 ^ lf.length + 40 ≤ 2100 * 2 ^ 6 + 40 by omega)
    have c := Nat.mul_le_mul_right qs.length (show 9000 * 2 ^ lf.length + 1400 ≤ 9000 * 2 ^ 6 + 1400 by omega)
    omega
  have h2 := length_cost P (by includes) d.folds (by omega)
  have h3 := length_cost P (by includes) qs (by omega)
  have h4 := powersC_cost P (by includes) lam qs.length (by omega)
  have g := glueTDC_cost P (by includes) lam d
    [(enfOf i lf qs lam rows, hq', .induced (μ - d.folds.length) qs (powers lam qs.length))] hdq hdf
    (by simp only [List.length_cons, List.length_nil]; omega)
  simp only [List.length_cons, List.length_nil] at g
  unfold glueFinPrice
  omega

/-! ## A level after its fold rounds -/

/-- **What a level with a next commitment returns after its fold rounds**: the state's invariant,
one more root, an out-of-domain point of `μ - len` coordinates, at most `226` positions below
`2^depth`, one row of at most `64` words per position. -/
theorem midStepS_spec (H : Bytes → Option Digest) (μ i : ℕ) (level next : Whir.Level) (len : ℕ)
    (lf : List E) {L : ℕ} {s : VerifierProgramState} (h : Inv L s)
    (hh : μ - len - next.fold + next.logInvRate ≤ 64) (hw : 3 * 2 ^ next.fold ≤ 64)
    (hq : level.queries ≤ 226) {r : MidValues × VerifierProgramState}
    (hr : midStepS H μ i level next len lf s = some r) :
    Inv L r.2 ∧ r.2.roots.length = s.roots.length + 1 ∧ r.1.z.length = μ - len ∧
      r.1.qs.length ≤ 226 ∧ (∀ q ∈ r.1.qs, q < 2 ^ (μ - len + level.logInvRate)) ∧
      r.1.rows.length = r.1.qs.length ∧ ∀ row ∈ r.1.rows, row.length ≤ 64 := by
  unfold midStepS at hr
  rcases h1 : commitS (μ - len - next.fold + next.logInvRate) (3 * 2 ^ next.fold) s with _ | s1
  · simp [h1] at hr
  simp only [h1] at hr
  obtain ⟨i1, e1⟩ := commitS_inv h hh hw h1
  rcases h2 : sampleNS (μ - len) s1 with ⟨z, s2⟩
  obtain ⟨i2, e2⟩ := sampleNS_inv (μ - len) i1
  rw [h2] at i2 e2
  have hz : z.length = μ - len := by
    have := length_sampleNS (μ - len) s1; rw [h2] at this; exact this
  simp only [h2] at hr
  rcases h3 : readS s2 with _ | ⟨y, s3⟩
  · simp [h3] at hr
  simp only [h3] at hr
  obtain ⟨i3, e3⟩ := readS_inv i2 h3
  rcases h4 : roundPlainS 3 y s3 with _ | ⟨hy, s4⟩
  · simp [h4] at hr
  simp only [h4] at hr
  obtain ⟨i4, e4⟩ := roundPlainS_inv i3 h4
  rcases h5 : grindS Whir.queryGrindingBits s4 with _ | s5
  · simp [h5] at hr
  simp only [h5] at hr
  obtain ⟨i5, e5⟩ := grindS_inv i4 h5
  rcases h6 : sampleQueriesS (μ - len + level.logInvRate) level.queries level.queries s5 with ⟨qs, s6⟩
  obtain ⟨i6, e6⟩ := sampleQueriesS_inv (μ - len + level.logInvRate) level.queries level.queries i5
  rw [h6] at i6 e6
  have hql := length_sampleQueriesS_le (μ - len + level.logInvRate) level.queries level.queries s5
  have hqlt := mem_sampleQueriesS_lt (μ - len + level.logInvRate) level.queries level.queries s5
  rw [h6] at hql hqlt
  simp only at hql
  simp only [h6] at hr
  rcases h7 : sampleS s6 with ⟨lam, s7⟩
  obtain ⟨i7, e7⟩ := sampleS_inv i6
  rw [h7] at i7 e7
  simp only [h7] at hr
  rcases h8 : queryS H i qs s7 with _ | ⟨rows, s8⟩
  · simp [h8] at hr
  simp only [h8] at hr
  obtain ⟨i8, e8, l8, w8⟩ := queryS_inv H i7 h8
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
  obtain ⟨i9, e9⟩ := roundPlainS_inv i8 ht
  simp only at e8 l8 w8 ⊢
  refine ⟨i9, ?_, hz, by omega, hqlt, l8, w8⟩
  rw [e9, e8, e7, e6, e5, e4, e3, e2, e1]

/-- **A level with a next commitment after its fold rounds**, the state holding `r` roots. -/
def midStepPrice (Hc L r : ℕ) : ℕ :=
  commitPrice r + (sampleSPrice + 30) * 30 + readSPrice + 2 * roundPrice 3 + grindPrice +
    sampleQueriesPrice 226 + sampleSPrice + queryPrice (r + 1) L 64 64 Hc 226 + enfOfPrice 6 226 + 400

theorem midStepSC_cost (hP : Includes P midStepSC.costDeps) (H : Bytes → Option Digest)
    (hVal : MachineValue) (hH : ∀ x, RunsApp P hVal [encodeValue x] (encodeValue (H x))) (Hc : ℕ)
    (hHc : ∀ x : Bytes, x.length ≤ 512 → appCost P hVal [encodeValue x] ≤ Hc)
    (μ i : ℕ) (level next : Whir.Level) (len : ℕ) (lf : List E) {L : ℕ} (s : VerifierProgramState)
    (h : Inv L s) (hμ : μ ≤ 30) (hlen : len ≤ 30) (hi : i < 2 ^ 64) (hlf : lf.length ≤ 6) (hnf : next.fold ≤ 4)
    (hnr : next.logInvRate ≤ 20) (hlr : level.logInvRate ≤ 20) (hq : level.queries ≤ 226) :
    machineCost P midStepSC.costIdx [hVal, encodeValue μ, encodeValue i, encodeValue level,
      encodeValue next, encodeValue len, encodeValue lf, encodeValue s] ≤
      midStepPrice Hc L s.roots.length := by
  rw [midStepSC.costEq P hP H hVal hH]
  have p1 : 2 ^ next.fold ≤ 16 := le_trans (Nat.pow_le_pow_right (by norm_num) hnf) (by norm_num)
  have p2 : 1 <<< next.fold < 2 ^ 64 := by rw [Nat.one_shiftLeft]; omega
  rw [limbs_of_lt (by omega : μ < 2 ^ 64), limbs_of_lt (by omega : μ - len < 2 ^ 64),
    limbs_of_lt (by omega : next.fold < 2 ^ 64), limbs_of_lt (by omega : μ - len - next.fold + next.logInvRate < 2 ^ 64),
    limbs_of_lt (by omega : μ - len - next.fold < 2 ^ 64), limbs_of_lt (by omega : next.logInvRate < 2 ^ 64),
    limbs_of_lt p2, limbs_of_lt (by omega : 3 * 2 ^ next.fold < 2 ^ 64),
    limbs_of_lt (by omega : 2 ^ next.fold < 2 ^ 64), limbs_of_lt (by omega : μ - len + level.logInvRate < 2 ^ 64),
    limbs_of_lt (by omega : level.logInvRate < 2 ^ 64)]
  rw [limbs_of_lt (by omega : len < 2 ^ 64)]
  simp only [max_self]
  have c1 := commitSC_cost P (by includes) (μ - len - next.fold + next.logInvRate) (3 * 2 ^ next.fold) s h.1
  unfold midStepPrice
  rcases h1 : commitS (μ - len - next.fold + next.logInvRate) (3 * 2 ^ next.fold) s with _ | s1
  · simp only; omega
  simp only
  obtain ⟨i1, e1⟩ := commitS_inv h (by omega) (by omega) h1
  have c2 := sampleNS_cost P (by includes) (μ - len) s1 (by omega) i1.1
  have c2' : (sampleSPrice + 30) * (μ - len) ≤ (sampleSPrice + 30) * 30 := Nat.mul_le_mul_left _ (by omega)
  rcases h2 : sampleNS (μ - len) s1 with ⟨z, s2⟩
  obtain ⟨i2, -⟩ := sampleNS_inv (μ - len) i1
  rw [h2] at i2
  simp only
  have c3 := readSC_cost P (by includes) s2 i2.1
  rcases h3 : readS s2 with _ | ⟨y, s3⟩
  · simp only; omega
  simp only
  obtain ⟨i3, -⟩ := readS_inv i2 h3
  have c4 := roundPlainSC_cost P (by includes) 3 y s3 (by norm_num) i3.1
  rcases h4 : roundPlainS 3 y s3 with _ | ⟨hy, s4⟩
  · simp only; omega
  simp only
  obtain ⟨i4, -⟩ := roundPlainS_inv i3 h4
  have c5 := grindSC_cost P (by includes) Whir.queryGrindingBits (by decide) s4 i4.1
  rcases h5 : grindS Whir.queryGrindingBits s4 with _ | s5
  · simp only; omega
  simp only
  obtain ⟨i5, e5⟩ := grindS_inv i4 h5
  have c6 := sampleQueriesS_cost P (by includes) (μ - len + level.logInvRate) (by omega) level.queries
    level.queries s5 (by omega) (by omega) i5.1
  have c6' : sampleQueriesPrice level.queries ≤ sampleQueriesPrice 226 := by
    unfold sampleQueriesPrice; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hq) _
  rcases h6 : sampleQueriesS (μ - len + level.logInvRate) level.queries level.queries s5 with ⟨qs, s6⟩
  obtain ⟨i6, e6⟩ := sampleQueriesS_inv (μ - len + level.logInvRate) level.queries level.queries i5
  rw [h6] at i6 e6
  have hql := length_sampleQueriesS_le (μ - len + level.logInvRate) level.queries level.queries s5
  have hqlt := mem_sampleQueriesS_lt (μ - len + level.logInvRate) level.queries level.queries s5
  rw [h6] at hql hqlt
  simp only at hql e6
  simp only
  have c7 := sampleSC_cost P (by includes) s6 i6.1
  rcases h7 : sampleS s6 with ⟨lam, s7⟩
  obtain ⟨i7, e7⟩ := sampleS_inv i6
  rw [h7] at i7 e7
  simp only
  have hroots : s7.roots.length = s.roots.length + 1 := by
    simp only at e7; rw [e7, e6, e5]
    have := (readS_inv i2 h3).2; have := (roundPlainS_inv i3 h4).2
    have := (sampleNS_inv (μ - len) i1).2; rw [h2] at this
    simp_all
  have c8 := querySC_cost P (by includes) H hVal hH Hc hHc i qs s7 64 L (by norm_num) hi
    (fun q hq' ↦ lt_of_lt_of_le (hqlt q hq') (Nat.pow_le_pow_right (by norm_num) (by omega))) i7.2.1 i7.2.2
  have c8' : queryPrice s7.roots.length L 64 64 Hc qs.length ≤ queryPrice (s.roots.length + 1) L 64 64 Hc 226 := by
    rw [hroots]; unfold queryPrice openPhasePrice
    have a := Nat.mul_le_mul_left (L + 20) (show qs.length + 1 ≤ 226 + 1 by omega)
    have b := Nat.mul_le_mul_right (openOnePrice 64 64 Hc + 15 * (64 + 64) + 160) (show qs.length ≤ 226 by omega)
    omega
  rcases h8 : queryS H i qs s7 with _ | ⟨rows, s8⟩
  · simp only; omega
  simp only
  obtain ⟨i8, -, l8, w8⟩ := queryS_inv H i7 h8
  simp only at l8 w8
  have c9 := enfOfC_cost P (by includes) i lf qs lam rows hi (by omega) w8 (by omega)
  have c9' : enfOfPrice lf.length qs.length ≤ enfOfPrice 6 226 := by
    unfold enfOfPrice enforcedSumPrice
    have a := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hlf
    have b := Nat.mul_le_mul hlf (show 2100 * 2 ^ lf.length + 40 ≤ 2100 * 2 ^ 6 + 40 by omega)
    have c := Nat.mul_le_mul (show 9000 * 2 ^ lf.length + 1400 ≤ 9000 * 2 ^ 6 + 1400 by omega)
      (show qs.length ≤ 226 by omega)
    omega
  have c10 := roundPlainSC_cost P (by includes) 3 (enfOf i lf qs lam rows) s8 (by norm_num) i8.1
  have c11 := optionMap_cost P (by includes) _ (.closure midStepSC.lam0.costIdx [encodeValue rows,
    encodeValue lam, encodeValue qs, encodeValue hy, encodeValue y, encodeValue z])
    (fun r ↦ RunsApp.of_spec (midStepSC.lam0.costSpec P (by includes) rows lam qs hy y z r)) 40
    (roundPlainS 3 (enfOf i lf qs lam rows) s8) (fun r _ ↦ by
      simp only [appCost_fn, List.cons_append, List.nil_append]
      rw [midStepSC.lam0.costEq P (by includes)]
      simp)
  omega

/-- **What the last level returns after its fold rounds**: the state's invariant, the roots kept, a
residual of `2^(μ - len)` entries, at most `226` positions below `2^depth`, one row of at most `64`
words per position. -/
theorem finStepS_spec (H : Bytes → Option Digest) (μ i : ℕ) (level : Whir.Level) (len : ℕ) {L : ℕ}
    {s : VerifierProgramState} (h : Inv L s) (hq : level.queries ≤ 226)
    {r : FinValues × VerifierProgramState} (hr : finStepS H μ i level len s = some r) :
    Inv L r.2 ∧ r.2.roots = s.roots ∧ r.1.residual.length = 2 ^ (μ - len) ∧ r.1.qs.length ≤ 226 ∧
      (∀ q ∈ r.1.qs, q < 2 ^ (μ - len + level.logInvRate)) ∧ r.1.rows.length = r.1.qs.length ∧
      ∀ row ∈ r.1.rows, row.length ≤ 64 := by
  unfold finStepS at hr
  rcases h1 : readNS (2 ^ (μ - len)) s with _ | ⟨res, s1⟩
  · simp [h1] at hr
  simp only [h1] at hr
  obtain ⟨i1, e1⟩ := readNS_inv _ h h1
  have l1 := readNS_length _ _ h1
  rcases h2 : grindS Whir.queryGrindingBits s1 with _ | s2
  · simp [h2] at hr
  simp only [h2] at hr
  obtain ⟨i2, e2⟩ := grindS_inv i1 h2
  rcases h3 : sampleQueriesS (μ - len + level.logInvRate) level.queries level.queries s2 with ⟨qs, s3⟩
  obtain ⟨i3, e3⟩ := sampleQueriesS_inv (μ - len + level.logInvRate) level.queries level.queries i2
  rw [h3] at i3 e3
  have hql := length_sampleQueriesS_le (μ - len + level.logInvRate) level.queries level.queries s2
  have hqlt := mem_sampleQueriesS_lt (μ - len + level.logInvRate) level.queries level.queries s2
  rw [h3] at hql hqlt
  simp only at hql e3
  simp only [h3] at hr
  rcases h4 : sampleS s3 with ⟨lam, s4⟩
  obtain ⟨i4, e4⟩ := sampleS_inv i3
  rw [h4] at i4 e4
  simp only [h4] at hr
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
  obtain ⟨i5, e5, l5, w5⟩ := queryS_inv H i4 ht
  simp only at l1 e4 ⊢
  exact ⟨i5, by rw [e5, e4, e3, e2, e1], l1, by omega, hqlt, l5, w5⟩

/-- **The last level after its fold rounds, up to its query group**, the state holding `r` roots. -/
def finStepPrice (Hc L r : ℕ) : ℕ :=
  (readSPrice + 60) * 32 + grindPrice + sampleQueriesPrice 226 + sampleSPrice +
    queryPrice r L 64 64 Hc 226 + 300

theorem finStepSC_cost (hP : Includes P finStepSC.costDeps) (H : Bytes → Option Digest)
    (hVal : MachineValue) (hH : ∀ x, RunsApp P hVal [encodeValue x] (encodeValue (H x))) (Hc : ℕ)
    (hHc : ∀ x : Bytes, x.length ≤ 512 → appCost P hVal [encodeValue x] ≤ Hc)
    (μ i : ℕ) (level : Whir.Level) (len : ℕ) {L : ℕ} (s : VerifierProgramState) (h : Inv L s)
    (hμ : μ ≤ 30) (hlen : μ ≤ len + 5) (hlen' : len ≤ 30) (hi : i < 2 ^ 64)
    (hlr : level.logInvRate ≤ 20) (hq : level.queries ≤ 226) :
    machineCost P finStepSC.costIdx [hVal, encodeValue μ, encodeValue i, encodeValue level,
      encodeValue len, encodeValue s] ≤ finStepPrice Hc L s.roots.length := by
  rw [finStepSC.costEq P hP H hVal hH]
  have p1 : 2 ^ (μ - len) ≤ 32 :=
    le_trans (Nat.pow_le_pow_right (n := 2) (by norm_num) (show μ - len ≤ 5 by omega)) (by norm_num)
  have p2 : 1 <<< (μ - len) < 2 ^ 64 := by rw [Nat.one_shiftLeft]; omega
  by_cases hl64 : len < 2 ^ 64
  · rw [limbs_of_lt (by omega : μ < 2 ^ 64), limbs_of_lt hl64, limbs_of_lt p2,
      limbs_of_lt (by omega : μ - len < 2 ^ 64), limbs_of_lt (by omega : μ - len + level.logInvRate < 2 ^ 64),
      limbs_of_lt (by omega : level.logInvRate < 2 ^ 64)]
    simp only [max_self]
    have c1 := readNS_cost P (by includes) (2 ^ (μ - len)) s (by omega) h.1
    have c1' : (readSPrice + 60) * 2 ^ (μ - len) ≤ (readSPrice + 60) * 32 := Nat.mul_le_mul_left _ p1
    unfold finStepPrice
    rcases h1 : readNS (2 ^ (μ - len)) s with _ | ⟨res, s1⟩
    · simp only; omega
    simp only
    obtain ⟨i1, e1⟩ := readNS_inv _ h h1
    have c2 := grindSC_cost P (by includes) Whir.queryGrindingBits (by decide) s1 i1.1
    rcases h2 : grindS Whir.queryGrindingBits s1 with _ | s2
    · simp only; omega
    simp only
    obtain ⟨i2, e2⟩ := grindS_inv i1 h2
    have c3 := sampleQueriesS_cost P (by includes) (μ - len + level.logInvRate) (by omega) level.queries
      level.queries s2 (by omega) (by omega) i2.1
    have c3' : sampleQueriesPrice level.queries ≤ sampleQueriesPrice 226 := by
      unfold sampleQueriesPrice; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hq) _
    rcases h3 : sampleQueriesS (μ - len + level.logInvRate) level.queries level.queries s2 with ⟨qs, s3⟩
    obtain ⟨i3, e3⟩ := sampleQueriesS_inv (μ - len + level.logInvRate) level.queries level.queries i2
    rw [h3] at i3 e3
    have hql := length_sampleQueriesS_le (μ - len + level.logInvRate) level.queries level.queries s2
    have hqlt := mem_sampleQueriesS_lt (μ - len + level.logInvRate) level.queries level.queries s2
    rw [h3] at hql hqlt
    simp only at hql e3
    simp only
    have c4 := sampleSC_cost P (by includes) s3 i3.1
    rcases h4 : sampleS s3 with ⟨lam, s4⟩
    obtain ⟨i4, e4⟩ := sampleS_inv i3
    rw [h4] at i4 e4
    simp only at e4 ⊢
    simp only at e1
    have hroots : s4.roots.length = s.roots.length := by rw [e4, e3, e2, e1]
    have c5 := querySC_cost P (by includes) H hVal hH Hc hHc i qs s4 64 L (by norm_num) hi
      (fun q hq' ↦ lt_of_lt_of_le (hqlt q hq') (Nat.pow_le_pow_right (by norm_num) (by omega))) i4.2.1 i4.2.2
    have c5' : queryPrice s4.roots.length L 64 64 Hc qs.length ≤ queryPrice s.roots.length L 64 64 Hc 226 := by
      rw [hroots]; unfold queryPrice openPhasePrice
      have a := Nat.mul_le_mul_left (L + 20) (show qs.length + 1 ≤ 226 + 1 by omega)
      have b := Nat.mul_le_mul_right (openOnePrice 64 64 Hc + 15 * (64 + 64) + 160)
        (show qs.length ≤ 226 by omega)
      omega
    have c6 := optionMap_cost P (by includes) _ (.closure finStepSC.lam0.costIdx [encodeValue lam,
      encodeValue qs, encodeValue res])
      (fun r ↦ RunsApp.of_spec (finStepSC.lam0.costSpec P (by includes) lam qs res r)) 40
      (queryS H i qs s4) (fun r _ ↦ by
        simp only [appCost_fn, List.cons_append, List.nil_append]
        rw [finStepSC.lam0.costEq P (by includes)]
        simp)
    omega
  · omega

theorem whirOk_glueFinD {μ i : ℕ} {d : WhirD} {lf : List E} {qs : List ℕ} {lam : E}
    {rows : List (List K)} {hq : List E} (hμ : μ ≤ 30) (hd : WhirOk d) (hg : d.glued.length ≤ 13)
    (hqs : qs.length ≤ 226) (hqlt : ∀ q ∈ qs, q < 2 ^ 64) :
    WhirOk (glueFinD μ i d lf qs lam rows hq) := by
  obtain ⟨hdq, hdf, -, hgl⟩ := hd
  obtain ⟨a, ha⟩ := glueFinD_glued μ i d lf qs lam rows hq
  refine ⟨(glueFinD_quad μ i d lf qs lam rows hq).trans hdq, by rw [glueFinD_folds]; exact hdf,
    by rw [ha]; simp; omega, fun c hc ↦ ?_⟩
  rw [ha] at hc
  rcases List.mem_append.1 hc with hc | hc
  · exact hgl c hc
  · rw [List.mem_singleton.1 hc]
    exact ⟨hdf, by omega, by omega, hqlt⟩

/-- **The last level's finish**, `n` stacked claims. -/
def finFinishPrice (n : ℕ) : ℕ :=
  enfOfPrice 6 226 + roundPrice 3 + glueFinPrice 226 + tailPrice 5 + runWDPrice n 14 +
    5 * (1100 * 32 + 30) + 1700

theorem runWDPrice_mono {n G G' : ℕ} (h : G ≤ G') : runWDPrice n G ≤ runWDPrice n G' := by
  unfold runWDPrice
  have := Nat.mul_le_mul_left (weightEvalPrice 30 256 35 + 1700) h
  omega

theorem finFinishSC_cost (hP : Includes P finFinishSC.costDeps) (μ ℓ₀ : ℕ) (cs : List StackD) (ρ : E)
    (i : ℕ) (d : WhirD) (lf : List E) (f : FinValues) {L : ℕ} (s : VerifierProgramState) (h : Inv L s)
    (hμ : μ ≤ 30) (hlen : μ ≤ d.folds.length + 5) (hd : WhirOk d) (hg : d.glued.length ≤ 13)
    (hlf : lf.length ≤ 6) (hq : f.qs.length ≤ 226) (hqlt : ∀ q ∈ f.qs, q < 2 ^ 64)
    (hw : ∀ row ∈ f.rows, row.length ≤ 64) (hn : f.rows.length ≤ f.qs.length)
    (hres : f.residual.length ≤ 32) (hi : i < 2 ^ 64) (hcs : cs.length < 2 ^ 63)
    (hc : ∀ c ∈ cs, c.Ok 64) (hℓ : ℓ₀ ≤ 64) :
    machineCost P finFinishSC.costIdx [encodeValue μ, encodeValue ℓ₀, encodeValue cs, encodeValue ρ,
      encodeValue i, encodeValue d, encodeValue lf, encodeValue f, encodeValue s] ≤
      finFinishPrice cs.length := by
  rw [finFinishSC.costEq P hP]
  have hdf := hd.2.1
  have c1 := enfOfC_cost P (by includes) i lf f.qs f.lam f.rows hi (by omega) hw hn
  have c1' : enfOfPrice lf.length f.qs.length ≤ enfOfPrice 6 226 := by
    unfold enfOfPrice enforcedSumPrice
    have a := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hlf
    have b := Nat.mul_le_mul hlf (show 2100 * 2 ^ lf.length + 40 ≤ 2100 * 2 ^ 6 + 40 by omega)
    have c := Nat.mul_le_mul (show 9000 * 2 ^ lf.length + 1400 ≤ 9000 * 2 ^ 6 + 1400 by omega) hq
    omega
  have c2 := roundPlainSC_cost P (by includes) 3 (enfOf i lf f.qs f.lam f.rows) s (by norm_num) h.1
  unfold finFinishPrice
  rcases h2 : roundPlainS 3 (enfOf i lf f.qs f.lam f.rows) s with _ | ⟨hq', s1⟩
  · simp only; omega
  simp only
  obtain ⟨i1, -⟩ := roundPlainS_inv h h2
  have c3 := glueFinDC_cost P (by includes) μ i d lf f.qs f.lam f.rows hq' (by omega) hi hd hlf hq hw hn
  have c3' : glueFinPrice f.qs.length ≤ glueFinPrice 226 := by
    unfold glueFinPrice enfOfPrice enforcedSumPrice
    have c := Nat.mul_le_mul_left (9000 * 2 ^ 6 + 1400) hq
    omega
  have c4 := length_cost P (by includes) d.folds (by omega)
  rw [limbs_of_lt (by omega : μ < 2 ^ 64), limbs_of_lt (by omega : d.folds.length < 2 ^ 64)]
  have hd' := whirOk_glueFinD (μ := μ) (i := i) (lf := lf) (lam := f.lam) (rows := f.rows) (hq := hq')
    hμ hd hg hq hqlt
  have c5 := tailRoundsS_cost P (by includes) (μ - d.folds.length)
    (glueFinD μ i d lf f.qs f.lam f.rows hq').target (glueFinD μ i d lf f.qs f.lam f.rows hq').quad s1 i1
    hd'.1 (by omega)
  have c5' : tailPrice (μ - d.folds.length) ≤ tailPrice 5 := by
    unfold tailPrice; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
  rcases h5 : tailRoundsS (μ - d.folds.length) (glueFinD μ i d lf f.qs f.lam f.rows hq').target
      (glueFinD μ i d lf f.qs f.lam f.rows hq').quad s1 with _ | ⟨⟨tail, target⟩, s2⟩
  · simp only; omega
  simp only
  obtain ⟨-, ht⟩ := tailRoundsS_spec _ _ _ _ i1 h5
  simp only at ht
  have c6 := runWDC_cost P (by includes) cs ρ ℓ₀ (glueFinD μ i d lf f.qs f.lam f.rows hq') tail hcs hc hℓ
    hd' (by omega)
  have c6' := runWDPrice_mono (n := cs.length) hd'.2.2.1
  have c7 := multilinearEvalC_cost P (by includes) f.residual tail
  have c7' : tail.length * (1100 * f.residual.length + 30) ≤ 5 * (1100 * 32 + 30) :=
    Nat.mul_le_mul (by omega) (by omega)
  split_ifs <;> omega

/-! ## The levels -/

theorem midStepPrice_mono {Hc L r r' : ℕ} (h : r ≤ r') : midStepPrice Hc L r ≤ midStepPrice Hc L r' := by
  unfold midStepPrice commitPrice queryPrice
  omega

theorem finStepPrice_mono {Hc L r r' : ℕ} (h : r ≤ r') : finStepPrice Hc L r ≤ finStepPrice Hc L r' := by
  unfold finStepPrice queryPrice
  omega

/-- **The last level** from its state, `n` stacked claims, the state holding at most `7` roots. -/
def levelFinPrice (n Hc L : ℕ) : ℕ :=
  foldPrice 6 + finStepPrice Hc L 7 + finFinishPrice n + 400

theorem levelFinSC_cost (hP : Includes P levelFinSC.costDeps) (H : Bytes → Option Digest)
    (hVal : MachineValue) (hH : ∀ x, RunsApp P hVal [encodeValue x] (encodeValue (H x))) (Hc : ℕ)
    (hHc : ∀ x : Bytes, x.length ≤ 512 → appCost P hVal [encodeValue x] ≤ Hc)
    (μ ℓ₀ : ℕ) (cs : List StackD) (ρ : E) (i : ℕ) (level : Whir.Level) (d : WhirD) {L : ℕ}
    (s : VerifierProgramState) (h : Inv L s) (hr : s.roots.length ≤ 7) (hd : WhirOk d)
    (hg : d.glued.length ≤ 13) (hμ : μ ≤ 30) (hf1 : d.folds.length + level.fold ≤ μ)
    (hf2 : μ ≤ d.folds.length + level.fold + 5) (hlf : level.fold ≤ 6) (hlr : level.logInvRate ≤ 20)
    (hq : level.queries ≤ 226) (hi : i < 2 ^ 64) (hcs : cs.length < 2 ^ 63) (hc : ∀ c ∈ cs, c.Ok 64)
    (hℓ : ℓ₀ ≤ 64) :
    machineCost P levelFinSC.costIdx [hVal, encodeValue μ, encodeValue ℓ₀, encodeValue cs, encodeValue ρ,
      encodeValue i, encodeValue level, encodeValue d, encodeValue s] ≤ levelFinPrice cs.length Hc L := by
  rw [levelFinSC.costEq P hP H hVal hH]
  obtain ⟨hdq, hdf, hdg, hgl⟩ := hd
  have c1 := foldRoundsS_cost P (by includes) level.fold d [] s h hdq (by omega) (by simp; omega)
  have c1' : foldPrice level.fold ≤ foldPrice 6 := by
    unfold foldPrice; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hlf) _
  unfold levelFinPrice
  rcases h1 : foldRoundsS level.fold d [] s with _ | ⟨⟨d1, lf⟩, s1⟩
  · simp only; omega
  simp only
  obtain ⟨i1, e1, q1, f1, g1, l1⟩ := foldRoundsS_spec level.fold d [] s h hdq h1
  simp only [List.length_nil, Nat.zero_add] at e1 q1 f1 g1 l1
  have c2 := length_cost P (by includes) d1.folds (by omega)
  have c3 := finStepSC_cost P (by includes) H hVal hH Hc hHc μ i level d1.folds.length s1 i1 hμ (by omega)
    (by omega) hi hlr hq
  have c3' := finStepPrice_mono (Hc := Hc) (L := L) (show s1.roots.length ≤ 7 by rw [e1]; exact hr)
  rcases h3 : finStepS H μ i level d1.folds.length s1 with _ | ⟨fv, s2⟩
  · simp only; omega
  simp only
  obtain ⟨i2, -, r2, q2, lt2, n2, w2⟩ := finStepS_spec H μ i level d1.folds.length i1 hq h3
  simp only at r2 q2 lt2 n2 w2
  have hd1 : WhirOk d1 := ⟨q1, by omega, by rw [g1]; exact hdg, by rw [g1]; exact hgl⟩
  have hres : fv.residual.length ≤ 32 := by
    rw [r2]
    exact le_trans (Nat.pow_le_pow_right (n := 2) (by norm_num) (show μ - d1.folds.length ≤ 5 by omega))
      (by norm_num)
  have c4 := finFinishSC_cost P (by includes) μ ℓ₀ cs ρ i d1 lf fv s2 i2 hμ (by omega) hd1
    (by rw [g1]; exact hg) (by omega) q2
    (fun q hq' ↦ lt_of_lt_of_le (lt2 q hq') (Nat.pow_le_pow_right (by norm_num) (by omega))) w2 (by omega)
    hres hi hcs hc hℓ
  have c5 := optionMap_cost P (by includes) _ (.closure levelFinSC.lam0.costIdx [encodeValue fv, encodeValue lf])
    (fun r ↦ RunsApp.of_spec (levelFinSC.lam0.costSpec P (by includes) fv lf r)) 20
    (finFinishS μ ℓ₀ cs ρ i d1 lf fv s2) (fun r _ ↦ by
      simp only [appCost_fn, List.cons_append, List.nil_append]
      rw [levelFinSC.lam0.costEq P (by includes)]
      simp)
  omega

/-- **A level with a next commitment** from its state, the state holding at most `7` roots. -/
def levelMidPrice (Hc L : ℕ) : ℕ :=
  foldPrice 6 + midStepPrice Hc L 7 + glueMidPrice 226 + 400

theorem whirOk_glueMidD {μ i : ℕ} {d : WhirD} {lf : List E} {m : MidValues} (hμ : μ ≤ 30)
    (hd : WhirOk d) (hg : d.glued.length ≤ 12) (hz : m.z.length ≤ 30) (hqs : m.qs.length ≤ 226)
    (hqlt : ∀ q ∈ m.qs, q < 2 ^ 64) : WhirOk (glueMidD μ i d lf m) := by
  obtain ⟨hdq, hdf, -, hgl⟩ := hd
  obtain ⟨a, b, ha⟩ := glueMidD_glued μ i d lf m
  refine ⟨(glueMidD_quad μ i d lf m).trans hdq, by rw [glueMidD_folds]; exact hdf,
    by rw [ha]; simp; omega, fun c hc ↦ ?_⟩
  rw [ha] at hc
  rcases List.mem_append.1 hc with hc | hc
  · exact hgl c hc
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨hdf, hz⟩
    · rw [List.mem_singleton.1 hc]
      exact ⟨hdf, by omega, by omega, hqlt⟩

/-- **What a level with a next commitment returns**: the state's invariant, one more root, its
fold challenges, the next state of bounded data with two more glued claims. -/
theorem levelMidS_spec (H : Bytes → Option Digest) (μ i : ℕ) (level next : Whir.Level) (d : WhirD)
    {L : ℕ} {s : VerifierProgramState} (h : Inv L s) (hd : WhirOk d) (hg : d.glued.length ≤ 12)
    (hμ : μ ≤ 30) (hf1 : d.folds.length + level.fold ≤ μ) (hlf : level.fold ≤ 6)
    (hlr : level.logInvRate ≤ 20) (hq : level.queries ≤ 226) (hnf : next.fold ≤ 4)
    (hnr : next.logInvRate ≤ 20) {r : (List E × WhirD) × VerifierProgramState}
    (hr : levelMidS H μ i level next d s = some r) :
    Inv L r.2 ∧ r.2.roots.length = s.roots.length + 1 ∧ WhirOk r.1.2 ∧
      r.1.2.folds.length = d.folds.length + level.fold ∧ r.1.2.glued.length = d.glued.length + 2 := by
  unfold levelMidS at hr
  rcases h1 : foldRoundsS level.fold d [] s with _ | ⟨⟨d1, lf⟩, s1⟩
  · simp [h1] at hr
  simp only [h1] at hr
  obtain ⟨i1, e1, q1, f1, g1, l1⟩ := foldRoundsS_spec level.fold d [] s h hd.1 h1
  simp only [List.length_nil, Nat.zero_add] at e1 q1 f1 g1 l1
  obtain ⟨⟨m, s2⟩, h2, rfl⟩ := Option.map_eq_some_iff.1 hr
  obtain ⟨i2, r2, z2, q2, lt2, -, -⟩ := midStepS_spec H μ i level next d1.folds.length lf i1
    (by omega) (le_trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by norm_num) hnf)) (by norm_num))
    hq h2
  simp only at r2 z2 q2 lt2 ⊢
  have hd1 : WhirOk d1 := ⟨q1, by omega, by rw [g1]; exact hd.2.2.1, by rw [g1]; exact hd.2.2.2⟩
  obtain ⟨a, b, ha⟩ := glueMidD_glued μ i d1 lf m
  refine ⟨i2, by rw [r2, e1], whirOk_glueMidD hμ hd1 (by rw [g1]; exact hg) (by omega) q2
    (fun q hq' ↦ lt_of_lt_of_le (lt2 q hq') (Nat.pow_le_pow_right (by norm_num) (by omega))),
    by rw [glueMidD_folds]; exact f1, by rw [ha, g1]; simp⟩

theorem levelMidSC_cost (hP : Includes P levelMidSC.costDeps) (H : Bytes → Option Digest)
    (hVal : MachineValue) (hH : ∀ x, RunsApp P hVal [encodeValue x] (encodeValue (H x))) (Hc : ℕ)
    (hHc : ∀ x : Bytes, x.length ≤ 512 → appCost P hVal [encodeValue x] ≤ Hc)
    (μ i : ℕ) (level next : Whir.Level) (d : WhirD) {L : ℕ} (s : VerifierProgramState) (h : Inv L s)
    (hr : s.roots.length ≤ 7) (hd : WhirOk d) (hμ : μ ≤ 30) (hf1 : d.folds.length + level.fold ≤ μ)
    (hlf : level.fold ≤ 6) (hlr : level.logInvRate ≤ 20) (hq : level.queries ≤ 226)
    (hnf : next.fold ≤ 4) (hnr : next.logInvRate ≤ 20) (hi : i < 2 ^ 64) :
    machineCost P levelMidSC.costIdx [hVal, encodeValue μ, encodeValue i, encodeValue level,
      encodeValue next, encodeValue d, encodeValue s] ≤ levelMidPrice Hc L := by
  rw [levelMidSC.costEq P hP H hVal hH]
  obtain ⟨hdq, hdf, hdg, hgl⟩ := hd
  have c1 := foldRoundsS_cost P (by includes) level.fold d [] s h hdq (by omega) (by simp; omega)
  have c1' : foldPrice level.fold ≤ foldPrice 6 := by
    unfold foldPrice; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hlf) _
  unfold levelMidPrice
  rcases h1 : foldRoundsS level.fold d [] s with _ | ⟨⟨d1, lf⟩, s1⟩
  · simp only; omega
  simp only
  obtain ⟨i1, e1, q1, f1, g1, l1⟩ := foldRoundsS_spec level.fold d [] s h hdq h1
  simp only [List.length_nil, Nat.zero_add] at e1 q1 f1 g1 l1
  have c2 := length_cost P (by includes) d1.folds (by omega)
  have c3 := midStepSC_cost P (by includes) H hVal hH Hc hHc μ i level next d1.folds.length lf s1 i1 hμ
    (by omega) hi (by omega) hnf hnr hlr hq
  have c3' := midStepPrice_mono (Hc := Hc) (L := L) (show s1.roots.length ≤ 7 by rw [e1]; exact hr)
  have hd1 : WhirOk d1 := ⟨q1, by omega, by rw [g1]; exact hdg, by rw [g1]; exact hgl⟩
  have c4 := optionMap_cost P (by includes) _ (.closure levelMidSC.lam0.costIdx [encodeValue d1,
    encodeValue lf, encodeValue μ, encodeValue i])
    (fun r ↦ RunsApp.of_spec (levelMidSC.lam0.costSpec P (by includes) d1 lf μ i r))
    (glueMidPrice 226 + 30) (midStepS H μ i level next d1.folds.length lf s1) (fun r hr' ↦ by
      simp only [appCost_fn, List.cons_append, List.nil_append]
      rw [levelMidSC.lam0.costEq P (by includes)]
      obtain ⟨-, -, -, q2, lt2, n2, w2⟩ := midStepS_spec H μ i level next d1.folds.length lf i1 (by omega)
        (le_trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by norm_num) hnf)) (by norm_num)) hq hr'
      have := glueMidDC_cost P (by includes) μ i d1 lf r.1 (by omega) hi hd1 (by omega) q2 w2 (by omega)
      have : glueMidPrice r.1.qs.length ≤ glueMidPrice 226 := by
        unfold glueMidPrice enfOfPrice enforcedSumPrice
        have c := Nat.mul_le_mul_left (9000 * 2 ^ 6 + 1400) q2
        omega
      simp only [List.length_cons, List.length_nil]
      omega)
  omega

/-- **The levels of the opening**, `k` of them, `n` stacked claims. -/
def levelsPrice (k n Hc L : ℕ) : ℕ := k * (levelMidPrice Hc L + 100) + levelFinPrice n Hc L + 20

theorem levelsSC_cost (hP : Includes P levelsSC.costDeps) (H : Bytes → Option Digest)
    (hVal : MachineValue) (hH : ∀ x, RunsApp P hVal [encodeValue x] (encodeValue (H x))) (Hc : ℕ)
    (hHc : ∀ x : Bytes, x.length ≤ 512 → appCost P hVal [encodeValue x] ≤ Hc)
    (μ ℓ₀ : ℕ) (cs : List StackD) (ρ : E) {L : ℕ} (hμ : μ ≤ 30) (hcs : cs.length < 2 ^ 63)
    (hc : ∀ c ∈ cs, c.Ok 64) (hℓ : ℓ₀ ≤ 64) :
    ∀ (i : ℕ) (levels : List Whir.Level) (d : WhirD) (s : VerifierProgramState), Inv L s →
      s.roots.length + levels.length ≤ 7 → WhirOk d → d.glued.length + 2 * levels.length ≤ 15 →
      d.folds.length + (levels.map (·.fold)).sum ≤ μ → μ ≤ d.folds.length + (levels.map (·.fold)).sum + 5 →
      (∀ l ∈ levels, l.fold ≤ 6 ∧ l.logInvRate ≤ 20 ∧ l.queries ≤ 226) → (∀ l ∈ levels.tail, l.fold ≤ 4) →
      i + levels.length < 2 ^ 64 →
      machineCost P levelsSC.costIdx [hVal, encodeValue μ, encodeValue ℓ₀, encodeValue cs, encodeValue ρ,
        encodeValue i, encodeValue levels, encodeValue d, encodeValue s] ≤
        levelsPrice levels.length cs.length Hc L
  | i, [], d, s, _, _, _, _, _, _, _, _, _ => by
    rw [levelsSC.costEq_nil P hP H hVal hH]; unfold levelsPrice; omega
  | i, [level], d, s, h, hr, hd, hg, hf1, hf2, hl, _, hi => by
    rw [levelsSC.costEq_cons P hP H hVal hH]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      List.length_cons, List.length_nil] at hr hg hf1 hf2 hi ⊢
    obtain ⟨b1, b2, b3⟩ := hl level List.mem_cons_self
    have := levelFinSC_cost P (by includes) H hVal hH Hc hHc μ ℓ₀ cs ρ i level d s h (by omega) hd
      (by omega) hμ hf1 hf2 b1 b2 b3 (by omega) hcs hc hℓ
    unfold levelsPrice
    omega
  | i, level :: next :: rest, d, s, h, hr, hd, hg, hf1, hf2, hl, ht, hi => by
    rw [levelsSC.costEq_cons P hP H hVal hH]
    simp only
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hr hg hf1 hf2 hi
    obtain ⟨b1, b2, b3⟩ := hl level List.mem_cons_self
    obtain ⟨n1, n2, n3⟩ := hl next (List.mem_cons_of_mem _ List.mem_cons_self)
    have n4 := ht next List.mem_cons_self
    have c1 := levelMidSC_cost P (by includes) H hVal hH Hc hHc μ i level next d s h (by omega) hd hμ
      (by omega) b1 b2 b3 n4 n2 (by omega)
    unfold levelsPrice
    rcases h1 : levelMidS H μ i level next d s with _ | ⟨⟨lf, d2⟩, s2⟩
    · simp only [List.length_cons]
      have := Nat.zero_le ((rest.length + 1 + 1) * (levelMidPrice Hc L + 100))
      have e : (rest.length + 1 + 1) * (levelMidPrice Hc L + 100) =
          (rest.length + 1) * (levelMidPrice Hc L + 100) + (levelMidPrice Hc L + 100) := by ring
      omega
    simp only
    obtain ⟨i2, r2, hd2, f2, g2⟩ := levelMidS_spec H μ i level next d h hd (by omega) hμ (by omega) b1 b2 b3
      n4 n2 h1
    simp only at r2 hd2 f2 g2
    have hrec := levelsSC_cost hP H hVal hH Hc hHc μ ℓ₀ cs ρ hμ hcs hc hℓ (i + 1) (next :: rest) d2 s2 i2
      (by simp only [List.length_cons]; omega) hd2 (by simp only [List.length_cons]; omega)
      (by simp only [List.map_cons, List.sum_cons]; omega) (by simp only [List.map_cons, List.sum_cons]; omega)
      (fun l hl' ↦ hl l (List.mem_cons_of_mem _ hl'))
      (fun l hl' ↦ ht l (List.mem_cons_of_mem _ hl')) (by simp only [List.length_cons]; omega)
    have c2 := optionMap_cost P (by includes) _ (.closure levelsSC.lam0.costIdx [encodeValue lf])
      (fun r ↦ RunsApp.of_spec (levelsSC.lam0.costSpec P (by includes) lf r)) 30
      (levelsS H μ ℓ₀ cs ρ (i + 1) (next :: rest) d2 s2) (fun r _ ↦ by
        simp only [appCost_fn, List.cons_append, List.nil_append]
        rw [levelsSC.lam0.costEq P (by includes)]
        simp)
    unfold levelsPrice at hrec
    simp only [List.length_cons] at hrec ⊢
    rw [limbs_of_lt (by omega : i + 1 < 2 ^ 64), limbs_of_lt (by omega : i < 2 ^ 64)]
    have e : (rest.length + 1 + 1) * (levelMidPrice Hc L + 100) =
        (rest.length + 1) * (levelMidPrice Hc L + 100) + (levelMidPrice Hc L + 100) := by ring
    omega

/-- **The WHIR opening** (`whirS`), `n` stacked claims, the hash at most `Hc` on inputs of at most
`512` bytes, leaf indices of at most `L` limbs. -/
def whirPrice (n Hc L : ℕ) : ℕ := 3496 + 2 * (1400 * n + 70) + roundPrice 3 + levelsPrice 6 n Hc L + 200

theorem whirSC_cost (hP : Includes P whirSC.costDeps) (H : Bytes → Option Digest)
    (hVal : MachineValue) (hH : ∀ x, RunsApp P hVal [encodeValue x] (encodeValue (H x))) (Hc : ℕ)
    (hHc : ∀ x : Bytes, x.length ≤ 512 → appCost P hVal [encodeValue x] ≤ Hc)
    (μ R : ℕ) (cs : List StackD) (ρ : E) {L : ℕ} (s : VerifierProgramState) (h : Inv L s)
    (hr : s.roots.length ≤ 1) (hμ : μ ≤ 30) (hR : R < 2 ^ 64) (hcs : cs.length < 2 ^ 63)
    (hc : ∀ c ∈ cs, c.Ok 64) :
    machineCost P whirSC.costIdx [hVal, encodeValue μ, encodeValue R, encodeValue cs, encodeValue ρ,
      encodeValue s] ≤ whirPrice cs.length Hc L := by
  rw [whirSC.costEq P hP H hVal hH]
  have c1 := ladder_cost P (by includes) μ R (by omega) hR
  have c2 := batchedTDC_cost P (by includes) cs ρ hcs
  unfold whirPrice
  rcases h1 : Whir.ladder μ R with _ | levels
  · simp only; omega
  simp only
  obtain ⟨hl1, hl2, hl3, hl4, hl5⟩ := ladderOk_of_ladder h1
  have c3 := roundPlainSC_cost P (by includes) 3 (batchedTD cs ρ) s (by norm_num) h.1
  rcases h3 : roundPlainS 3 (batchedTD cs ρ) s with _ | ⟨quad, s1⟩
  · simp only
    have := Nat.zero_le (levelsPrice 6 cs.length Hc L)
    omega
  simp only
  obtain ⟨i1, e1⟩ := roundPlainS_inv h h3
  have hq := roundPlainS_length (by norm_num) h3
  simp only at e1 hq
  have hℓ : (levels.head?.map (·.fold)).getD 0 ≤ 64 := by
    cases levels with
    | nil => simp
    | cons l rest => simp only [List.head?_cons, Option.map_some, Option.getD_some]; have := (hl2 l List.mem_cons_self).1; omega
  have c4 := levelsSC_cost P (by includes) H hVal hH Hc hHc μ ((levels.head?.map (·.fold)).getD 0) cs ρ hμ hcs hc
    hℓ 0 levels ⟨batchedTD cs ρ, quad, [], []⟩ s1 i1 (by rw [e1]; omega)
    ⟨by simp only; omega, by simp, by simp, by simp⟩ (by simp only [List.length_nil]; omega)
    (by simp only [List.length_nil]; omega) (by simp only [List.length_nil]; omega) hl2 hl3 (by omega)
  have c4' : levelsPrice levels.length cs.length Hc L ≤ levelsPrice 6 cs.length Hc L := by
    unfold levelsPrice; exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl1) _) _
  have c5 := optionMap_cost P (by includes) _ (.closure whirSC.lam0.costIdx [])
    (fun x ↦ RunsApp.of_spec (whirSC.lam0.costSpec P (by includes) x)) 10 levels.head? (fun x _ ↦ by
      rw [appCost_fn, List.nil_append, whirSC.lam0.costEq P (by includes)]; simp)
  rcases levels with _ | ⟨l, rest⟩
  · simp only [List.head?_nil, Option.map_none, Option.getD_none] at c4 c5 ⊢; omega
  · simp only [List.head?_cons, Option.map_some, Option.getD_some] at c4 c5 ⊢; omega

end

end Recursion.NodeExtractor
