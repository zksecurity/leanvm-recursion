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
  d.quad.length ≤ 3 ∧ d.folds.length ≤ 30 ∧ d.glued.length ≤ 16 ∧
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

theorem foldRoundsS_cost (hP : Includes P Auto.Recursion.NodeExtractor.foldRoundsS.c1294.costDeps) :
    ∀ (n : ℕ) (d : WhirD) (lf : List E) (s : VerifierProgramState) {L : ℕ}, Inv L s →
      d.quad.length ≤ 3 → d.folds.length + n ≤ 64 → lf.length + n ≤ 64 →
      machineCost P Auto.Recursion.NodeExtractor.foldRoundsS.c1294.costIdx
        [encodeValue n, encodeValue d, encodeValue lf, encodeValue s] ≤ foldPrice n
  | 0, d, lf, s, L, _, _, _, _ => by
    rw [Auto.Recursion.NodeExtractor.foldRoundsS.c1294.costEq_zero P hP]; unfold foldPrice; omega
  | n + 1, d, lf, s, L, h, hq, hf, hl => by
    rw [Auto.Recursion.NodeExtractor.foldRoundsS.c1294.costEq_succ P hP,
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

theorem tailRoundsS_cost (hP : Includes P Auto.Recursion.NodeExtractor.tailRoundsS.c1297.costDeps) :
    ∀ (n : ℕ) (target : E) (quad : List E) (s : VerifierProgramState) {L : ℕ}, Inv L s →
      quad.length ≤ 3 → n < 2 ^ 64 →
      machineCost P Auto.Recursion.NodeExtractor.tailRoundsS.c1297.costIdx
        [encodeValue n, encodeValue target, encodeValue quad, encodeValue s] ≤ tailPrice n
  | 0, _, _, _, L, _, _, _ => by
    rw [Auto.Recursion.NodeExtractor.tailRoundsS.c1297.costEq_zero P hP]; unfold tailPrice; omega
  | n + 1, target, quad, s, L, h, hq, hn => by
    rw [Auto.Recursion.NodeExtractor.tailRoundsS.c1297.costEq_succ P hP, limbs_of_lt hn,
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

end

end Recursion.NodeExtractor
