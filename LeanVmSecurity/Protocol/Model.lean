/-
Copyright (c) 2026 zkSecurity.
Adapted from Verified-zkEVM/leanerVM (Apache-2.0), revision a9d42bfdae8081a4e16aef1cd8526cdaa2a8f4d6:
LeanerVM.Protocol.Fingerprint, Bus, BusSecurity, and TableSumcheck.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Arithmetization.Soundness
public import LeanVmSecurity.Field.WordProduct
public import Clean.Circuit.ExpressionPolynomial
public import ArkLib.Data.MvPolynomial.Multilinear
public import LeanVmSecurity.Protocol.Algebra.GrandProduct
public import ArkLib.ProofSystem.Sumcheck.Interaction.Knowledge

/-! The logical committed stack, executed-row witness, and current §5–§6 algebra. Virtual Keccak outputs are retained logical columns; their claims are discharged by Keccak GKR. Padding cells are arbitrary witness data, not assumed to be the honest padding row. -/

@[expose] public section

namespace LeanVmSecurity.Protocol

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open OracleComp

noncomputable section

/-- Proof-only finite enumeration of the extension field. -/
instance : Fintype E := Fintype.ofFinite E

/-- Uniform extension-field challenges, independent at each authored verifier prefix. -/
instance : SampleableType E := SampleableType.ofFintype E

/-- An error numerator divided by the cardinality of the extension field. -/
def overE (n : ℕ) : ENNReal := (n : ENNReal) / Fintype.card E

/-- Error numerators add over the common challenge field. -/
theorem overE_add (a b : ℕ) : overE (a + b) = overE a + overE b := by
  simp only [overE, Nat.cast_add, ENNReal.add_div]

/-- A zero error numerator contributes no probability. -/
theorem overE_zero : overE 0 = 0 := by simp only [overE, Nat.cast_zero, ENNReal.zero_div]

/-- The six instruction tables in specification order. -/
def tableOpcode (t : Fin 6) : Opcode :=
  ![Opcode.xor, .mulNative, .setConstant, .deref, .jump, .keccak] t

/-- Public row counts and memory size, sent before the stack commitment. -/
structure Layout where
  /-- Executed rows, excluding commitment padding. -/
  executed : Fin 6 → ℕ
  /-- Memory log-size. -/
  memoryLog : ℕ

/-- Least power-of-two height; Keccak packs at least 512 permutations. -/
def Layout.height (l : Layout) (t : Fin 6) : ℕ :=
  max (if t.val = 5 then 9 else 0) (Nat.clog 2 (max 1 (l.executed t)))

/-- The maximum table log-height. -/
@[irreducible] def Layout.maxHeight (l : Layout) : ℕ := (List.ofFn l.height).foldl max 0

/-- Each table height is bounded by the maximum height of the six tables. -/
theorem Layout.height_le_maxHeight (l : Layout) (t : Fin 6) : l.height t ≤ l.maxHeight := by
  have bound (xs : List ℕ) (a x : ℕ) (h : x ≤ a ∨ x ∈ xs) : x ≤ xs.foldl max a := by
    induction xs generalizing a with
    | nil => exact h.resolve_right (List.not_mem_nil)
    | cons b xs ih =>
      apply ih
      rcases h with h | h
      · exact Or.inl (h.trans (le_max_left _ _))
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl (le_max_right _ _)
        · exact Or.inr h
  unfold Layout.maxHeight
  exact bound _ _ _ (Or.inr (List.mem_ofFn.mpr ⟨t, rfl⟩))

/-- Verifier-enforced bounds on announced executed rows and memory (specification §6.2, “Instance caps”; §8.5, “Setup”). -/
def Layout.Valid (l : Layout) : Prop :=
  (∀ t, l.executed t ≤ 2 ^ maxLogRows) ∧ minLogMem ≤ l.memoryLog ∧ l.memoryLog ≤ maxLogMem

/-- Logical stack data: executed rows and arbitrary committed padding, with Keccak virtual outputs retained for the separate GKR relation. -/
structure Stack (prog : Program) where
  /-- Executed rows, memory limbs, and finalize counts. -/
  execution : Witness prog
  /-- Padding rows following the executed rows of each table. -/
  padding : Fin 6 → List (Array K)

/-- All logical rows of a padded table. -/
def Stack.rows {prog : Program} (q : Stack prog) (t : Fin 6) : List (Array K) :=
  q.execution.rows (tableOpcode t) ++ q.padding t

/-- Prefix consistency with the public layout; this does not assert any AIR or bus relation. -/
def Stack.Fits {prog : Program} (q : Stack prog) (l : Layout) : Prop :=
  l.Valid ∧ WellShapedData q.execution.data ∧
    (imageOf q.execution.data).1 = l.memoryLog ∧
    ∀ t, (q.execution.rows (tableOpcode t)).length = l.executed t ∧
      (q.rows t).length = 2 ^ l.height t ∧
      ∀ row ∈ q.rows t, row.size = opcodeWidth (tableOpcode t)

/-- Equality-kernel factor on two field coordinates. -/
def eqFactor (a b : E) : E := (1 - a) * (1 - b) + a * b

/-- Low-bit-first Boolean coordinate of an integer. -/
def bit (i k : ℕ) : E := if i.testBit k then 1 else 0

/-- Multilinear extension in low-bit-first order; points are stored in coordinate order. -/
def mle (n : ℕ) (values : ℕ → E) (z : List E) : E :=
  ∑ i : Fin (2 ^ n), values i.val * ∏ k : Fin n, eqFactor (z.getD k.val 0) (bit i.val k.val)

/-- The list-point extension agrees with CompPoly's low-bit-first evaluator. -/
theorem mle_eq_evalMle (n : ℕ) (values : ℕ → E) (z : List E) :
    mle n values z = CompPoly.CMlPolynomialEval.evalMle
      (Vector.ofFn fun i : Fin (2 ^ n) ↦ values i.val)
      (Vector.ofFn fun k : Fin n ↦ z.getD k.val 0) := by
  rw [mle, Algebra.evalMle_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  rw [Algebra.lagrangeBasis_getElem_nat]
  apply congrArg (fun v : E ↦ values i.val * v)
  apply Finset.prod_congr rfl
  intro k _
  dsimp only [eqFactor, bit]
  split <;> simp only [Fin.getElem_fin, Vector.getElem_ofFn, sub_zero, sub_self,
    mul_one, mul_zero, zero_add, add_zero]

/-- Array folding evaluates a list-point multilinear extension without enumerating its basis products. -/
def mleFast (n : ℕ) (values : ℕ → E) (z : List E) : E :=
  CompPoly.CMlPolynomialEval.evalMle
    (Vector.ofFn fun i : Fin (2 ^ n) ↦ values i.val)
    (Vector.ofFn fun k : Fin n ↦ z.getD k.val 0)

/-- Compiled list-point evaluation uses the exactly equal folding evaluator. -/
@[csimp] theorem mle_code : mle = mleFast := by
  funext n values z
  exact mle_eq_evalMle n values z

/-- Boolean evaluation reads the indexed committed value. -/
theorem mle_bits (n : ℕ) (values : ℕ → E) (i : Fin (2 ^ n)) :
    mle n values (List.ofFn fun k : Fin n ↦ bit i.val k.val) = values i.val := by
  rw [mle_eq_evalMle]
  have hp : (Vector.ofFn fun k : Fin n ↦
      (List.ofFn fun j : Fin n ↦ bit i.val j.val).getD k.val 0) = Algebra.boolVec i := by
    apply Vector.ext
    intro k hk
    simp only [Vector.getElem_ofFn, Algebra.boolVec]
    erw [List.getD_eq_getElem _ 0 (by simpa only [List.length_ofFn] using hk), List.getElem_ofFn]
    rfl
  rw [hp, Algebra.evalMle_boolVec]
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]

/-- Extension values depend only on the coordinates used by the table. -/
theorem mle_congr (n : ℕ) (values : ℕ → E) (z z' : List E)
    (h : ∀ k < n, z.getD k 0 = z'.getD k 0) : mle n values z = mle n values z' := by
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun x : E ↦ values i.val * x)
  exact Finset.prod_congr rfl fun k _ ↦ congrArg (fun x ↦ eqFactor x (bit i.val k.val)) (h k k.isLt)

/-- List coordinates of a vector recover its multilinear evaluation. -/
theorem mle_toList (n : ℕ) (values : ℕ → E) (z : Vector E n) :
    mle n values z.toList = CompPoly.CMlPolynomialEval.evalMle
      (Vector.ofFn fun i : Fin (2 ^ n) ↦ values i.val) z := by
  rw [mle_eq_evalMle]
  congr 1
  apply Vector.ext
  intro k hk
  simp only [Vector.getElem_ofFn, List.getD, Vector.getElem_toList, List.getElem?_eq_getElem,
    Vector.length_toList, hk, Option.getD_some]

/-- Multilinear extension is affine in each used coordinate. -/
theorem mle_set (n : ℕ) (values : ℕ → E) (z : List E) (hz : z.length = n)
    (k : ℕ) (hk : k < n) (r : E) :
    mle n values (z.set k r) =
      (1 - r) * mle n values (z.set k 0) + r * mle n values (z.set k 1) := by
  let v : Vector E n := ⟨z.toArray, by simpa only [List.size_toArray] using hz⟩
  have hv : v.toList = z := by simp only [v, Vector.toList_mk]
  have hs (a : E) : (v.set k a).toList = z.set k a := by
    simp only [Vector.toList_set, hv]
  rw [← hs r, ← hs 0, ← hs 1, mle_toList, mle_toList, mle_toList]
  exact Algebra.evalMle_set _ v hk r

/-- Appending one coordinate interpolates the two contiguous halves of the table. -/
theorem mle_snoc (values : ℕ → E) (u : List E) (r : E) :
    mle (u.length + 1) values (u ++ [r]) =
      (1 - r) * mle u.length values u +
        r * mle u.length (fun i ↦ values (i + 2 ^ u.length)) u := by
  let v : Vector E u.length := ⟨u.toArray, by simp only [List.size_toArray]⟩
  have hv : v.toList = u := by simp only [v, Vector.toList_mk]
  have hpoint : (v ++ #v[r]).toList = u ++ [r] := by
    simp only [Vector.toList_append, hv, Vector.toList_mk]
  let T := Vector.ofFn fun i : Fin (2 ^ (u.length + 1)) ↦ values i.val
  have hs (j : Fin (2 ^ 1)) : Algebra.slice T j =
      Vector.ofFn (fun i : Fin (2 ^ u.length) ↦ values (i.val + 2 ^ u.length * j.val)) := by
    apply Vector.ext
    intro k hk
    simp only [Algebra.slice, T, Fin.getElem_fin, Vector.getElem_ofFn, Algebra.cubeIndex]
  have he (j : Fin (2 ^ 1)) : CompPoly.CMlPolynomialEval.evalMle (Algebra.slice T j) v =
      mle u.length (fun i ↦ values (i + 2 ^ u.length * j.val)) u := by
    rw [hs]
    exact (mle_toList u.length (fun i ↦ values (i + 2 ^ u.length * j.val)) v).symm.trans
      (congrArg (mle u.length _) hv)
  have hw0 : (CompPoly.CMlPolynomialEval.lagrangeBasis #v[r])[(0 : Fin 2)] = 1 - r := by
    simp only [Fin.getElem_fin]
    rw [Algebra.lagrangeBasis_getElem_nat]
    simp only [Fin.prod_univ_one]
    rfl
  have hw1 : (CompPoly.CMlPolynomialEval.lagrangeBasis #v[r])[(1 : Fin 2)] = r := by
    simp only [Fin.getElem_fin]
    rw [Algebra.lagrangeBasis_getElem_nat]
    simp only [Fin.prod_univ_one]
    rfl
  rw [← hpoint, mle_toList, Algebra.evalMle_split]
  change (∑ j : Fin 2, (CompPoly.CMlPolynomialEval.lagrangeBasis #v[r])[j] *
    CompPoly.CMlPolynomialEval.evalMle (Algebra.slice T j) v) = _
  rw [Fin.sum_univ_two, he, he, hw0, hw1]
  simp only [Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.mul_one, Nat.add_zero]

/-- Materializing the used coordinates preserves the exact extension. -/
theorem mle_ofFn_point (n : Nat) (values : Nat → E) (point : List E) :
    mle n values (List.ofFn fun k : Fin n => point.getD k.val 0) = mle n values point := by
  apply mle_congr
  intro k bound
  rw [List.getD_eq_getElem _ 0 (by simpa only [List.length_ofFn] using bound), List.getElem_ofFn]
/-- The last used coordinate interpolates the two contiguous table halves. -/
theorem mle_succ_last (n : Nat) (values : Nat → E) (point : List E) :
    mle (n+1) values point =
      (1-point.getD n 0) * mle n values point +
        point.getD n 0 * mle n (fun i => values (i+2^n)) point := by
  rw [← mle_ofFn_point (n+1) values point, List.ofFn_succ']
  rw [List.concat_eq_append]
  simp only [Fin.val_castSucc, Fin.val_last]
  have split := mle_snoc values (List.ofFn fun k : Fin n => point.getD k.val 0) (point.getD n 0)
  simpa only [List.length_ofFn, mle_ofFn_point] using split

/-- Prune Boolean coordinates while retaining interpolation arithmetic in the word carrier. -/
def mlePrunedWord : (n : Nat) → (Nat → E) → List E → BF64.WordExt3
  | 0, values, _ => BF64.WordExt3.ofField (values 0)
  | n+1, values, point =>
    let r := BF64.WordExt3.ofField (point.getD n 0)
    if r = 0 then mlePrunedWord n values point
    else if r = 1 then mlePrunedWord n (fun i => values (i+2^n)) point
    else
      let low := mlePrunedWord n values point
      let high := mlePrunedWord n (fun i => values (i+2^n)) point
      low + r * (high-low)
/-- Pruned word interpolation evaluates the exact multilinear extension at every point. -/
theorem mlePrunedWord_eq (n : Nat) (values : Nat → E) (point : List E) :
    (mlePrunedWord n values point).toField = mle n values point := by
  induction n generalizing values with
  | zero =>
    simp only [mlePrunedWord, BF64.WordExt3.toField_ofField, mle, Fin.prod_univ_zero, mul_one]
    change values 0 = ∑ i : Fin 1, values i.val
    rw [Fin.sum_univ_one]
    rfl
  | succ n ih =>
    rw [mlePrunedWord]
    dsimp only
    split_ifs with zero one
    · have hz : point.getD n 0 = 0 := by
        simpa only [BF64.WordExt3.toField_ofField, show BF64.WordExt3.toField 0 = 0 from rfl] using
          congrArg BF64.WordExt3.toField zero
      rw [ih, mle_succ_last, hz]
      simp only [sub_zero, one_mul, zero_mul, add_zero]
    · have ho : point.getD n 0 = 1 := by
        simpa only [BF64.WordExt3.toField_ofField, show BF64.WordExt3.toField 1 = 1 from rfl] using
          congrArg BF64.WordExt3.toField one
      rw [ih, mle_succ_last, ho]
      simp only [sub_self, zero_mul, one_mul, zero_add]
    · change BF64.WordExt3.ringEquiv (_ + _ * (_-_)) = _
      rw [map_add, map_mul, map_sub]
      change (mlePrunedWord n values point).toField +
        (BF64.WordExt3.ofField (point.getD n 0)).toField *
          ((mlePrunedWord n (fun i => values (i+2^n)) point).toField -
            (mlePrunedWord n values point).toField) = _
      rw [BF64.WordExt3.toField_ofField, ih, ih, mle_succ_last]
      ring

/-- Evaluate only the table slices selected by Boolean coordinates. -/
def mleSparse (n : Nat) (values : Nat → E) (point : List E) : E :=
  (mlePrunedWord n values point).toField

/-- Compiled list-point evaluation prunes Boolean slices and retains word interpolation. -/
@[csimp] theorem mleFast_code : mleFast = mleSparse := by
  funext n values point
  rw [← mle_code]
  exact (mlePrunedWord_eq n values point).symm

/-- Extension of a column of a logical padded table. -/
def column {prog : Program} (q : Stack prog) (l : Layout) (t : Fin 6) (c : ℕ)
    (z : List E) : E :=
  mle (l.height t) (fun i ↦ ofK (((q.rows t)[i]?.getD #[])[c]?.getD 0)) z

/-- Number of transmitted table evaluations, excluding Keccak's committed middle lanes. -/
def tableValueWidth (t : Fin 6) : ℕ :=
  if t.val = 5 then 90 else opcodeWidth (tableOpcode t)

/-- Production coordinate order: metadata thirteen, input twenty-five, output twenty-five, counts twenty-seven. -/
def tableValueColumn (t : Fin 6) (c : Fin (tableValueWidth t)) : ℕ :=
  if t.val = 5 then
    if c.val < 13 then c.val
    else if c.val < 38 then c.val + 27
    else if c.val < 63 then c.val + 52
    else c.val - 50
  else c.val

/-- Semantic columns read by the table phase; middle-state evaluations belong to GKR. -/
def tableValueUsed (t : Fin 6) (c : ℕ) : Prop :=
  c < opcodeWidth (tableOpcode t) ∧ ¬ (t.val = 5 ∧ 65 ≤ c ∧ c < 90)

/-- The table's used-column predicate is decidable. -/
instance (t : Fin 6) (c : ℕ) : Decidable (tableValueUsed t c) :=
  inferInstanceAs (Decidable (c < opcodeWidth (tableOpcode t) ∧ ¬ (t.val = 5 ∧ 65 ≤ c ∧ c < 90)))

/-- Every transmitted coordinate selects a used semantic column. -/
theorem tableValueColumn_used (t : Fin 6) (c : Fin (tableValueWidth t)) :
    tableValueUsed t (tableValueColumn t c) := by
  unfold tableValueUsed
  by_cases ht : t.val = 5
  · have heq : t = 5 := Fin.ext ht
    subst t
    have hc : c.val < 90 := c.isLt
    simp only [tableValueColumn, show (5 : Fin 6).val = 5 from rfl, ↓reduceIte]
    change _ < 115 ∧ ¬ (True ∧ 65 ≤ _ ∧ _ < 90)
    split_ifs <;> omega
  · simp only [tableValueColumn, ht, ↓reduceIte]
    exact ⟨by simpa only [tableValueWidth, ht, ↓reduceIte] using c.isLt, by tauto⟩

/-- Production output-lane coordinates decode to semantic columns ninety through one hundred fourteen. -/
@[simp] theorem tableValueColumn_output (lane : Fin 25) :
    tableValueColumn 5 ⟨38 + lane.val, by change 38 + lane.val < 90; omega⟩ = 90 + lane.val := by
  simp only [tableValueColumn, show (5 : Fin 6).val = 5 from rfl, ↓reduceIte]
  split_ifs <;> omega

/-- Production input-lane coordinates decode to semantic columns forty through sixty-four. -/
@[simp] theorem tableValueColumn_input (lane : Fin 25) :
    tableValueColumn 5 ⟨13 + lane.val, by change 13 + lane.val < 90; omega⟩ = 40 + lane.val := by
  simp only [tableValueColumn, show (5 : Fin 6).val = 5 from rfl, ↓reduceIte]
  split_ifs <;> omega

/-- The final twenty-seven transmitted coordinates are the semantic count columns. -/
@[simp] theorem tableValueColumn_count (count : Fin 27) :
    tableValueColumn 5 ⟨63 + count.val, by change 63 + count.val < 90; omega⟩ = 13 + count.val := by
  simp only [tableValueColumn, show (5 : Fin 6).val = 5 from rfl, ↓reduceIte]
  split_ifs <;> omega

/-- The inverse production coordinate for a used semantic column. -/
def tableValueIndex (t : Fin 6) (c : ℕ) (h : tableValueUsed t c) : Fin (tableValueWidth t) :=
  ⟨if t.val = 5 then
    if c < 13 then c else if c < 40 then c + 50 else if c < 65 then c - 27 else c - 52
  else c, by
    by_cases ht : t.val = 5
    · have heq : t = 5 := Fin.ext ht
      subst t
      change c < 115 ∧ ¬ (5 = 5 ∧ 65 ≤ c ∧ c < 90) at h
      simp only [show (5 : Fin 6).val = 5 from rfl, tableValueWidth, ↓reduceIte]
      split_ifs <;> omega
    · simpa only [ht, tableValueWidth, ↓reduceIte] using h.1⟩

/-- Decoding the inverse index recovers the semantic column. -/
@[simp] theorem tableValueColumn_index (t : Fin 6) (c : ℕ) (h : tableValueUsed t c) :
    tableValueColumn t (tableValueIndex t c h) = c := by
  unfold tableValueColumn tableValueIndex
  by_cases ht : t.val = 5
  · have heq : t = 5 := Fin.ext ht
    subst t
    change c < 115 ∧ ¬ (5 = 5 ∧ 65 ≤ c ∧ c < 90) at h
    simp only [show (5 : Fin 6).val = 5 from rfl, ↓reduceIte]
    split_ifs <;> omega
  · simp only [ht, ↓reduceIte]

/-- Production table coordinates never alias each other. -/
theorem tableValueColumn_injective (t : Fin 6) : Function.Injective (tableValueColumn t) := by
  intro a b hab
  apply Fin.ext
  by_cases ht : t.val = 5
  · have ha : a.val < 90 := by simpa only [tableValueWidth, ht, ↓reduceIte] using a.isLt
    have hb : b.val < 90 := by simpa only [tableValueWidth, ht, ↓reduceIte] using b.isLt
    simp only [tableValueColumn, ht, ↓reduceIte] at hab
    split_ifs at hab <;> omega
  · simpa only [tableValueColumn, ht, ↓reduceIte] using hab

/-- Inverse indexing also recovers each transmitted coordinate. -/
@[simp] theorem tableValueIndex_column (t : Fin 6) (c : Fin (tableValueWidth t)) :
    tableValueIndex t (tableValueColumn t c) (tableValueColumn_used t c) = c :=
  tableValueColumn_injective t (tableValueColumn_index t _ _)

/-- An expression uses only columns transmitted by the table phase. -/
def transmittedExpression (t : Fin 6) : Expression K → Prop
  | .var v => tableValueUsed t v.index
  | .const _ => True
  | .add a b | .mul a b => transmittedExpression t a ∧ transmittedExpression t b

/-- Syntactic transmitted-column support is decidable. -/
instance instDecidableTransmittedExpression (t : Fin 6) (e : Expression K) : Decidable (transmittedExpression t e) :=
  match e with
  | .var _ => inferInstanceAs (Decidable (tableValueUsed t _))
  | .const _ => isTrue trivial
  | .add a b | .mul a b =>
    let _ := instDecidableTransmittedExpression t a
    let _ := instDecidableTransmittedExpression t b
    inferInstanceAs (Decidable (transmittedExpression t a ∧ transmittedExpression t b))

/-- Extend a Clean expression to an extension-field polynomial in physical columns. -/
def rowPolynomial (t : Fin 6) : Expression K → MvPolynomial ℕ E
  | .var v => .X v.index
  | .const c => .C (ofK c)
  | .add a b => rowPolynomial t a + rowPolynomial t b
  | .mul a b => rowPolynomial t a * rowPolynomial t b

/-- Symbolic residual evaluation agrees with the actual Clean row environment. -/
theorem rowPolynomial_eval {prog : Program} (q : Stack prog) (t : Fin 6) (row : Array K)
    (e : Expression K) :
    MvPolynomial.eval (fun c ↦ ofK (row[c]?.getD 0)) (rowPolynomial t e) =
      ofK ((q.execution.environment (tableOpcode t) row) e) := by
  induction e with
  | var v =>
    simp only [rowPolynomial, MvPolynomial.eval_X]
    fin_cases t <;> rfl
  | const c => simp only [rowPolynomial, MvPolynomial.eval_C, Expression.eval]
  | add a b ha hb =>
    rw [rowPolynomial, MvPolynomial.eval_add, ha, hb, ← ofK_add]
    rfl
  | mul a b ha hb =>
    rw [rowPolynomial, MvPolynomial.eval_mul, ha, hb, ← ofK_mul]
    rfl

/-- Substituting multilinear columns into a row expression preserves its syntactic degree bound in each variable. -/
theorem rowPolynomial_substitute_degreeOf {σ : Type} (t : Fin 6) (e : Expression K)
    (p : ℕ → MvPolynomial σ E) (j : σ) (hp : ∀ c, (p c).degreeOf j ≤ 1) :
    (MvPolynomial.bind₁ p (rowPolynomial t e)).degreeOf j ≤ e.degreeBound := by
  induction e with
  | var v => simpa only [rowPolynomial, MvPolynomial.bind₁_X_right, Expression.degreeBound] using hp v.index
  | const c => simp only [rowPolynomial, MvPolynomial.bind₁_C_right, MvPolynomial.degreeOf_C, Expression.degreeBound, le_refl]
  | add a b ha hb =>
    simpa only [rowPolynomial, map_add, Expression.degreeBound] using
      (MvPolynomial.degreeOf_add_le j _ _).trans (max_le_max ha hb)
  | mul a b ha hb =>
    simpa only [rowPolynomial, map_mul, Expression.degreeBound] using
      (MvPolynomial.degreeOf_mul_le j _ _).trans (Nat.add_le_add ha hb)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- Every AIR expression in the six instruction circuits has degree at most two. -/
theorem constraint_expression_degree (t : Fin 6) :
    ∀ e ∈ (opcodeOperations (tableOpcode t)).constraints, e.degreeBound ≤ 2 := by
  fin_cases t <;> first
  | decide
  | simp [tableOpcode, opcodeOperations, operationsOf, jumpTable, instructionStep, memRead, bytecodeRead, circuit_norm,
      explicit_provable_type, Expression.degreeBound]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
/-- AIR residuals read only transmitted table columns. -/
theorem constraint_expression_transmitted (t : Fin 6) :
    ∀ e ∈ (opcodeOperations (tableOpcode t)).constraints, transmittedExpression t e := by
  fin_cases t <;> decide +kernel

set_option maxHeartbeats 1600000 in
/-- Agreement on transmitted columns suffices to evaluate each supported expression. -/
theorem rowPolynomial_eval_congr (t : Fin 6) (e : Expression K)
    (he : transmittedExpression t e) (v w : ℕ → E)
    (agree : ∀ c, tableValueUsed t c → v c = w c) :
    MvPolynomial.eval v (rowPolynomial t e) = MvPolynomial.eval w (rowPolynomial t e) := by
  induction e with
  | var x => simpa only [rowPolynomial, MvPolynomial.eval_X] using agree _ he
  | const _ => simp only [rowPolynomial, MvPolynomial.eval_C]
  | add a b ha hb =>
    simp only [rowPolynomial, map_add, ha he.1, hb he.2]
  | mul a b ha hb =>
    simp only [rowPolynomial, map_mul, ha he.1, hb he.2]

/-- Actual AIR residuals of a table, including JUMP's two local witnesses. -/
def constraints (t : Fin 6) : List (MvPolynomial ℕ E) :=
  ((opcodeOperations (tableOpcode t)).constraints).map (rowPolynomial t)

/-- The number of AIR residuals across all six tables. -/
def constraintCount : ℕ := ((List.finRange 6).map fun t ↦ (constraints t).length).sum

/-- Offset of a table's constraint powers in the batch challenge. -/
def constraintOffset (t : Fin 6) : ℕ :=
  ((List.finRange 6).take t.val |>.map fun j ↦ (constraints j).length).sum

end
section

/-- Evaluate an AIR expression directly in the supplied extension-field columns. -/
def rowEval (t : Fin 6) (v : ℕ → E) : Expression K → E
  | .var x => v x.index
  | .const c => ofK c
  | .add a b => rowEval t v a + rowEval t v b
  | .mul a b => rowEval t v a * rowEval t v b

/-- Direct expression evaluation equals symbolic polynomial evaluation. -/
theorem rowEval_eq (t : Fin 6) (v : ℕ → E) (e : Expression K) :
    rowEval t v e = MvPolynomial.eval v (rowPolynomial t e) := by
  induction e with
  | var _ => simp only [rowEval, rowPolynomial, MvPolynomial.eval_X]
  | const _ => simp only [rowEval, rowPolynomial, MvPolynomial.eval_C]
  | add _ _ ha hb => simp only [rowEval, rowPolynomial, map_add, ha, hb]
  | mul _ _ ha hb => simp only [rowEval, rowPolynomial, map_mul, ha, hb]

/-- AIR constraint counts computed from expression syntax. -/
def constraintCountExec : ℕ :=
  ((List.finRange 6).map fun t ↦ (opcodeOperations (tableOpcode t)).constraints.length).sum

/-- Expression syntax gives exactly the symbolic polynomial constraint count. -/
@[csimp] theorem constraintCount_code : constraintCount = constraintCountExec := by
  simp only [constraintCount, constraintCountExec, constraints, List.length_map]

/-- The offset of a table computed before constructing symbolic polynomials. -/
def constraintOffsetExec (t : Fin 6) : ℕ :=
  ((List.finRange 6).take t.val |>.map fun j ↦ (opcodeOperations (tableOpcode j)).constraints.length).sum

/-- Expression offsets agree with the symbolic polynomial offsets. -/
@[csimp] theorem constraintOffset_code : constraintOffset = constraintOffsetExec := by
  funext t
  simp only [constraintOffset, constraintOffsetExec, constraints, List.length_map]

end
noncomputable section

/-- The fingerprint of an extension-field tuple, with four alpha coordinates. -/
def fingerprintE (α : Fin 4 → E) (tuple : Fin 16 → E) : E :=
  ∑ i : Fin 16, tuple i * ∏ k : Fin 4, eqFactor (α k) (bit i.val k.val)

/-- The sixteen-coordinate K-valued bus fingerprint. -/
def fingerprint (α : Fin 4 → E) (tuple : Vector K 16) : E :=
  fingerprintE α (fun i ↦ ofK tuple[i])

/-- The bus fingerprint is CompPoly's mixed-ring multilinear evaluation of the tuple. -/
theorem fingerprint_eq_eval₂Mle (α : Fin 4 → E) (t : Vector K 16) :
    fingerprint α t = CompPoly.CMlPolynomialEval.eval₂Mle t (algebraMap K E) (Vector.ofFn α) := by
  rw [fingerprint, fingerprintE, CompPoly.CMlPolynomialEval.eval₂Mle, Algebra.evalMle_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.getElem_fin]
  rw [Algebra.lagrangeBasis_getElem_nat]
  simp only [CompPoly.CMlPolynomialEval.map, Fin.getElem_fin, Vector.getElem_map,
    CompPoly.Extension.Ext.algebraMap_eq_ofBase]
  apply congrArg (fun v : E ↦ ofK t[i] * v)
  apply Finset.prod_congr rfl
  intro k _
  dsimp only [eqFactor, bit]
  split <;> simp only [Vector.getElem_ofFn, sub_zero, sub_self, mul_one, mul_zero,
    zero_add, add_zero]

/-- Grand product of a natural-multiplicity multiset of bus tuples. -/
def sideProduct (α : Fin 4 → E) (β : E) (tuples : Multiset (Vector K 16)) : E :=
  (tuples.map fun t ↦ β - fingerprint α t).prod

/-- Every tuple has a distinct formal fingerprint; equality of product polynomials retains natural multiplicities. -/
def productPolynomial (tuples : Multiset (Vector K 16)) : MvPolynomial (Fin 5) K :=
  (tuples.map fun tuple ↦ (MvPolynomial.X (4 : Fin 5) : MvPolynomial (Fin 5) K) -
    ∑ i : Fin 16, MvPolynomial.C tuple[i] *
      ∏ k : Fin 4, if i.val.testBit k.val then MvPolynomial.X k.castSucc
        else 1 - MvPolynomial.X k.castSucc).prod

/-- Unique factorization recovers the multiset rather than field-valued multiplicities. -/
theorem productPolynomial_injective : Function.Injective productPolynomial := by
  let e : Option (Fin 4) → Fin 5 := fun o ↦ o.elim 4 Fin.castSucc
  have he : Function.Injective e := by
    intro i j h
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact (by have := congrArg Fin.val h; dsimp [e] at this; omega : False).elim
    | some i =>
      cases j with
      | none => exact (by have := congrArg Fin.val h; dsimp [e] at this; omega : False).elim
      | some j => exact congrArg some (Fin.ext (congrArg (fun x : Fin 5 ↦ x.val) h))
  have hp (M : Multiset (Vector K 16)) : productPolynomial M =
      MvPolynomial.rename e (Algebra.grandProductPoly M) := by
    simp only [productPolynomial, Algebra.grandProductPoly, map_multiset_prod,
      Multiset.map_map, Function.comp_def, Algebra.fingerprintFactorPoly,
      map_sub, MvPolynomial.rename_X,
      Algebra.fingerprintPoly, map_sum, map_mul, map_prod, MvPolynomial.rename_C,
      apply_ite, map_one]
    rfl
  intro P Q h
  apply Algebra.grandProductPoly_injective (R := K) (n := 4)
  apply MvPolynomial.rename_injective e he
  simpa only [← hp] using h

/-- Fixed multisets collide at at most the degree-over-field-size probability. -/
theorem fingerprint_collision_le (P Q : Multiset (Vector K 16)) (μ : ℕ)
    (hne : P ≠ Q) (hP : P.card ≤ 2 ^ μ) (hQ : Q.card ≤ 2 ^ μ) :
    Pr{let ab ← ($ᵗ ((Fin 4 → E) × E))}[
      sideProduct ab.1 ab.2 P = sideProduct ab.1 ab.2 Q] ≤ overE (4 * 2 ^ μ) := by
  classical
  let φ := algebraMap K E
  let P' := P.map (CompPoly.CMlPolynomialEval.map (n := 4) φ)
  let Q' := Q.map (CompPoly.CMlPolynomialEval.map (n := 4) φ)
  have hne' : P' ≠ Q' := fun h ↦ hne (Algebra.map_tupleMultiset_injective φ φ.injective h)
  let e : (Fin 4 → E) × E ≃ (Option (Fin 4) → E) := {
    toFun := fun ab i ↦ i.elim ab.2 ab.1
    invFun := fun x ↦ (fun i ↦ x (some i), x none)
    left_inv := fun _ ↦ rfl
    right_inv := fun x ↦ funext fun i ↦ by cases i <;> rfl }
  have hval (ab : (Fin 4 → E) × E) (M : Multiset (Vector K 16)) :
      sideProduct ab.1 ab.2 M = MvPolynomial.eval (e ab)
        (Algebra.grandProductPoly (M.map (CompPoly.CMlPolynomialEval.map (n := 4) φ))) := by
    rw [← Algebra.map_grandProductPoly, MvPolynomial.eval_map]
    have h := Algebra.eval₂_grandProductPoly M φ (Vector.ofFn ab.1) ab.2
    have heval : (fun i : Option (Fin 4) ↦ i.elim ab.2 (fun j ↦ (Vector.ofFn ab.1)[j])) =
        e ab := by
      funext i
      cases i with
      | none => rfl
      | some i =>
        change (Vector.ofFn ab.1)[i] = ab.1 i
        simp only [Fin.getElem_fin, Vector.getElem_ofFn]
    rw [heval] at h
    rw [h, sideProduct]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun t _ ↦ by
      rw [fingerprint_eq_eval₂Mle])
  have hcount : Nat.card {ab : (Fin 4 → E) × E //
      sideProduct ab.1 ab.2 P = sideProduct ab.1 ab.2 Q} ≤
      4 * 2 ^ μ * Fintype.card E ^ 4 := by
    have hc := Algebra.card_grandProduct_collision_le P' Q' hne'
      (cap := 2 ^ μ) (by simpa [P'] using hP) (by simpa [Q'] using hQ)
    rw [Nat.card_congr (e.subtypeEquiv (q := fun x ↦
        MvPolynomial.eval x (Algebra.grandProductPoly P') =
          MvPolynomial.eval x (Algebra.grandProductPoly Q')) fun ab ↦ by
            rw [hval, hval]), Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact hc
  have hcard : Fintype.card ((Fin 4 → E) × E) = Fintype.card E * Fintype.card E ^ 4 := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_comm]
  have hdiv : overE (4 * 2 ^ μ) =
      ((4 * 2 ^ μ * Fintype.card E ^ 4 : ℕ) : ENNReal) /
        Fintype.card ((Fin 4 → E) × E) := by
    rw [overE, hcard, Nat.cast_mul (4 * 2 ^ μ), Nat.cast_mul (Fintype.card E),
      ENNReal.mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (pow_ne_zero _ Fintype.card_ne_zero))
        (ENNReal.natCast_ne_top _)]
  rw [hdiv, SampleableType.prEvent_uniformSample_le_div_iff, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  exact hcount

/-- Padding row used only for the public leaf correction, including Keccak's zero-state output. -/
def paddingRow (t : Fin 6) (c : ℕ) : E :=
  if h : t.val = 5 ∧ 90 ≤ c ∧ c < 115 then
    ofK (wordLane (keccakState (fun _ ↦ 0) ⟨c - 90, by omega⟩)) else 0

/-- Every row-local bus flush, in the actual Clean circuit order. -/
def flushes (t : Fin 6) : List (AbstractInteraction K) :=
  (opcodeOperations (tableOpcode t)).interactions

/-- Coordinates of one flush as polynomials of physical table columns. -/
def flushTuple (t : Fin 6) (f : AbstractInteraction K) (v : ℕ → E) : Fin 16 → E :=
  fun i ↦ if i.val = 0 then ofK (channelSep f.channel)
    else MvPolynomial.eval v (rowPolynomial t (f.msg.toList.getD (i.val - 1) (.const 0)))

end
section

/-- Coordinates of a bus flush evaluated directly from the Clean syntax. -/
def flushTupleExec (t : Fin 6) (f : AbstractInteraction K) (v : ℕ → E) : Fin 16 → E :=
  fun i ↦ if i.val = 0 then ofK (channelSep f.channel)
    else rowEval t v (f.msg.toList.getD (i.val - 1) (.const 0))

/-- Direct bus-flush evaluation agrees with its symbolic polynomial definition. -/
@[csimp] theorem flushTuple_code : flushTuple = flushTupleExec := by
  funext t f v i
  simp only [flushTuple, flushTupleExec, rowEval_eq]

end
noncomputable section

/-- Exactly the read-count columns; finalization counts are excluded. -/
def countColumns (t : Fin 6) : List ℕ :=
  if t.val = 0 ∨ t.val = 1 then [11, 12, 13, 14]
  else if t.val = 2 then [6, 7]
  else if t.val = 3 then [11, 12, 13, 14]
  else if t.val = 4 then [8, 9, 10, 11]
  else List.range 27 |>.map (· + 13)

/-- A source block in one of the three product trees. -/
inductive Source where
  /-- One initial/final VM-state tuple. -/
  | state (push : Bool)
  /-- Memory seed or finalize block. -/
  | memory (push : Bool)
  /-- Bytecode seed or finalize block. -/
  | bytecode (push : Bool)
  /-- One flush from every row of a table. -/
  | table (t : Fin 6) (f : AbstractInteraction K)
  /-- One read-count column of a table. -/
  | count (t : Fin 6) (c : ℕ)

/-- Block log-height in the public layout. -/
def Source.height (l : Layout) (prog : Program) : Source → ℕ
  | .state _ => 0
  | .memory _ => l.memoryLog
  | .bytecode _ => prog.logSize
  | .table t _ | .count t _ => l.height t

/-- Blocks ordered by channel boundaries and then by table and flush. -/
def sources (side : Fin 3) : List Source :=
  if side.val = 2 then (List.finRange 6).flatMap fun t ↦ (countColumns t).map (.count t)
  else
    let push := side.val = 0
    [.state push, .memory push, .bytecode push] ++
      (List.finRange 6).flatMap fun t ↦
        ((flushes t).filter fun f ↦ if push then f.direction == .push else f.direction == .pull).map (.table t)

/-- Stable descending-size block layout, so every offset is aligned to its block height. -/
def sortedSources (l : Layout) (prog : Program) (side : Fin 3) : List Source :=
  (sources side).mergeSort fun a b ↦ decide (b.height l prog ≤ a.height l prog)

/-- Number of leaves before the ambient one-padding. -/
def leafCount (l : Layout) (prog : Program) (side : Fin 3) : ℕ :=
  ((sources side).map fun s ↦ 2 ^ s.height l prog).sum

/-- Common product-tree depth, derived from the largest of the three leaf stacks. -/
@[irreducible] def Layout.busDepth (l : Layout) (prog : Program) : ℕ :=
  Nat.clog 2 (max 1 ((List.ofFn (leafCount l prog)).foldl max 0))

/-- A boundary column whose value enters the opening pool. -/
inductive BoundaryColumn where
  /-- One memory limb. -/
  | memory (limb : Fin 3)
  /-- Memory finalize-count column. -/
  | memoryFinalize
  /-- Bytecode finalize-count column. -/
  | bytecodeFinalize
  deriving DecidableEq, Fintype

/-- A logical column claim: physical table column or array-boundary column. -/
inductive ColumnId where
  /-- Table coordinate, including Keccak's virtual output lanes. -/
  | table (t : Fin 6) (c : ℕ)
  /-- Boundary column. -/
  | boundary (c : BoundaryColumn)

/-- Claim pool entry; Keccak output columns route to the separate permutation reduction. -/
structure ColumnClaim where
  /-- Claimed logical column. -/
  column : ColumnId
  /-- Coordinate-order point, low variables first. -/
  point : List E
  /-- Claimed extension-field value. -/
  value : E

/-- The five committed boundary columns, sent once each. -/
abbrev BoundaryValues := BoundaryColumn → E

/-- Interpret boundary columns on the same fixed committed stack. -/
def boundaryValue {prog : Program} (q : Stack prog) (l : Layout) (z : List E) : BoundaryColumn → E
  | .memory j => mle l.memoryLog (fun i ↦ ofK (((imageOf q.execution.data).2
      ⟨i % 2 ^ (imageOf q.execution.data).1, Nat.mod_lt _ (Nat.two_pow_pos _)⟩).limb j)) z
  | .memoryFinalize => mle l.memoryLog (fun i ↦ ofK (q.execution.memoryFinalize
      ⟨i % 2 ^ (imageOf q.execution.data).1, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)) z
  | .bytecodeFinalize => mle prog.logSize (fun i ↦ ofK (q.execution.bytecodeFinalize
      ⟨i % 2 ^ prog.logSize, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)) z

/-- The actual polynomial value owed by a pooled logical column claim. -/
def ColumnClaim.Holds {prog : Program} (q : Stack prog) (l : Layout) (c : ColumnClaim) : Prop :=
  c.value = match c.column with
    | .table t j => LeanVmSecurity.Protocol.column q l t j c.point
    | .boundary j => boundaryValue q l c.point j

/-- Logical Keccak column routing into the stack, and out to Keccak GKR. -/
inductive ClaimDestination where
  /-- Ordinary committed metadata/count column. -/
  | committed
  /-- Packed Keccak input/middle state, with six slot bits. -/
  | keccakSlot (segment : Fin 2) (lane : Fin 25)
  /-- Metadata or the first count, carried in packed slots fifty through sixty-three. -/
  | keccakMetadata (coordinate : Fin 14)
  /-- Virtual output, discharged by Keccak GKR. -/
  | keccakOutput (lane : Fin 25)

/-- Semantic Keccak routing, with fourteen metadata aliases into the packed state region. -/
def claimDestination (t : Fin 6) (c : Fin (opcodeWidth (tableOpcode t))) : ClaimDestination :=
  if h : t.val = 5 ∧ 40 ≤ c.val ∧ c.val < 90 then
    .keccakSlot ⟨(c.val - 40) / 25, by omega⟩ ⟨(c.val - 40) % 25, Nat.mod_lt _ (by decide)⟩
  else if h : t.val = 5 ∧ 90 ≤ c.val ∧ c.val < 115 then
    .keccakOutput ⟨c.val - 90, by omega⟩
  else if h : t.val = 5 ∧ c.val < 14 then .keccakMetadata ⟨c.val, h.2⟩
  else .committed

/-- The committed rows satisfy the public caps on executed rows, including the strict natural-number read cap. -/
theorem Stack.caps {prog : Program} {q : Stack prog} {l : Layout} (hf : q.Fits l) :
    Caps q.execution := by
  have ht (t : Fin 6) : (q.execution.rows (tableOpcode t)).length ≤ 2 ^ maxLogRows := by
    rw [(hf.2.2.2 t).1]
    exact hf.1.1 t
  have heights : ∀ op, (q.execution.rows op).length ≤ 2 ^ maxLogRows := by
    intro op
    cases op with
    | xor => exact ht 0
    | mulNative => exact ht 1
    | setConstant => exact ht 2
    | deref => exact ht 3
    | jump => exact ht 4
    | keccak => exact ht 5
  exact ⟨by rw [hf.2.2.1]; exact hf.1.2, hf.2.1, heights,
    (instance_read_cap q.execution heights).2⟩

end
end LeanVmSecurity.Protocol
