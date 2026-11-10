/-
Copyright (c) 2026 zkSecurity.
Adapted from Verified-zkEVM/leanerVM (Apache-2.0), revision a9d42bfdae8081a4e16aef1cd8526cdaa2a8f4d6:
LeanerVM.Protocol.Bus and BusSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Protocol.GrandProduct
public import LeanVmSecurity.Protocol.Algebra.AmbientStacking
public import LeanVmSecurity.Protocol.Algebra.Mle
public import LeanVmSecurity.Protocol.Algebra.PaddedProduct

/-! Bus fingerprinting, three product trees, shared GKR point, and the leaf-decomposition seam. The witness is the same logical stack at every prefix, bound by equality to `q₀`. Public input and Keccak validity are external obligations, not assumed riders of this protocol. -/

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

@[expose] public section

namespace LeanVmSecurity.Protocol.Bus

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp MvPolynomial


/-- Public index-column evaluation, using low-first g-power addresses. -/
def indexColumn (κ : ℕ) (z : List E) : E :=
  ∏ k : Fin κ, ((1 - z.getD k.val 0) + z.getD k.val 0 * ofK (gpow (2 ^ k.val)))

/-- Compute a public generator power with the certified word multiplication. -/
def generatorPower (n : Nat) : K :=
  BF64.Word.toField (BF64.wordPow (BF64.Word.ofField 1) BF64.Word.mulMasked
    (BF64.Word.ofField g) n)

/-- Word generator powers equal the base-field power specification. -/
theorem generatorPower_eq (n : Nat) : generatorPower n = gpow n := by
  unfold generatorPower
  rw [BF64.map_wordPow BF64.Word.toField BF64.Word.toField_injective (BF64.Word.ofField 1)
    BF64.Word.mulMasked (BF64.Word.toField_ofField 1) BF64.Word.toField_mulMasked,
    BF64.Word.toField_ofField]

/-- Evaluate the public index column with certified word generator powers. -/
def indexColumnNative (n : Nat) (point : List E) : E :=
  ∏ k : Fin n, ((1 - point.getD k.val 0) +
    point.getD k.val 0 * ofK (generatorPower (2 ^ k.val)))

/-- Compiled public index columns retain their exact field evaluation. -/
@[csimp] theorem indexColumn_native : indexColumn = indexColumnNative := by
  funext n point
  simp only [indexColumn, indexColumnNative, generatorPower_eq]

/-- The side's table polynomial, before the public padding correction. -/
def form (α : Fin 4 → E) (β : E) (s : Source) (v : ℕ → E) : E :=
  match s with
  | .table t f => β - fingerprintE α (flushTuple t f v)
  | .count _ c => v c
  | _ => 0

/-- Boundary-block leaf evaluation from public data and the five supplied boundary columns. -/
def boundaryLeaf (prog : Program) (l : Layout) (α : Fin 4 → E) (β : E)
    (vals : BoundaryValues) (s : Source) (z : List E) : E :=
  match s with
  | .state push =>
    let r := if push then Regs.initial else Regs.final prog
    β - fingerprintE α (fun i ↦ if i.val = 0 then ofK (gpow 0)
      else if i.val = 1 then ofK r.pc else if i.val = 2 then ofK r.fp else 0)
  | .memory push => β - fingerprintE α (fun i ↦
      if i.val = 0 then ofK (gpow 1)
      else if i.val = 1 then indexColumn l.memoryLog z
      else if i.val = 2 then if push then 1 else vals .memoryFinalize
      else if h : 3 ≤ i.val ∧ i.val < 6 then vals (.memory ⟨i.val - 3, by omega⟩) else 0)
  | .bytecode push => β - fingerprintE α (fun i ↦
      if i.val = 0 then ofK (gpow 2)
      else if i.val = 1 then indexColumn prog.logSize z
      else if i.val = 2 then if push then 1 else vals .bytecodeFinalize
      else if h : 3 ≤ i.val ∧ i.val < 14 then
        mle prog.logSize (fun j ↦ ofK ((entry (prog.code
          ⟨j % 2 ^ prog.logSize, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)).get ⟨i.val - 3, by omega⟩)) z
      else 0)
  | _ => 0

/-- Public correction for arbitrary padding cells; executed rows receive no correction. -/
def paddingCorrection (l : Layout) (α : Fin 4 → E) (β : E) (s : Source) (z : List E) : E :=
  match s with
  | .table t _ | .count t _ =>
      (1 - form α β s (paddingRow t)) *
        mle (l.height t) (fun i ↦ if l.executed t ≤ i then 1 else 0) z
  | _ => 0

/-- Padding selector mass with constant empty-table and full-table cases. -/
def paddingMass (height executed : ℕ) (z : List E) : E :=
  if executed = 0 then 1
  else if 2 ^ height ≤ executed then 0
  else mle height (fun i ↦ if executed ≤ i then 1 else 0) z

/-- The constant padding cases agree with the original multilinear selector. -/
theorem paddingMass_eq (height executed : ℕ) (z : List E) :
    paddingMass height executed z = mle height (fun i ↦ if executed ≤ i then 1 else 0) z := by
  unfold paddingMass
  split_ifs with empty full
  · simp only [empty, Nat.zero_le, ite_true, mle_const]
  · symm
    unfold mle
    apply Finset.sum_eq_zero
    intro i _
    have outside : ¬ executed ≤ i.val := by have := i.isLt; omega
    simp only [outside, ite_false, zero_mul]
  · rfl

/-- Public padding correction using the exact constant selector cases. -/
def paddingCorrectionFast (l : Layout) (α : Fin 4 → E) (β : E) (s : Source) (z : List E) : E :=
  match s with
  | .table t _ | .count t _ =>
      (1 - form α β s (paddingRow t)) * paddingMass (l.height t) (l.executed t) z
  | _ => 0

/-- Compiled padding corrections preserve the original public expression. -/
@[csimp] theorem paddingCorrection_code : paddingCorrection = paddingCorrectionFast := by
  funext l α β s z
  cases s <;> simp only [paddingCorrection, paddingCorrectionFast, paddingMass_eq]

/-- Corrected leaves fixed by the committed stack before GKR's challenges. -/
def sourceLeaf {prog : Program} (l : Layout) (q : Stack prog)
    (α : Fin 4 → E) (β : E) (s : Source) (i : ℕ) : E :=
  let z := List.ofFn fun k : Fin (s.height l prog) ↦ bit i k.val
  match s with
  | .table t _ | .count t _ =>
      form α β s (fun c ↦ ofK (((q.rows t)[i]?.getD #[])[c]?.getD 0)) +
        if l.executed t ≤ i then 1 - form α β s (paddingRow t) else 0
  | _ => boundaryLeaf prog l α β (boundaryValue q l z) s z

/-- Stack the aligned source blocks and fill every unused ambient leaf with one. -/
def stackLeaves {prog : Program} (l : Layout) (q : Stack prog) (α : Fin 4 → E) (β : E) :
    List Source → ℕ → E
  | [], _ => 1
  | s :: rest, i => if i < 2 ^ s.height l prog then sourceLeaf l q α β s i
      else stackLeaves l q α β rest (i - 2 ^ s.height l prog)

/-- Three common-depth leaf vectors: push, pull, count. -/
def leaves {prog : Program} (l : Layout) (α : Fin 4 → E) (β : E)
    (q : Stack prog) (side : Fin 3) (i : ℕ) : E :=
  stackLeaves l q α β (sortedSources l prog side) i

/-- Every source block's public selector weight at the shared leaf point. -/
def selectorWeight (μ κ offset : ℕ) (ζ : List E) : E :=
  ∏ k : Fin (μ - κ), eqFactor (ζ.getD (κ + k.val) 0) (bit (offset / 2 ^ κ) k.val)

/-- Sum a block expression with its aligned selector weight. -/
def sumBlocks (prog : Program) (l : Layout) (ζ : List E)
    (value : Source → E) : List Source → ℕ → E
  | [], _ => 0
  | s :: rest, offset =>
      selectorWeight (l.busDepth prog) (s.height l prog) offset ζ * value s +
        sumBlocks prog l ζ value rest (offset + 2 ^ s.height l prog)

/-- Evaluate a block list at one shared depth, omitting zero contributions. -/
def sumBlocksAt (depth : Nat) (prog : Program) (l : Layout) (ζ : List E)
    (value : Source → E) : List Source → Nat → E
  | [], _ => 0
  | s :: rest, offset =>
      let height := s.height l prog
      let term := value s
      (if term = 0 then 0 else selectorWeight depth height offset ζ * term) +
        sumBlocksAt depth prog l ζ value rest (offset + 2 ^ height)

/-- Sharing the public depth and omitting zeros preserves every aligned block sum. -/
theorem sumBlocksAt_eq (prog : Program) (l : Layout) (ζ : List E) (value : Source → E)
    (sources : List Source) (offset : Nat) :
    sumBlocksAt (l.busDepth prog) prog l ζ value sources offset =
      sumBlocks prog l ζ value sources offset := by
  induction sources generalizing offset with
  | nil => rfl
  | cons source sources ih =>
    simp only [sumBlocksAt.eq_2, sumBlocks.eq_2, ih]
    split_ifs with zero
    · rw [zero, mul_zero]
    · rfl

section WordBlocks
set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
open BF64

/-- Evaluate a public aligned-block selector with one word factor per coordinate. -/
def selectorWord (depth height offset : Nat) (point : List E) : WordExt3 :=
  ∏ k : Fin (depth-height),
    let x := WordExt3.ofField (point.getD (height+k.val) 0)
    if (offset / 2^height).testBit k.val then x else 1-x
/-- Convert an aligned-block selector at its public interface. -/
def selectorWeightWord (depth height offset : Nat) (point : List E) : E :=
  (selectorWord depth height offset point).toField
/-- Boolean selector factors and their word product retain the full specification weight. -/
theorem selectorWeightWord_eq (depth height offset : Nat) (point : List E) :
    selectorWeightWord depth height offset point = selectorWeight depth height offset point := by
  unfold selectorWeightWord selectorWord selectorWeight
  change WordExt3.ringEquiv (∏ k : Fin (depth-height), _) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro k _
  dsimp only
  split_ifs with bitSet
  · simp only [bit, bitSet, ite_true, eqFactor, sub_self, mul_zero, zero_add, mul_one]
    exact WordExt3.toField_ofField _
  · simp only [bit, bitSet, Bool.false_eq_true, ite_false, eqFactor, sub_zero, mul_one, mul_zero, add_zero]
    rw [map_sub, map_one]
    change 1-WordExt3.toField (WordExt3.ofField _) = _
    rw [WordExt3.toField_ofField]
/-- Accumulate aligned source contributions in the word extension. -/
def sumBlocksWord (depth : Nat) (prog : Semantics.Program) (layout : Layout) (point : List E)
    (value : Source → E) : List Source → Nat → WordExt3
  | [], _ => 0
  | source :: rest, offset =>
    let height := source.height layout prog
    let term := value source
    (if term = 0 then 0 else selectorWord depth height offset point * WordExt3.ofField term) +
      sumBlocksWord depth prog layout point value rest (offset + 2^height)
/-- Word block accumulation equals every aligned public source sum. -/
theorem sumBlocksWord_eq (depth : Nat) (prog : Semantics.Program) (layout : Layout) (point : List E)
    (value : Source → E) (sources : List Source) (offset : Nat) :
    (sumBlocksWord depth prog layout point value sources offset).toField =
      sumBlocksAt depth prog layout point value sources offset := by
  induction sources generalizing offset with
  | nil => rfl
  | cons source rest ih =>
    simp only [sumBlocksWord.eq_2, sumBlocksAt.eq_2]
    change WordExt3.ringEquiv (_ + _) = _
    rw [map_add]
    change WordExt3.toField _ + WordExt3.toField _ = _
    rw [ih]
    congr 1
    split_ifs with zero
    · rfl
    · change WordExt3.ringEquiv (_ * _) = _
      rw [map_mul]
      change selectorWeightWord depth _ offset point * WordExt3.toField (WordExt3.ofField _) = _
      rw [selectorWeightWord_eq, WordExt3.toField_ofField]
end WordBlocks

/-- Prepare the fixed bus depth before evaluating its source blocks. -/
def sumBlocksFast (prog : Program) (l : Layout) (ζ : List E) (value : Source → E)
    (sources : List Source) (offset : Nat) : E :=
  sumBlocksAt (l.busDepth prog) prog l ζ value sources offset

/-- Compiled bus forms share the depth and skip absent source contributions. -/
@[csimp] theorem sumBlocks_code : sumBlocks = sumBlocksFast := by
  funext prog l ζ value sources offset
  exact (sumBlocksAt_eq prog l ζ value sources offset).symm

/-- Retain all aligned-block products and the accumulator in the word extension. -/
def sumBlocksNative (prog : Program) (l : Layout) (point : List E)
    (value : Source → E) (sources : List Source) (offset : Nat) : E :=
  (sumBlocksWord (l.busDepth prog) prog l point value sources offset).toField

set_option backward.isDefEq.respectTransparency false in
/-- Compiled block sums preserve every source contribution and public selector. -/
@[csimp] theorem sumBlocks_word : sumBlocksFast = sumBlocksNative := by
  funext prog l point value sources offset
  exact (sumBlocksWord_eq (l.busDepth prog) prog l point value sources offset).symm

/-- The contribution of one table to one side, at supplied column evaluations. -/
def tableForm (prog : Program) (l : Layout) (α : Fin 4 → E) (β : E) (ζ : List E)
    (side : Fin 3) (t : Fin 6) (v : ℕ → E) : E :=
  sumBlocks prog l ζ (fun s ↦ match s with
    | .table j _ | .count j _ => if j = t then form α β s v else 0
    | _ => 0) (sortedSources l prog side) 0

/-- Polynomial form of one table-owned source block. -/
noncomputable def formPolynomial (α : Fin 4 → E) (β : E) : Source → MvPolynomial ℕ E
  | .table t f => MvPolynomial.C β - ∑ i : Fin 16,
      MvPolynomial.C (∏ k : Fin 4, eqFactor (α k) (bit i.val k.val)) *
        (if i.val = 0 then MvPolynomial.C (ofK (channelSep f.channel))
          else rowPolynomial t (f.msg.toList.getD (i.val - 1) (.const 0)))
  | .count _ c => MvPolynomial.X c
  | _ => 0

/-- Symbolic bus contribution of one source owned by the specified table. -/
noncomputable def ownedFormPolynomial (α : Fin 4 → E) (β : E) (t : Fin 6)
    (s : Source) : MvPolynomial ℕ E :=
  match s with
  | .table t' _ | .count t' _ => if t' = t then formPolynomial α β s else 0
  | _ => 0

/-- Symbolic selector-weighted block sum with its aligned public offset. -/
noncomputable def blockPolynomial (prog : Program) (l : Layout) (α : Fin 4 → E) (β : E)
    (ζ : List E) (t : Fin 6) : List Source → ℕ → MvPolynomial ℕ E
  | [], _ => 0
  | s :: rest, offset =>
      MvPolynomial.C (selectorWeight (l.busDepth prog) (s.height l prog) offset ζ) *
        ownedFormPolynomial α β t s +
      blockPolynomial prog l α β ζ t rest (offset + 2 ^ s.height l prog)

/-- Public selector-weighted bus form as a quadratic polynomial in one table's columns. -/
noncomputable def tableFormPolynomial (prog : Program) (l : Layout) (α : Fin 4 → E) (β : E)
    (ζ : List E) (side : Fin 3) (t : Fin 6) : MvPolynomial ℕ E :=
  blockPolynomial prog l α β ζ t (sortedSources l prog side) 0

/-- The symbolic source form evaluates to the row-local bus contribution. -/
theorem form_eq_eval (α : Fin 4 → E) (β : E) (s : Source) (v : ℕ → E) :
    form α β s v = MvPolynomial.eval v (formPolynomial α β s) := by
  cases s with
  | state _ | memory _ | bytecode _ => simp only [form, formPolynomial, map_zero]
  | count t c => simp only [form, formPolynomial, MvPolynomial.eval_X]
  | table t f =>
      simp only [form, formPolynomial, fingerprintE, flushTuple, map_sub,
        map_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C]
      apply congrArg (fun x : E ↦ β - x)
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.val = 0
      · simp only [hi, ↓reduceIte, MvPolynomial.eval_C]
        exact mul_comm _ _
      · simp only [hi, ↓reduceIte]
        exact mul_comm _ _

/-- The row evaluator and formal polynomial describe the same bus debt. -/
theorem tableForm_eq_eval (prog : Program) (l : Layout) (α : Fin 4 → E) (β : E)
    (ζ : List E) (side : Fin 3) (t : Fin 6) (v : ℕ → E) :
    tableForm prog l α β ζ side t v =
      MvPolynomial.eval v (tableFormPolynomial prog l α β ζ side t) := by
  have blocks (ss : List Source) (offset : ℕ) :
      sumBlocks prog l ζ (fun s ↦ match s with
        | .table j _ | .count j _ => if j = t then form α β s v else 0
        | _ => 0) ss offset =
      MvPolynomial.eval v (blockPolynomial prog l α β ζ t ss offset) := by
    induction ss generalizing offset with
    | nil => simp only [sumBlocks, blockPolynomial, map_zero]
    | cons s ss ih =>
        simp only [sumBlocks, blockPolynomial, MvPolynomial.eval_add,
          MvPolynomial.eval_mul, MvPolynomial.eval_C, ← ih]
        apply congrArg (fun x : E ↦
          selectorWeight (l.busDepth prog) (s.height l prog) offset ζ * x +
            sumBlocks prog l ζ (fun s ↦ match s with
              | .table j _ | .count j _ => if j = t then form α β s v else 0
              | _ => 0) ss (offset + 2 ^ s.height l prog))
        cases s with
        | state _ | memory _ | bytecode _ => exact (map_zero (MvPolynomial.eval v)).symm
        | table j f | count j c =>
          dsimp only [ownedFormPolynomial]
          split_ifs with h
          · exact form_eq_eval α β _ v
          · exact (map_zero (MvPolynomial.eval v)).symm
  exact blocks _ _

/-- Substituting multilinear columns into one fingerprint form gives degree at most two. -/
theorem form_substitute_degree {σ : Type} (α : Fin 4 → E) (β : E) (t : Fin 6) (f : AbstractInteraction K)
    (hf : ∀ i : Fin 15, (f.msg.toList.getD i.val (.const 0)).degreeBound ≤ 2)
    (p : ℕ → MvPolynomial σ E) (j : σ) (hp : ∀ c, (p c).degreeOf j ≤ 1) :
    (bind₁ p (formPolynomial α β (.table t f))).degreeOf j ≤ 2 := by
  classical
  simp only [formPolynomial, map_sub, map_sum, map_mul, bind₁_C_right]
  refine (degreeOf_sub_le j _ _).trans (max_le (by simp only [degreeOf_C]; omega) ?_)
  refine (degreeOf_sum_le j _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  refine (degreeOf_mul_le j _ _).trans ?_
  rw [degreeOf_C, zero_add]
  split_ifs with hi
  · simp only [bind₁_C_right, degreeOf_C, Nat.zero_le]
  · exact (rowPolynomial_substitute_degreeOf t _ p j hp).trans (hf ⟨i.val - 1, by omega⟩)
set_option maxRecDepth 4096 in
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000 in
/-- Every coordinate of an actual flush has degree at most two. -/
theorem flush_degree (t : Fin 6) :
    ∀ f ∈ flushes t, ∀ i : Fin 15,
      (f.msg.toList.getD i.val (.const 0)).degreeBound ≤ 2 := by
  fin_cases t <;> decide +kernel

set_option maxRecDepth 8192 in
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000 in
/-- Bus flushes read only the table phase's transmitted coordinates. -/
theorem flush_transmitted (t : Fin 6) :
    ∀ f ∈ flushes t, ∀ i : Fin 15,
      transmittedExpression t (f.msg.toList.getD i.val (.const 0)) := by
  fin_cases t <;> decide +kernel

/-- Read counts are among the table phase's transmitted coordinates. -/
theorem countColumn_transmitted (t : Fin 6) :
    ∀ c ∈ countColumns t, tableValueUsed t c := by
  fin_cases t <;> decide +kernel

/-- Every source in a bus side uses a flush from its owner's actual instruction circuit. -/
theorem source_valid (side : Fin 3) (s : Source) (hs : s ∈ sources side) :
    match s with | .table t f => f ∈ flushes t | _ => True := by
  unfold sources at hs
  split_ifs at hs
  · obtain ⟨t, _, ht⟩ := List.mem_flatMap.mp hs
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp ht
    trivial
  · rcases List.mem_append.mp hs with hb | ht
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> trivial
    · obtain ⟨t, _, ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ht
      exact (List.mem_filter.mp hf).1

/-- Equal source values produce equal aligned block sums. -/
theorem sumBlocks_congr (prog : Program) (l : Layout) (ζ : List E)
    (v w : Source → E) (ss : List Source) (offset : ℕ)
    (agree : ∀ s ∈ ss, v s = w s) :
    sumBlocks prog l ζ v ss offset = sumBlocks prog l ζ w ss offset := by
  induction ss generalizing offset with
  | nil => rfl
  | cons s ss ih =>
    rw [sumBlocks, sumBlocks, agree s (List.mem_cons_self ..),
      ih _ (fun x hx => agree x (List.mem_cons_of_mem s hx))]

/-- A count source comes from its table's declared count columns. -/
theorem source_count_valid (side : Fin 3) (t : Fin 6) (c : ℕ)
    (member : Source.count t c ∈ sources side) : c ∈ countColumns t := by
  unfold sources at member
  split_ifs at member
  · obtain ⟨j, _, hc⟩ := List.mem_flatMap.mp member
    obtain ⟨c', hc', eq⟩ := List.mem_map.mp hc
    cases eq
    exact hc'
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with impossible | member
    · rcases impossible with h | h | h <;> cases h
    · obtain ⟨j, _, hf⟩ := List.mem_flatMap.mp member
      obtain ⟨f, _, eq⟩ := List.mem_map.mp hf
      cases eq

set_option backward.isDefEq.respectTransparency false in
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000 in
/-- Bus forms depend only on columns transmitted in the final table message. -/
theorem tableForm_congr (prog : Program) (l : Layout) (α : Fin 4 → E) (β : E)
    (ζ : List E) (side : Fin 3) (t : Fin 6) (v w : ℕ → E)
    (agree : ∀ c, tableValueUsed t c → v c = w c) :
    tableForm prog l α β ζ side t v = tableForm prog l α β ζ side t w := by
  unfold tableForm
  apply sumBlocks_congr
  intro s member
  have valid : s ∈ sources side := by simpa only [sortedSources, List.mem_mergeSort] using member
  cases s with
  | state _ | memory _ | bytecode _ => rfl
  | count j c =>
    change (if j = t then v c else 0) = (if j = t then w c else 0)
    split_ifs with hj
    · subst j
      exact agree c (countColumn_transmitted t c (source_count_valid side t c valid))
    · rfl
  | table j f =>
    change (if j = t then form α β (.table j f) v else 0) =
      (if j = t then form α β (.table j f) w else 0)
    split_ifs with hj
    · subst j
      have hf := source_valid side (.table t f) valid
      have tuple : flushTuple t f v = flushTuple t f w := by
        funext i
        unfold flushTuple
        split_ifs with hi
        · rfl
        · exact rowPolynomial_eval_congr t _
            (flush_transmitted t f hf ⟨i.val - 1, by omega⟩) v w agree
      change β - fingerprintE α (flushTuple t f v) = β - fingerprintE α (flushTuple t f w)
      rw [tuple]
    · rfl

/-- Substituting multilinear columns into a side's table form has degree at most two. -/
theorem tableForm_substitute_degree {σ : Type} (prog : Program) (l : Layout)
    (α : Fin 4 → E) (β : E) (ζ : List E) (side : Fin 3) (t : Fin 6)
    (p : ℕ → MvPolynomial σ E) (j : σ) (hp : ∀ c, (p c).degreeOf j ≤ 1) :
    (bind₁ p (tableFormPolynomial prog l α β ζ side t)).degreeOf j ≤ 2 := by
  classical
  have hb (s : Source) (hs : s ∈ sortedSources l prog side) :
      (bind₁ p (ownedFormPolynomial α β t s)).degreeOf j ≤ 2 := by
    have hs' : s ∈ sources side := (List.mergeSort_perm _ _).mem_iff.mp hs
    have hv := source_valid side s hs'
    cases s with
    | state _ | memory _ | bytecode _ => simp only [ownedFormPolynomial, map_zero, degreeOf_zero, Nat.zero_le]
    | count t' c =>
      dsimp only [ownedFormPolynomial]
      split_ifs
      · simpa only [formPolynomial, bind₁_X_right] using (hp c).trans (by decide : 1 ≤ 2)
      · simp only [map_zero, degreeOf_zero, Nat.zero_le]
    | table t' f =>
      dsimp only [ownedFormPolynomial]
      split_ifs
      · exact form_substitute_degree α β t' f (flush_degree t' f hv) p j hp
      · simp only [map_zero, degreeOf_zero, Nat.zero_le]
  have blocks (ss : List Source) (hs : ∀ s ∈ ss, s ∈ sortedSources l prog side)
      (offset : ℕ) : (bind₁ p (blockPolynomial prog l α β ζ t ss offset)).degreeOf j ≤ 2 := by
    induction ss generalizing offset with
    | nil => simp only [blockPolynomial, map_zero, degreeOf_zero, Nat.zero_le]
    | cons s ss ih =>
      simp only [blockPolynomial, map_add, map_mul, bind₁_C_right]
      apply (degreeOf_add_le j _ _).trans
      apply max_le
      · exact (degreeOf_mul_le j _ _).trans (by simpa only [degreeOf_C, zero_add] using hb s (hs s (List.mem_cons_self)))
      · exact ih (fun s h ↦ hs s (List.mem_cons_of_mem _ h)) _
  exact blocks _ (fun _ h ↦ h) _

/-- Public boundary, per-block correction, and unused-leaf contribution. -/
def publicPart (prog : Program) (l : Layout) (α : Fin 4 → E) (β : E)
    (ζ : List E) (vals : BoundaryValues) (side : Fin 3) : E :=
  let blocks := sortedSources l prog side
  sumBlocks prog l ζ (fun s ↦ boundaryLeaf prog l α β vals s (ζ.take (s.height l prog)) +
    paddingCorrection l α β s (ζ.take (s.height l prog))) blocks 0 +
      (1 - sumBlocks prog l ζ (fun _ ↦ 1) blocks 0)

/-- The bus output: one shared point, three table debts, and the boundary claims. -/
structure Output where
  /-- Fingerprint challenge retained for rebuilding all table bus forms. -/
  alpha : Fin 4 → E
  /-- Multiset-product challenge. -/
  beta : E
  /-- The actual GKR terminal point; no new zerocheck point is drawn. -/
  point : List E
  /-- Remainder for push, pull, and count. -/
  remainders : Fin 3 → E
  /-- Boundary column evaluations pooled for the PCS. -/
  boundary : BoundaryValues
  /-- Whether all public checks passed. -/
  active : Bool

/-- Convert the three leaf claims and boundary values into the table-sumcheck debts. -/
def output (prog : Program) (l : Layout) (α : Fin 4 → E) (β : E)
    (c : GrandProduct.Claim) (vals : BoundaryValues) (active : Bool) : Output :=
  ⟨α, β, c.point, fun s ↦ c.values s - publicPart prog l α β c.point vals s, vals, active⟩

/-- The five boundary claims at their own low-coordinate points. -/
def Output.claims (prog : Program) (l : Layout) (o : Output) : List ColumnClaim :=
  ([BoundaryColumn.memory 0, .memory 1, .memory 2, .memoryFinalize, .bytecodeFinalize].map fun c ↦
    let κ := match c with | .memory _ | .memoryFinalize => l.memoryLog | .bytecodeFinalize => prog.logSize
    (⟨.boundary c, o.point.take κ, o.boundary c⟩ : ColumnClaim))

/-- Each table's residual MLE is zero at the recycled point. -/
def RidersAt {prog : Program} (l : Layout) (o : Output) (q : Stack prog) : Prop :=
  ∀ t, ∀ C ∈ constraints t, GrandProduct.rider l q t C (o.point.take (l.height t)) = 0

/-- The exact leaf-decomposition endpoint: boundary claims and three debts, plus recycled rider claims. -/
def Terminal {prog : Program} (l : Layout) (o : Output) (q : Stack prog) : Prop :=
  o.active = true ∧ q.Fits l ∧ o.point.length = l.busDepth prog ∧ RidersAt l o q ∧
    (∀ c ∈ o.claims prog l, c.Holds q l) ∧
    ∀ side, o.remainders side = ∑ t : Fin 6,
      mle (l.height t) (fun i ↦ tableForm prog l o.alpha o.beta o.point side t
        (fun c ↦ ofK (((q.rows t)[i]?.getD #[])[c]?.getD 0))) (o.point.take (l.height t))

/-- The bus's semantic input obligation, excluding separately proved public input and Keccak validity. -/
def Input {prog : Program} (l : Layout) (q : Stack prog) : Prop :=
  q.Fits l ∧ q.execution.bus.Balanced ∧ q.execution.CountsNonzero ∧ GrandProduct.RidersZero l q

/-- Predicate after the fingerprint challenge, allowing just its fixed product collision. -/
def afterFingerprint {prog : Program} (l : Layout) (α : Fin 4 → E) (β : E) (q : Stack prog) : Prop :=
  q.Fits l ∧ q.execution.CountsNonzero ∧ GrandProduct.RidersZero l q ∧
    (∏ i : Fin (2 ^ l.busDepth prog), leaves l α β q 0 i.val) =
      ∏ i : Fin (2 ^ l.busDepth prog), leaves l α β q 1 i.val

/-- Terminal leaf predicate before sending boundary values. -/
def leafRelation {prog : Program} (l : Layout) (α : Fin 4 → E) (β : E)
    (c : GrandProduct.Claim) (active : Bool) (q : Stack prog) : Prop :=
  active = true ∧ q.Fits l ∧ c.Holds (l.busDepth prog) (l.busDepth prog) (leaves l α β q) ∧
    ∀ t, ∀ C ∈ constraints t, GrandProduct.rider l q t C (c.point.take (l.height t)) = 0

/-- The boundary evaluations are the last message of the bus phase. -/
def terminalProtocol : Protocol := .public .sender BoundaryValues fun _ ↦ .done

/-- Public-coin bus protocol, sharing one announced root between pushes and pulls. -/
def protocol (prog : Program) (l : Layout) : Protocol :=
  .public .receiver ((Fin 4 → E) × E) fun _ ↦
    .public .sender (E × E) fun _ ↦
      GrandProduct.protocol terminalProtocol (GrandProduct.layers (l.busDepth prog)) 0

set_option smartUnfolding false in
set_option backward.isDefEq.respectTransparency false in
/-- Full prefix predicates on the actual transcript tree; every carrier remains `Stack prog`. -/
def labels (prog : Program) (l : Layout) : Retained.Labels (Stack prog) (protocol prog l).tree :=
  ⟨Input l, fun (ab : (Fin 4 → E) × E) ↦ ⟨afterFingerprint l ab.1 ab.2, fun (roots : E × E) ↦
    GrandProduct.labels l (l.busDepth prog) (leaves l ab.1 ab.2) terminalProtocol
      (fun c active ↦ ⟨leafRelation l ab.1 ab.2 c active, fun vals ↦
        Terminal l (output prog l ab.1 ab.2 c vals active)⟩)
      (GrandProduct.layers (l.busDepth prog)) 0 ⟨[], ![roots.1, roots.1, roots.2]⟩
      (decide (roots.2 ≠ 0))⟩⟩

set_option smartUnfolding false in
set_option backward.isDefEq.respectTransparency false in
/-- The named bus extractor consists entirely of identity stack maps. -/
def extractor (prog : Program) (l : Layout) (q₀ : Stack prog) :
    RoundExtractor (protocol prog l).tree (Retained.state q₀ (Input l)) :=
  Retained.extractor q₀ (labels prog l)

/-- Concrete schedule: one joint alpha/beta draw, then the GKR's layer draws. -/
noncomputable def challenges (prog : Program) (l : Layout) :
    RoundExtractor.ChallengeSchedule (protocol prog l).tree (protocol prog l).roles :=
  ⟨⟨$ᵗ ((Fin 4 → E) × E), overE (4 * 2 ^ l.busDepth prog)⟩, fun _ ↦
    ⟨PUnit.unit, fun (roots : E × E) ↦ GrandProduct.challenges terminalProtocol
      ⟨PUnit.unit, fun _ ↦ PUnit.unit⟩ (GrandProduct.layers (l.busDepth prog)) 0
        ⟨[], ![roots.1, roots.1, roots.2]⟩⟩⟩

set_option smartUnfolding false in
set_option backward.isDefEq.respectTransparency false in
/-- Parse the bus endpoint from the actual transcript; abort exports no claim. -/
def outputClaim (prog : Program) (l : Layout) (path : (protocol prog l).tree.ExecutionPath) :
    Option Output := do
  let ab : (Fin 4 → E) × E := path.1
  let roots : E × E := path.2.1
  let (c, active, boundaryPath) ← GrandProduct.result terminalProtocol
    (GrandProduct.layers (l.busDepth prog)) 0 ⟨[], ![roots.1, roots.1, roots.2]⟩
    (decide (roots.2 ≠ 0)) path.2.2
  return output prog l ab.1 ab.2 c boundaryPath.1 active

/-- Bus endpoint claim family, with an explicit rejecting branch. -/
def claimFamily : ClaimFamily Unit := ⟨fun _ ↦ Option Output⟩

/-- The exact bound-stack bus terminal problem, ready for table/PCS composition. -/
def terminalProblem (prog : Program) (l : Layout) (q₀ : Stack prog) : Problem claimFamily where
  Witness _ _ := Stack prog
  admissible _ _ := True
  rel _ claim q := q = q₀ ∧ match claim with | none => False | some o => Terminal l o q
  rel_admissible := by intros; trivial

/-- Parsing the bus transcript preserves its exact endpoint predicate. -/
theorem outputClaim_endpoint (prog : Program) (l : Layout)
    (path : (protocol prog l).tree.ExecutionPath) :
    Retained.endpoint (labels prog l) path =
      match outputClaim prog l path with | none => fun _ ↦ False | some o => Terminal l o := by
  rcases path with ⟨ab, roots, path⟩
  change (Fin 4 → E) × E at ab
  change E × E at roots
  change (GrandProduct.protocol terminalProtocol (GrandProduct.layers (l.busDepth prog)) 0).tree.ExecutionPath at path
  change Retained.endpoint (GrandProduct.labels l (l.busDepth prog)
    (leaves l ab.1 ab.2) terminalProtocol
    (fun c active ↦ ⟨leafRelation l ab.1 ab.2 c active, fun vals ↦
      Terminal l (output prog l ab.1 ab.2 c vals active)⟩)
    (GrandProduct.layers (l.busDepth prog)) 0 ⟨[], ![roots.1, roots.1, roots.2]⟩
    (decide (roots.2 ≠ 0))) path = _
  erw [GrandProduct.result_endpoint]
  unfold outputClaim
  dsimp only
  cases hr : GrandProduct.result terminalProtocol (GrandProduct.layers (l.busDepth prog)) 0
    ⟨[], ![roots.1, roots.1, roots.2]⟩ (decide (roots.2 ≠ 0)) path with
  | none => rfl
  | some parsed => rcases parsed with ⟨c, active, rest⟩; rfl

set_option smartUnfolding false in
set_option backward.isDefEq.respectTransparency false in
/-- The named extractor's terminal knowledge is precisely the leaf decomposition into column claims and table debts. -/
def terminalRelation (prog : Program) (l : Layout) (q₀ : Stack prog) :
    TerminalRelation (extractor prog l q₀) (terminalProblem prog l q₀) (fun _ ↦ ())
      (outputClaim prog l) := by
  unfold extractor terminalProblem claimFamily
  refine ⟨Retained.terminalEquiv q₀ (labels prog l), ?_⟩
  intro path witness
  refine (Retained.terminal_iff q₀ (labels prog l) path witness).trans ?_
  dsimp only [Retained.state]
  rw [outputClaim_endpoint]
  cases outputClaim prog l path <;> rfl

/-- A member of a finite list is bounded by its maximum fold. -/
theorem le_max_fold (xs : List ℕ) (a x : ℕ) (hx : x ≤ a ∨ x ∈ xs) : x ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => exact hx.resolve_right List.not_mem_nil
  | cons b xs ih =>
    apply ih
    rcases hx with hx | hx
    · exact Or.inl (hx.trans (le_max_left _ _))
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl (le_max_right _ _)
      · exact Or.inr hx
/-- Every side fits the common ambient leaf cube. -/
theorem leafCount_le (l : Layout) (prog : Program) (side : Fin 3) :
    leafCount l prog side ≤ 2 ^ l.busDepth prog := by
  unfold Layout.busDepth
  apply le_trans (le_trans (le_max_fold _ _ _ (Or.inr (List.mem_ofFn.mpr ⟨side, rfl⟩)))
    (le_max_right 1 _))
  exact Nat.le_pow_clog (by decide) _
/-- A source's whole block is bounded by its side's leaf count. -/
theorem sourceHeight_le_depth (l : Layout) (prog : Program) (s : Source) (side : Fin 3)
    (hs : s ∈ sources side) : s.height l prog ≤ l.busDepth prog := by
  apply (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
  apply le_trans ?_ (leafCount_le l prog side)
  unfold leafCount
  exact List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
/-- Every table supplies at least its bytecode read counter to the count tree. -/
theorem countColumns_nonempty (t : Fin 6) : ∃ c, c ∈ countColumns t := by
  fin_cases t <;> simp [countColumns]
  exact ⟨0, by decide⟩
/-- The common bus cube contains every table's variables. -/
theorem maxHeight_le_depth (l : Layout) (prog : Program) : l.maxHeight ≤ l.busDepth prog := by
  have each (t : Fin 6) : l.height t ≤ l.busDepth prog := by
    obtain ⟨c, hc⟩ := countColumns_nonempty t
    apply sourceHeight_le_depth l prog (.count t c) 2
    unfold sources
    change Source.count t c ∈ (List.finRange 6).flatMap (fun t ↦ (countColumns t).map (Source.count t))
    exact List.mem_flatMap.mpr ⟨t, List.mem_finRange _, List.mem_map.mpr ⟨c, hc, rfl⟩⟩
  have fold (xs : List ℕ) (a : ℕ) (ha : a ≤ l.busDepth prog)
      (hs : ∀ x ∈ xs, x ≤ l.busDepth prog) : xs.foldl max a ≤ l.busDepth prog := by
    induction xs generalizing a with
    | nil => exact ha
    | cons b xs ih =>
      exact ih (max a b) (max_le ha (hs b List.mem_cons_self))
        (fun x hx ↦ hs x (List.mem_cons_of_mem _ hx))
  unfold Layout.maxHeight
  apply fold _ 0 (Nat.zero_le _)
  intro h hh
  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hh
  exact each t

/-- Every source entry occurs inside the concatenated source stack. -/
theorem stackLeaves_contains {prog : Program} (l : Layout) (q : Stack prog)
    (α : Fin 4 → E) (β : E) (ss : List Source) (s : Source) (hs : s ∈ ss)
    (i : ℕ) (hi : i < 2 ^ s.height l prog) :
    ∃ j, j < (ss.map fun t ↦ 2 ^ t.height l prog).sum ∧
      stackLeaves l q α β ss j = sourceLeaf l q α β s i := by
  induction ss with
  | nil => exact (List.not_mem_nil hs).elim
  | cons t ts ih =>
    rcases List.mem_cons.mp hs with rfl | hs
    · refine ⟨i, ?_, ?_⟩
      · simpa only [List.map_cons, List.sum_cons] using hi.trans_le (Nat.le_add_right _ _)
      · simp only [stackLeaves, hi, ↓reduceIte]
    · obtain ⟨j, hj, heq⟩ := ih hs
      refine ⟨2 ^ t.height l prog + j, ?_, ?_⟩
      · simpa only [List.map_cons, List.sum_cons] using Nat.add_lt_add_left hj _
      · rw [stackLeaves, ite_eq_right (by omega), Nat.add_sub_cancel_left]
        exact heq
/-- A nonzero product root makes every source entry nonzero. -/
theorem sourceLeaf_nonzero {prog : Program} (l : Layout) (q : Stack prog)
    (α : Fin 4 → E) (β : E) (side : Fin 3)
    (hn : (∏ i : Fin (2 ^ l.busDepth prog), leaves l α β q side i.val) ≠ 0)
    (s : Source) (hs : s ∈ sources side) (i : ℕ) (hi : i < 2 ^ s.height l prog) :
    sourceLeaf l q α β s i ≠ 0 := by
  have hs' : s ∈ sortedSources l prog side := (List.mergeSort_perm _ _).mem_iff.mpr hs
  obtain ⟨j, hj, heq⟩ := stackLeaves_contains l q α β _ s hs' i hi
  have hsum : ((sortedSources l prog side).map fun t ↦ 2 ^ t.height l prog).sum =
      leafCount l prog side := (List.mergeSort_perm _ _).map _ |>.sum_eq
  rw [hsum] at hj
  have hn' := (Finset.prod_ne_zero_iff.mp hn) (⟨j, hj.trans_le (leafCount_le l prog side)⟩ :
    Fin (2 ^ l.busDepth prog)) (Finset.mem_univ _)
  exact heq ▸ hn'
/-- Executed read-count cells occur uncorrected in the count tree. -/
theorem executed_count_nonzero {prog : Program} (l : Layout) (q : Stack prog)
    (hf : q.Fits l) (α : Fin 4 → E) (β : E)
    (hn : (∏ i : Fin (2 ^ l.busDepth prog), leaves l α β q 2 i.val) ≠ 0)
    (t : Fin 6) (c : ℕ) (hc : c ∈ countColumns t)
    (row : Array K) (hrow : row ∈ q.execution.rows (tableOpcode t)) :
    row[c]?.getD 0 ≠ 0 := by
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hrow
  have hexec : i < l.executed t := by rw [← (hf.2.2.2 t).1]; exact hi
  have hbound : i < 2 ^ l.height t := by
    rw [← (hf.2.2.2 t).2.1, Stack.rows, List.length_append]
    omega
  have hs : Source.count t c ∈ sources 2 := by
    change Source.count t c ∈ (List.finRange 6).flatMap fun t ↦ (countColumns t).map (.count t)
    exact List.mem_flatMap.mpr ⟨t, List.mem_finRange t, List.mem_map.mpr ⟨c, hc, rfl⟩⟩
  have hcell := sourceLeaf_nonzero l q α β 2 hn (.count t c) hs i hbound
  have hp : (q.rows t)[i]?.getD #[] = row := by
    rw [Stack.rows, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
    exact hget
  simp only [sourceLeaf, form, not_le.mpr hexec, ↓reduceIte, add_zero, hp] at hcell
  intro hzero
  apply hcell
  rw [hzero]
  exact map_zero (algebraMap K E)
set_option maxRecDepth 4096 in
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000 in
/-- Each row's memory-read counters are exactly declared count columns. -/
theorem memory_counts_of_columns {prog : Program} (w : Witness prog) (t : Fin 6)
    (row : Array K) (hc : ∀ c ∈ countColumns t, row[c]?.getD 0 ≠ 0) :
    ∀ m ∈ w.rowMessages (tableOpcode t) row MemPull .pull, m.count ≠ 0 := by
  fin_cases t <;>
    first
    | change ∀ m ∈ w.rowMessages .xor row MemPull .pull, m.count ≠ 0
    | change ∀ m ∈ w.rowMessages .mulNative row MemPull .pull, m.count ≠ 0
    | change ∀ m ∈ w.rowMessages .setConstant row MemPull .pull, m.count ≠ 0
    | change ∀ m ∈ w.rowMessages .deref row MemPull .pull, m.count ≠ 0
    | change ∀ m ∈ w.rowMessages .jump row MemPull .pull, m.count ≠ 0
    | change ∀ m ∈ w.rowMessages .keccak row MemPull .pull, m.count ≠ 0
  all_goals
    simp only [Witness.rowMessages, operationMessages, opcodeOperations, operationsOf,
      xorTable, mulTable, setTable, derefTable, jumpTable, keccakTable,
      instructionStep, memRead, bytecodeRead, circuit_norm, List.filter_cons,
      List.filter_nil, List.map_cons, List.map_nil, interactionMessage_eval,
      StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
      and_true,
      or_imp, forall_and, forall_eq]
  all_goals
    simp only [Witness.environment, Environment.fromArray]
    repeat' constructor
  all_goals
    apply hc
    decide

set_option maxRecDepth 4096 in
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000 in
/-- Each row's bytecode-read counters are exactly declared count columns. -/
theorem bytecode_counts_of_columns {prog : Program} (w : Witness prog) (t : Fin 6)
    (row : Array K) (hc : ∀ c ∈ countColumns t, row[c]?.getD 0 ≠ 0) :
    ∀ m ∈ w.rowMessages (tableOpcode t) row BytecodePull .pull, m.count ≠ 0 := by
  fin_cases t <;>
    first
    | change ∀ m ∈ w.rowMessages .xor row BytecodePull .pull, m.count ≠ 0
    | change ∀ m ∈ w.rowMessages .mulNative row BytecodePull .pull, m.count ≠ 0
    | change ∀ m ∈ w.rowMessages .setConstant row BytecodePull .pull, m.count ≠ 0
    | change ∀ m ∈ w.rowMessages .deref row BytecodePull .pull, m.count ≠ 0
    | change ∀ m ∈ w.rowMessages .jump row BytecodePull .pull, m.count ≠ 0
    | change ∀ m ∈ w.rowMessages .keccak row BytecodePull .pull, m.count ≠ 0
  all_goals
    simp only [Witness.rowMessages, operationMessages, opcodeOperations, operationsOf,
      xorTable, mulTable, setTable, derefTable, jumpTable, keccakTable,
      instructionStep, memRead, bytecodeRead, circuit_norm, List.filter_cons,
      List.filter_nil, List.map_cons, List.map_nil, interactionMessage_eval,
      StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
      and_true,
      forall_eq]
  all_goals
    simp only [Witness.environment, Environment.fromArray]
  all_goals
    apply hc
    decide
/-- Every opcode has one table index in specification order. -/
theorem tableOpcode_surjective (op : Opcode) : ∃ t : Fin 6, tableOpcode t = op := by
  cases op with
  | xor => exact ⟨0, rfl⟩
  | mulNative => exact ⟨1, rfl⟩
  | setConstant => exact ⟨2, rfl⟩
  | deref => exact ⟨3, rfl⟩
  | jump => exact ⟨4, rfl⟩
  | keccak => exact ⟨5, rfl⟩
/-- A nonzero count root forces every executed read counter to be nonzero, irrespective of padding. -/
theorem countRoot_nonzero {prog : Program} (l : Layout) (q : Stack prog)
    (hf : q.Fits l) (α : Fin 4 → E) (β : E)
    (hn : (∏ i : Fin (2 ^ l.busDepth prog), leaves l α β q 2 i.val) ≠ 0) :
    q.execution.CountsNonzero := by
  constructor
  · intro m hm
    rw [q.execution.messages_eq_flatMap] at hm
    obtain ⟨op, _, rowmem⟩ := List.mem_flatMap.mp hm
    obtain ⟨row, hrow, hm⟩ := List.mem_flatMap.mp rowmem
    obtain ⟨t, rfl⟩ := tableOpcode_surjective op
    exact memory_counts_of_columns q.execution t row
      (fun c hc ↦ executed_count_nonzero l q hf α β hn t c hc row hrow) m hm
  · intro m hm
    rw [q.execution.messages_eq_flatMap] at hm
    obtain ⟨op, _, rowmem⟩ := List.mem_flatMap.mp hm
    obtain ⟨row, hrow, hm⟩ := List.mem_flatMap.mp rowmem
    obtain ⟨t, rfl⟩ := tableOpcode_surjective op
    exact bytecode_counts_of_columns q.execution t row
      (fun c hc ↦ executed_count_nonzero l q hf α β hn t c hc row hrow) m hm

/-- Source blocks are ordered by descending log-height. -/
theorem sortedSources_antitone (l : Layout) (prog : Program) (side : Fin 3) :
    Antitone fun b : Fin (sortedSources l prog side).length ↦ ((sortedSources l prog side)[b]).height l prog := by
  intro a b hab
  rcases eq_or_lt_of_le hab with h | h
  · rw [h]
  · have hp := List.pairwise_mergeSort (le := fun a b : Source ↦ decide (b.height l prog ≤ a.height l prog))
      (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at *; omega)
      (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (sources side)
    exact of_decide_eq_true (List.pairwise_iff_getElem.mp hp a.val b.val a.isLt b.isLt h)
/-- The aligned power-of-two source layout of one bus side. -/
@[reducible] def sourceBlocks (l : Layout) (prog : Program) (side : Fin 3) : Algebra.Blocks where
  n := (sortedSources l prog side).length
  size b := ((sortedSources l prog side)[b]).height l prog
  descending := sortedSources_antitone l prog side
/-- The block layout contains exactly the side's unpadded source leaves. -/
theorem sourceBlocks_total (l : Layout) (prog : Program) (side : Fin 3) :
    (sourceBlocks l prog side).total = leafCount l prog side := by
  rw [Algebra.Blocks.total_eq_sum]
  change (∑ b : Fin (sortedSources l prog side).length,
    2 ^ ((sortedSources l prog side)[b.val]).height l prog) = _
  rw [Fin.sum_univ_fun_getElem (sortedSources l prog side) (fun s ↦ 2 ^ s.height l prog), leafCount]
  exact ((List.mergeSort_perm _ _).map _).sum_eq
/-- Start of a source's block in a concatenated source list. -/
def sourceOffset (l : Layout) (prog : Program) (ss : List Source) (b : ℕ) : ℕ :=
  ((ss.take b).map fun s ↦ 2 ^ s.height l prog).sum
/-- A source block is read at its exact prefix offset. -/
theorem stackLeaves_block {prog : Program} (l : Layout) (q : Stack prog)
    (α : Fin 4 → E) (β : E) (ss : List Source) (b : Fin ss.length)
    (i : ℕ) (hi : i < 2 ^ (ss[b]).height l prog) :
    stackLeaves l q α β ss (sourceOffset l prog ss b.val + i) = sourceLeaf l q α β ss[b] i := by
  induction ss with
  | nil => exact Fin.elim0 b
  | cons s ss ih =>
    cases b using Fin.cases with
    | zero =>
      change i < 2 ^ s.height l prog at hi
      change stackLeaves l q α β (s :: ss) (sourceOffset l prog (s :: ss) 0 + i) = sourceLeaf l q α β s i
      simp only [sourceOffset, List.take_zero, List.map_nil, List.sum_nil,
        Nat.zero_add, stackLeaves, hi, ↓reduceIte]
    | succ b =>
      have ho : sourceOffset l prog (s :: ss) b.succ.val =
          2 ^ s.height l prog + sourceOffset l prog ss b.val := by
        simp only [sourceOffset, Fin.val_succ, List.take_succ_cons, List.map_cons, List.sum_cons]
      rw [ho, stackLeaves, ite_eq_right (by omega),
        show 2 ^ s.height l prog + sourceOffset l prog ss b.val + i - 2 ^ s.height l prog =
          sourceOffset l prog ss b.val + i by omega]
      exact ih b hi
/-- Source stacks use the public one-padding after their last block. -/
theorem stackLeaves_pad {prog : Program} (l : Layout) (q : Stack prog)
    (α : Fin 4 → E) (β : E) (ss : List Source) (i : ℕ)
    (hi : (ss.map fun s ↦ 2 ^ s.height l prog).sum ≤ i) : stackLeaves l q α β ss i = 1 := by
  induction ss generalizing i with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, List.sum_cons] at hi
    rw [stackLeaves, ite_eq_right (by omega)]
    exact ih _ (by omega)
/-- Prefix offsets agree with the aligned layout's offsets. -/
theorem sourceBlocks_offset (l : Layout) (prog : Program) (side : Fin 3)
    (b : Fin (sourceBlocks l prog side).n) :
    (sourceBlocks l prog side).offset b = sourceOffset l prog (sortedSources l prog side) b.val := by
  have h (k : ℕ) (hk : k ≤ (sortedSources l prog side).length) :
      (sourceBlocks l prog side).offsetNat k = sourceOffset l prog (sortedSources l prog side) k := by
    induction k with
    | zero => simp only [Algebra.Blocks.offsetNat, Finset.range_zero, Finset.sum_empty,
        sourceOffset, List.take_zero, List.map_nil, List.sum_nil]
    | succ k ih =>
      have hlt : k < (sortedSources l prog side).length := by omega
      rw [Algebra.Blocks.offsetNat_succ _ k hlt, ih (by omega)]
      simp only [sourceOffset, List.take_succ_eq_append_getElem hlt, List.map_append,
        List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      rfl
  exact h b.val (Nat.le_of_lt b.isLt)
/-- The recursive source stack is the aligned block stack with one-padding. -/
theorem sourceBlocks_stack {prog : Program} (l : Layout) (q : Stack prog)
    (α : Fin 4 → E) (β : E) (side : Fin 3) (i : Fin (2 ^ l.busDepth prog)) :
    ((sourceBlocks l prog side).stackAt (fun b ↦ Vector.ofFn (fun j ↦
      sourceLeaf l q α β (sortedSources l prog side)[b] j.val)) (l.busDepth prog) 1)[i] =
      leaves l α β q side i.val := by
  let B := sourceBlocks l prog side
  let T : B.Tables E := fun b ↦ Vector.ofFn (fun j ↦ sourceLeaf l q α β (sortedSources l prog side)[b] j.val)
  change (B.stackAt T (l.busDepth prog) 1)[i.val] = _
  have htotal : B.total = ((sortedSources l prog side).map fun s ↦ 2 ^ s.height l prog).sum := by
    rw [Algebra.Blocks.total_eq_sum]
    exact Fin.sum_univ_fun_getElem (sortedSources l prog side) (fun s ↦ 2 ^ s.height l prog)
  by_cases hi : B.total ≤ i.val
  · rw [Algebra.Blocks.stackAt_getElem_of_total_le _ _ _ i.isLt hi]
    apply Eq.symm
    apply stackLeaves_pad
    rw [← htotal]
    exact hi
  · obtain ⟨b, hb⟩ := B.exists_inWindow (Nat.lt_of_not_ge hi)
    rw [Algebra.Blocks.stackAt_getElem_of_inWindow _ _ _ i.isLt hb, Vector.getElem_ofFn]
    have hlt : i.val - B.offset b < 2 ^ B.size b := by obtain ⟨h1, h2⟩ := hb; omega
    have h := stackLeaves_block l q α β (sortedSources l prog side) b (i.val - B.offset b) hlt
    rw [← sourceBlocks_offset, Nat.add_sub_of_le hb.1] at h
    exact h.symm
/-- Enumerating source blocks recovers the recursive selector-weighted sum. -/
theorem sumBlocks_eq_sum (prog : Program) (l : Layout) (z : List E) (value : Source → E)
    (ss : List Source) (offset : ℕ) :
    sumBlocks prog l z value ss offset = ∑ b : Fin ss.length,
      selectorWeight (l.busDepth prog) ((ss[b]).height l prog)
        (offset + sourceOffset l prog ss b.val) z * value ss[b] := by
  induction ss generalizing offset with
  | nil => simp only [sumBlocks, List.length_nil, Fin.sum_univ_zero]
  | cons s ss ih =>
    simp only [List.length_cons]
    rw [sumBlocks, ih, Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_succ,
      sourceOffset, List.take_zero, List.take_succ_cons, List.map_cons, List.map_nil,
      List.sum_nil, List.sum_cons, Nat.add_zero]
    apply congrArg (fun x : E ↦ selectorWeight (l.busDepth prog) (s.height l prog) offset z * value s + x)
    apply Finset.sum_congr rfl
    intro b _
    rw [Nat.add_assoc]
/-- The aligned block selector is the public high-coordinate product. -/
theorem sourceBlocks_selector (l : Layout) (prog : Program) (side : Fin 3)
    (b : Fin (sourceBlocks l prog side).n) (z : Vector E (l.busDepth prog)) :
    (sourceBlocks l prog side).selectorWeight (by rw [sourceBlocks_total]; exact leafCount_le l prog side) b z =
      selectorWeight (l.busDepth prog) (((sortedSources l prog side)[b]).height l prog)
        (sourceOffset l prog (sortedSources l prog side) b.val) z.toList := by
  rw [Algebra.Blocks.selectorWeight]
  simp only [Fin.getElem_fin]
  rw [Algebra.lagrangeBasis_getElem_nat]
  unfold selectorWeight
  apply Finset.prod_congr rfl
  intro k _
  simp only [Algebra.Blocks.highPoint, Algebra.highVec, Vector.getElem_ofFn, Vector.getElem_cast,
    Fin.getElem_fin, Algebra.Blocks.selector_val, sourceBlocks_offset]
  rw [List.getD_eq_getElem z.toList 0 (by have := k.isLt; have := z.size_toArray; simp only [Vector.length_toList]; omega), Vector.getElem_toList]
  dsimp only [eqFactor, bit]
  split <;> simp only [sub_zero, sub_self, mul_one, mul_zero, zero_add, add_zero]
/-- Low block coordinates are the corresponding list prefix. -/
theorem sourceBlocks_lowPoint (l : Layout) (prog : Program) (side : Fin 3)
    (b : Fin (sourceBlocks l prog side).n) (z : Vector E (l.busDepth prog)) :
    ((sourceBlocks l prog side).lowPoint (by rw [sourceBlocks_total]; exact leafCount_le l prog side) b z).toList =
      z.toList.take (((sortedSources l prog side)[b]).height l prog) := by
  apply List.ext_getElem
  · simp only [Vector.length_toList, List.length_take]
    exact (Nat.min_eq_left ((sourceBlocks l prog side).size_le (by rw [sourceBlocks_total]; exact leafCount_le l prog side) b)).symm
  · intro i hi hj
    simp only [Algebra.Blocks.lowPoint, Algebra.lowVec, Vector.getElem_toList,
      Vector.getElem_ofFn, Vector.getElem_cast, List.getElem_take]
/-- Aligned source blocks decompose the ambient leaf extension. -/
theorem leaves_blocks {prog : Program} (l : Layout) (q : Stack prog)
    (α : Fin 4 → E) (β : E) (side : Fin 3) (z : Vector E (l.busDepth prog)) :
    mle (l.busDepth prog) (leaves l α β q side) z.toList =
      sumBlocks prog l z.toList (fun s ↦ mle (s.height l prog)
        (sourceLeaf l q α β s) (z.toList.take (s.height l prog))) (sortedSources l prog side) 0 +
      (1 - sumBlocks prog l z.toList (fun _ ↦ 1) (sortedSources l prog side) 0) := by
  let B := sourceBlocks l prog side
  let T : B.Tables E := fun b ↦ Vector.ofFn fun j ↦ sourceLeaf l q α β (sortedSources l prog side)[b] j.val
  have hT : Vector.ofFn (fun i : Fin (2 ^ l.busDepth prog) ↦ leaves l α β q side i.val) =
      B.stackAt T (l.busDepth prog) 1 := by
    apply Vector.ext
    intro i hi
    simpa only [B, T, Vector.getElem_ofFn, Fin.getElem_fin] using (sourceBlocks_stack l q α β side ⟨i, hi⟩).symm
  rw [mle_toList, hT, Algebra.Blocks.stack_eval_ambient _ _ (by rw [sourceBlocks_total]; exact leafCount_le l prog side)]
  simp only [one_mul, sumBlocks_eq_sum, Nat.zero_add, mul_one]
  apply congrArg₂ (fun x y : E ↦ x + (1 - y))
  · apply Finset.sum_congr rfl
    intro b _
    rw [sourceBlocks_selector]
    apply congrArg (fun x : E ↦ selectorWeight (l.busDepth prog) (((sortedSources l prog side)[b]).height l prog)
      (sourceOffset l prog (sortedSources l prog side) b.val) z.toList * x)
    rw [← mle_toList, sourceBlocks_lowPoint]
  · exact Finset.sum_congr rfl fun b _ ↦ sourceBlocks_selector l prog side b z

/-- The index-column formula is multilinear in its coordinates. -/
theorem indexColumn_mle (n : ℕ) (z : List E) :
    mle n (fun i ↦ indexColumn n (List.ofFn fun k : Fin n ↦ bit i k.val)) z = indexColumn n z := by
  have h (i : ℕ) : indexColumn n (List.ofFn fun k : Fin n ↦ bit i k.val) =
      ∏ k : Fin n, (1 * (1 - bit i k.val) + ofK (gpow (2 ^ k.val)) * bit i k.val) := by
    unfold indexColumn
    apply Finset.prod_congr rfl
    intro k _
    rw [List.getD_eq_getElem _ 0 (by simpa only [List.length_ofFn] using k.isLt), List.getElem_ofFn]
    ring
  simp_rw [h]
  rw [mle_affine_product]
  unfold indexColumn
  apply Finset.prod_congr rfl
  intro k _
  ring
/-- Fingerprinting commutes with multilinear extension of its tuple coordinates. -/
theorem mle_fingerprint (n : ℕ) (α : Fin 4 → E) (v : ℕ → Fin 16 → E) (z : List E) :
    mle n (fun j ↦ fingerprintE α (v j)) z = fingerprintE α (fun i ↦ mle n (fun j ↦ v j i) z) := by
  unfold fingerprintE
  rw [mle_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [mul_comm (v _ i)]
  rw [mle_smul, mul_comm]
/-- Prefixes preserve every coordinate used by an extension. -/
theorem mle_take_of_le (n h : ℕ) (f : ℕ → E) (z : List E) (hn : n ≤ h) :
    mle n f (z.take h) = mle n f z := by
  apply mle_congr
  intro k hk
  simp only [List.getD, List.getElem?_take_of_lt (hk.trans_le hn)]
/-- State source leaves are constant. -/
theorem stateLeaf_constant {prog : Program} (l : Layout) (q : Stack prog)
    (α : Fin 4 → E) (β : E) (push : Bool) :
    sourceLeaf l q α β (.state push) = fun _ ↦
      boundaryLeaf prog l α β (fun _ ↦ 0) (.state push) [] := by
  funext i
  rfl
set_option maxHeartbeats 400000 in
/-- Boundary source extensions retain their affine tuple formulas. -/
theorem sourceLeaf_boundary_mle {prog : Program} (l : Layout) (q : Stack prog)
    (α : Fin 4 → E) (β : E) (s : Source) (z : List E)
    (hs : match s with | .table _ _ | .count _ _ => False | _ => True) :
    mle (s.height l prog) (sourceLeaf l q α β s) z =
      boundaryLeaf prog l α β (boundaryValue q l z) s z := by
  cases s with
  | table _ _ | count _ _ => exact hs.elim
  | state push =>
    rw [stateLeaf_constant, mle_const]
    rfl
  | memory push =>
    have he : sourceLeaf l q α β (.memory push) = fun i ↦
        boundaryLeaf prog l α β (boundaryValue q l (List.ofFn fun k : Fin l.memoryLog ↦ bit i k.val))
          (.memory push) (List.ofFn fun k : Fin l.memoryLog ↦ bit i k.val) := by
      funext i
      rfl
    rw [he]
    simp only [boundaryLeaf]
    rw [mle_sub, mle_const, mle_fingerprint]
    apply congrArg (fun x : E ↦ β - x)
    unfold fingerprintE
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (fun x : E ↦ x * ∏ k : Fin 4, eqFactor (α k) (bit i.val k.val))
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte, mle_const]
    by_cases h1 : i.val = 1
    · simp only [h1, show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte]
      exact indexColumn_mle _ z
    by_cases h2 : i.val = 2
    · simp only [h2, show ¬ (2 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 1 by decide, ↓reduceIte]
      cases push with
      | true => exact mle_const _ 1 z
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, boundaryValue]
        exact mle_idempotent _ _ z
    by_cases hmem : 3 ≤ i.val ∧ i.val < 6
    · simp only [h0, h1, h2, hmem, and_self, ↓reduceIte, ↓reduceDIte, boundaryValue]
      exact mle_idempotent _ _ z
    · simp only [h0, h1, h2, hmem, ↓reduceIte, ↓reduceDIte, mle_const]
  | bytecode push =>
    have he : sourceLeaf l q α β (.bytecode push) = fun i ↦
        boundaryLeaf prog l α β (boundaryValue q l (List.ofFn fun k : Fin prog.logSize ↦ bit i k.val))
          (.bytecode push) (List.ofFn fun k : Fin prog.logSize ↦ bit i k.val) := by
      funext i
      rfl
    rw [he]
    simp only [boundaryLeaf]
    rw [mle_sub, mle_const, mle_fingerprint]
    apply congrArg (fun x : E ↦ β - x)
    unfold fingerprintE
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (fun x : E ↦ x * ∏ k : Fin 4, eqFactor (α k) (bit i.val k.val))
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte, mle_const]
    by_cases h1 : i.val = 1
    · simp only [h1, show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte]
      exact indexColumn_mle _ z
    by_cases h2 : i.val = 2
    · simp only [h2, show ¬ (2 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 1 by decide, ↓reduceIte]
      cases push with
      | true => exact mle_const _ 1 z
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, boundaryValue]
        exact mle_idempotent _ _ z
    by_cases hcode : 3 ≤ i.val ∧ i.val < 14
    · simp only [h0, h1, h2, hcode, and_self, ↓reduceIte, ↓reduceDIte]
      exact mle_idempotent _ _ z
    · simp only [h0, h1, h2, hcode, ↓reduceIte, ↓reduceDIte, mle_const]
/-- The source extension separates its table-owned and public contributions. -/
theorem sourceLeaf_mle {prog : Program} (l : Layout) (q : Stack prog)
    (α : Fin 4 → E) (β : E) (s : Source) (z : List E) :
    mle (s.height l prog) (sourceLeaf l q α β s) z =
      boundaryLeaf prog l α β (boundaryValue q l z) s z + paddingCorrection l α β s z +
      match s with
      | .table t _ | .count t _ => mle (l.height t)
          (fun i ↦ form α β s (fun c ↦ ofK (((q.rows t)[i]?.getD #[])[c]?.getD 0))) z
      | _ => 0 := by
  cases s with
  | state push | memory push | bytecode push =>
    rw [sourceLeaf_boundary_mle l q α β _ z (by trivial)]
    simp only [paddingCorrection, add_zero]
  | table t f | count t c =>
    unfold sourceLeaf
    dsimp only [Source.height, boundaryLeaf, paddingCorrection]
    rw [mle_add]
    have h (v : E) (i : ℕ) : (if l.executed t ≤ i then v else 0) =
        v * (if l.executed t ≤ i then 1 else 0) := by
      split_ifs <;> simp only [mul_one, mul_zero]
    have linear (v : E) :
        (fun i ↦ if l.executed t ≤ i then v else 0) =
          fun i ↦ v * (if l.executed t ≤ i then 1 else 0) := funext (h v)
    rw [linear, mle_smul, zero_add, add_comm]
/-- A boundary form uses only the prefix for its own source block. -/
theorem boundaryLeaf_take {prog : Program} (l : Layout) (q : Stack prog)
    (α : Fin 4 → E) (β : E) (s : Source) (z : List E) :
    boundaryLeaf prog l α β (boundaryValue q l (z.take (s.height l prog))) s (z.take (s.height l prog)) =
      boundaryLeaf prog l α β (boundaryValue q l z) s (z.take (s.height l prog)) := by
  cases s with
  | table _ _ | count _ _ | state _ => simp only [boundaryLeaf]
  | memory push =>
    unfold boundaryLeaf
    apply congrArg (fun x : Fin 16 → E ↦ β - fingerprintE α x)
    funext i
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte]
    by_cases h1 : i.val = 1
    · simp only [h1, show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte]
    by_cases h2 : i.val = 2
    · simp only [h2, show ¬ (2 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 1 by decide, ↓reduceIte]
      cases push with
      | true => simp only [↓reduceIte]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, boundaryValue, Source.height]
        exact mle_take_of_le _ _ _ z (le_refl _)
    by_cases hm : 3 ≤ i.val ∧ i.val < 6
    · simp only [h0, h1, h2, hm, and_self, ↓reduceIte, ↓reduceDIte, boundaryValue, Source.height]
      exact mle_take_of_le _ _ _ z (le_refl _)
    · simp only [h0, h1, h2, hm, ↓reduceIte, ↓reduceDIte]
  | bytecode push =>
    unfold boundaryLeaf
    apply congrArg (fun x : Fin 16 → E ↦ β - fingerprintE α x)
    funext i
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte]
    by_cases h1 : i.val = 1
    · simp only [h1, show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte]
    by_cases h2 : i.val = 2
    · simp only [h2, show ¬ (2 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 1 by decide, ↓reduceIte]
      cases push with
      | true => simp only [↓reduceIte]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, boundaryValue, Source.height]
        exact mle_take_of_le _ _ _ z (le_refl _)
    by_cases hm : 3 ≤ i.val ∧ i.val < 14
    · simp only [h0, h1, h2, hm, and_self, ↓reduceIte, ↓reduceDIte, Source.height]
    · simp only [h0, h1, h2, hm, ↓reduceIte, ↓reduceDIte]
/-- Source-block sums preserve addition. -/
theorem sumBlocks_add (prog : Program) (l : Layout) (z : List E) (f g : Source → E)
    (ss : List Source) (offset : ℕ) :
    sumBlocks prog l z (fun s ↦ f s + g s) ss offset =
      sumBlocks prog l z f ss offset + sumBlocks prog l z g ss offset := by
  induction ss generalizing offset with
  | nil => simp only [sumBlocks, add_zero]
  | cons s ss ih => rw [sumBlocks, sumBlocks, sumBlocks, ih]; ring
/-- Finite table sums commute with the source-block sum. -/
theorem sumBlocks_sum {ι : Type} (prog : Program) (l : Layout) (z : List E)
    (is : Finset ι) (f : ι → Source → E) (ss : List Source) (offset : ℕ) :
    sumBlocks prog l z (fun s ↦ ∑ i ∈ is, f i s) ss offset =
      ∑ i ∈ is, sumBlocks prog l z (f i) ss offset := by
  induction ss generalizing offset with
  | nil => simp only [sumBlocks, Finset.sum_const_zero]
  | cons s ss ih =>
    simp only [sumBlocks, ih, Finset.mul_sum, Finset.sum_add_distrib]
/-- A source-block sum commutes with extending row-local values. -/
theorem mle_sumBlocks (prog : Program) (l : Layout) (z w : List E) (n : ℕ)
    (f : ℕ → Source → E) (ss : List Source) (offset : ℕ) :
    mle n (fun i ↦ sumBlocks prog l z (f i) ss offset) w =
      sumBlocks prog l z (fun s ↦ mle n (fun i ↦ f i s) w) ss offset := by
  induction ss generalizing offset with
  | nil => simp only [sumBlocks, mle_const]
  | cons s ss ih =>
    simp only [sumBlocks]
    rw [mle_add, mle_smul, ih]
/-- The extension of a table form is its selector-weighted block contribution. -/
theorem tableForm_mle {prog : Program} (l : Layout) (q : Stack prog)
    (α : Fin 4 → E) (β : E) (z : List E) (side : Fin 3) (t : Fin 6) :
    mle (l.height t) (fun i ↦ tableForm prog l α β z side t
      (fun c ↦ ofK (((q.rows t)[i]?.getD #[])[c]?.getD 0))) (z.take (l.height t)) =
      sumBlocks prog l z (fun s ↦ match s with
        | .table j _ | .count j _ => if j = t then mle (l.height j)
            (fun i ↦ form α β s (fun c ↦ ofK (((q.rows j)[i]?.getD #[])[c]?.getD 0))) (z.take (l.height j)) else 0
        | _ => 0) (sortedSources l prog side) 0 := by
  unfold tableForm
  rw [mle_sumBlocks]
  apply congrArg (fun v : Source → E ↦ sumBlocks prog l z v (sortedSources l prog side) 0)
  funext s
  cases s with
  | state _ | memory _ | bytecode _ => exact mle_const _ 0 _
  | table j f | count j c =>
    by_cases h : j = t
    · subst j; simp only [↓reduceIte]
    · simp only [h, ↓reduceIte, mle_const]

set_option backward.isDefEq.respectTransparency false in
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000 in
/-- The boundary values and public corrections give exactly the three table debts. -/
theorem leaf_decomposition {prog : Program} (l : Layout) (q : Stack prog)
    (_hf : q.Fits l) (α : Fin 4 → E) (β : E) (ζ : List E)
    (hz : ζ.length = l.busDepth prog) (side : Fin 3) :
    mle (l.busDepth prog) (leaves l α β q side) ζ =
      publicPart prog l α β ζ (boundaryValue q l ζ) side +
        ∑ t : Fin 6, mle (l.height t) (fun i ↦ tableForm prog l α β ζ side t
          (fun c ↦ ofK (((q.rows t)[i]?.getD #[])[c]?.getD 0))) (ζ.take (l.height t)) := by
  let z : Vector E (l.busDepth prog) := ⟨ζ.toArray, by simpa only [List.size_toArray] using hz⟩
  have hzlist : z.toList = ζ := by simp only [z, Vector.toList_mk]
  have ambient := leaves_blocks l q α β side z
  rw [hzlist] at ambient
  rw [ambient]
  simp_rw [sourceLeaf_mle, boundaryLeaf_take]
  rw [sumBlocks_add]
  simp_rw [tableForm_mle]
  rw [← sumBlocks_sum]
  have h : (fun s : Source ↦ match s with
      | .table t _ | .count t _ => mle (l.height t)
          (fun i ↦ form α β s (fun c ↦ ofK (((q.rows t)[i]?.getD #[])[c]?.getD 0))) (ζ.take (s.height l prog))
      | _ => 0) = fun s ↦ ∑ t : Fin 6, match s with
        | .table j _ | .count j _ => if j = t then mle (l.height j)
            (fun i ↦ form α β s (fun c ↦ ofK (((q.rows j)[i]?.getD #[])[c]?.getD 0))) (ζ.take (l.height j)) else 0
        | _ => 0 := by
    funext s
    cases s with
    | state _ | memory _ | bytecode _ => simp only [Finset.sum_const_zero]
    | table j f | count j c => simp [Source.height]
  have hb := congrArg (fun v : Source → E ↦ sumBlocks prog l ζ v (sortedSources l prog side) 0) h
  unfold publicPart
  exact (congrArg (fun x : E ↦
    sumBlocks prog l ζ (fun s ↦ boundaryLeaf prog l α β (boundaryValue q l ζ) s
      (ζ.take (s.height l prog)) + paddingCorrection l α β s (ζ.take (s.height l prog)))
      (sortedSources l prog side) 0 + x +
      (1 - sumBlocks prog l ζ (fun _ ↦ 1) (sortedSources l prog side) 0)) hb).trans
        (add_right_comm _ _ _)


/-- Read a typed message from its domain-separated tuple. -/
def decodeTuple (M : TypeMap) [ProvableType M] (hsize : size M < 16) (v : Vector K 16) : M K :=
  fromElements (Vector.ofFn fun i : Fin (size M) ↦ v[i.val + 1]'(by omega))
/-- Typed tuple decoding recovers the message. -/
theorem decodeTuple_busTuple (M : TypeMap) [ProvableType M] (hsize : size M < 16)
    (c : RawChannel K) (x : M K) :
    decodeTuple M hsize (busTuple c (toElements x).toList) = x := by
  unfold decodeTuple
  refine (congrArg (fun v : Vector K (size M) ↦ fromElements v) ?_).trans
    (ProvableType.fromElements_toElements x)
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn, busTuple_getElem]
  simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel]
  rw [List.getD_eq_getElem _ _ (by simpa only [Vector.length_toList] using hi),
    Vector.getElem_toList]
/-- Different channel indices have different separators. -/
theorem separator_ne (i j : Fin 3) (h : i ≠ j) : gpow i.val ≠ gpow j.val := by
  intro heq
  apply h
  apply Fin.ext
  exact gpow_injOn (by have := i.isLt; change i.val < 2 ^ 64 - 1; omega)
    (by have := j.isLt; change j.val < 2 ^ 64 - 1; omega) heq
/-- Recover state messages from domain-separated bus tuples. -/
def decodeState (v : Vector K 16) : Option (Regs K) :=
  if v[0] = gpow 0 then some (decodeTuple Regs (by decide) v) else none
/-- Recover memory messages from domain-separated bus tuples. -/
def decodeMemory (v : Vector K 16) : Option (MemMsg K) :=
  if v[0] = gpow 1 then some (decodeTuple MemMsg (by decide) v) else none
/-- Recover bytecode messages from domain-separated bus tuples. -/
def decodeBytecode (v : Vector K 16) : Option (BytecodeMsg K) :=
  if v[0] = gpow 2 then some (decodeTuple BytecodeMsg (by decide) v) else none

/-- Natural-multiplicity tuple balance is exactly typed state, memory, and bytecode balance. -/
theorem tuple_balance_iff {prog : Program} (q : Stack prog) :
    let encodeState := fun r : Regs K ↦ busTuple StatePull.toRaw [r.pc, r.fp]
    let encodeMem := fun m : MemMsg K ↦ busTuple MemPull.toRaw ([m.addr, m.count] ++ m.v.toList)
    let encodeCode := fun b : BytecodeMsg K ↦ busTuple BytecodePull.toRaw ([b.pc, b.count, b.opcode] ++ b.op.toList)
    ((q.execution.bus.state.pushes.map encodeState ++ q.execution.bus.memory.pushes.map encodeMem ++
      q.execution.bus.bytecode.pushes.map encodeCode).Perm
      (q.execution.bus.state.pulls.map encodeState ++ q.execution.bus.memory.pulls.map encodeMem ++
        q.execution.bus.bytecode.pulls.map encodeCode)) ↔ q.execution.bus.Balanced := by
  classical
  dsimp only
  let es := fun r : Regs K ↦ busTuple StatePull.toRaw (toElements r).toList
  let em := fun m : MemMsg K ↦ busTuple MemPull.toRaw (toElements m).toList
  let eb := fun b : BytecodeMsg K ↦ busTuple BytecodePull.toRaw (toElements b).toList
  simp_rw [← regs_toElements, ← memMsg_toElements, ← bytecodeMsg_toElements]
  change ((q.execution.bus.state.pushes.map es ++ q.execution.bus.memory.pushes.map em ++
    q.execution.bus.bytecode.pushes.map eb).Perm
    (q.execution.bus.state.pulls.map es ++ q.execution.bus.memory.pulls.map em ++
    q.execution.bus.bytecode.pulls.map eb)) ↔ _
  have hs : channelSep StatePull.toRaw = gpow 0 := rfl
  have hm : channelSep MemPull.toRaw = gpow 1 := rfl
  have hb : channelSep BytecodePull.toRaw = gpow 2 := rfl
  have ss (r : Regs K) : decodeState (es r) = some r := by
    simp only [decodeState, es, busTuple_getElem, ↓reduceIte, hs,
      decodeTuple_busTuple]
  have sm (r : MemMsg K) : decodeState (em r) = none := by
    have hd : gpow 1 ≠ gpow 0 := separator_ne 1 0 (by decide)
    simp only [decodeState, em, busTuple_getElem, ↓reduceIte, hm,
      hd, ↓reduceIte]
  have sb (r : BytecodeMsg K) : decodeState (eb r) = none := by
    have hd : gpow 2 ≠ gpow 0 := separator_ne 2 0 (by decide)
    simp only [decodeState, eb, busTuple_getElem, ↓reduceIte, hb,
      hd, ↓reduceIte]
  have ms (r : Regs K) : decodeMemory (es r) = none := by
    have hd : gpow 0 ≠ gpow 1 := separator_ne 0 1 (by decide)
    simp only [decodeMemory, es, busTuple_getElem, ↓reduceIte, hs,
      hd, ↓reduceIte]
  have mm (r : MemMsg K) : decodeMemory (em r) = some r := by
    simp only [decodeMemory, em, busTuple_getElem, ↓reduceIte, hm,
      decodeTuple_busTuple]
  have mb (r : BytecodeMsg K) : decodeMemory (eb r) = none := by
    have hd : gpow 2 ≠ gpow 1 := separator_ne 2 1 (by decide)
    simp only [decodeMemory, eb, busTuple_getElem, ↓reduceIte, hb,
      hd, ↓reduceIte]
  have bs (r : Regs K) : decodeBytecode (es r) = none := by
    have hd : gpow 0 ≠ gpow 2 := separator_ne 0 2 (by decide)
    simp only [decodeBytecode, es, busTuple_getElem, ↓reduceIte, hs,
      hd, ↓reduceIte]
  have bm (r : MemMsg K) : decodeBytecode (em r) = none := by
    have hd : gpow 1 ≠ gpow 2 := separator_ne 1 2 (by decide)
    simp only [decodeBytecode, em, busTuple_getElem, ↓reduceIte, hm,
      hd, ↓reduceIte]
  have bb (r : BytecodeMsg K) : decodeBytecode (eb r) = some r := by
    simp only [decodeBytecode, eb, busTuple_getElem, ↓reduceIte, hb,
      decodeTuple_busTuple]
  constructor
  · intro h
    change q.execution.bus.state.pushes.Perm q.execution.bus.state.pulls ∧
      q.execution.bus.memory.pushes.Perm q.execution.bus.memory.pulls ∧
      q.execution.bus.bytecode.pushes.Perm q.execution.bus.bytecode.pulls
    refine ⟨?_, ?_, ?_⟩
    · have hs := h.filterMap decodeState
      simpa only [List.filterMap_append, List.filterMap_map, Function.comp_def,
        ss, sm, sb, List.filterMap_some, List.filterMap_none, List.append_nil] using hs
    · have hs := h.filterMap decodeMemory
      simpa only [List.filterMap_append, List.filterMap_map, Function.comp_def,
        ms, mm, mb, List.filterMap_some, List.filterMap_none, List.nil_append, List.append_nil] using hs
    · have hs := h.filterMap decodeBytecode
      simpa only [List.filterMap_append, List.filterMap_map, Function.comp_def,
        bs, bm, bb, List.filterMap_some, List.filterMap_none, List.nil_append] using hs
  · rintro ⟨hs, hm, hb⟩
    exact ((hs.map es).append (hm.map em)).append (hb.map eb)

/-- The K-valued tuple evaluated by a row-local flush. -/
def rawTuple {prog : Program} (q : Stack prog) (t : Fin 6) (f : AbstractInteraction K) (row : Array K) : Vector K 16 :=
  busTuple f.channel (f.eval (q.execution.environment (tableOpcode t) row)).msg.toList
/-- The formal row tuple evaluates coordinatewise to the embedded K-valued tuple. -/
theorem flushTuple_rawTuple {prog : Program} (q : Stack prog) (t : Fin 6)
    (f : AbstractInteraction K) (row : Array K) :
    flushTuple t f (fun c ↦ ofK (row[c]?.getD 0)) = fun i ↦ ofK (rawTuple q t f row)[i] := by
  funext i
  simp only [rawTuple, Fin.getElem_fin]
  rw [busTuple_getElem]
  unfold flushTuple
  split_ifs with h
  · rfl
  · rw [rowPolynomial_eval q t row]
    congr 1
    change (q.execution.environment (tableOpcode t) row) (f.msg.toList.getD (i.val - 1) (.const 0)) =
      ((f.msg.map (q.execution.environment (tableOpcode t) row)).toList).getD (i.val - 1) 0
    rw [Vector.toList_map]
    exact (List.getD_map f.msg.toList (Expression.const 0) (q.execution.environment (tableOpcode t) row)).symm
/-- Fingerprinting extension coordinates agrees with the symbolic tuple polynomial. -/
theorem fingerprint_poly_eval (α : Fin 4 → E) (v : Fin 16 → E) :
    fingerprintE α v = MvPolynomial.eval α (Algebra.fingerprintPoly (Vector.ofFn v)) := by
  simp only [fingerprintE, Algebra.fingerprintPoly, map_sum, map_mul, map_prod,
    MvPolynomial.eval_C, MvPolynomial.eval_X, apply_ite, map_sub, map_one,
    Fin.getElem_fin, Vector.getElem_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (v i * ·)
  apply Finset.prod_congr rfl
  intro k _
  simp only [eqFactor, bit]
  split <;> simp
/-- The binary expansion below a power of two reconstructs its exponent. -/
theorem sum_binary_digits (n i : ℕ) (hi : i < 2 ^ n) :
    (∑ k : Fin n, if i.testBit k.val then 2 ^ k.val else 0) = i := by
  induction n generalizing i with
  | zero =>
    have : i = 0 := by simp only [pow_zero] at hi; omega
    subst i
    simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have hb (k : Fin n) :
        (if i.testBit k.succ.val then 2 ^ k.succ.val else 0) =
          2 * (if (i / 2).testBit k.val then 2 ^ k.val else 0) := by
      rw [Nat.testBit_div_two]
      simp only [Fin.val_succ, pow_succ]
      split <;> simp [Nat.mul_comm]
    simp_rw [hb]
    rw [← Finset.mul_sum, ih (i / 2) (by rw [pow_succ] at hi; omega)]
    simp only [Fin.val_zero, pow_zero, Nat.testBit_zero, decide_eq_true_eq]
    split_ifs <;> omega
/-- The public index multilinear evaluates to the row's g-power address on the cube. -/
theorem indexColumn_bits (n : ℕ) (i : Fin (2 ^ n)) :
    indexColumn n (List.ofFn fun k : Fin n ↦ bit i.val k.val) = ofK (gpow i.val) := by
  simp only [indexColumn]
  have h (k : Fin n) :
      ((1 - (List.ofFn fun k : Fin n ↦ bit i.val k.val).getD k.val 0) +
        (List.ofFn fun k : Fin n ↦ bit i.val k.val).getD k.val 0 * ofK (gpow (2 ^ k.val))) =
        ofK (g ^ (if i.val.testBit k.val then 2 ^ k.val else 0)) := by
    rw [List.getD_eq_getElem _ 0 (by simp), List.getElem_ofFn]
    simp only [bit]
    split <;> simp
  simp_rw [h]
  change (∏ x : Fin n, (algebraMap K E) (g ^ (if i.val.testBit x.val then 2 ^ x.val else 0))) = _
  rw [← map_prod, Finset.prod_pow_eq_pow_sum, sum_binary_digits n i.val i.isLt]
  rfl
/-- The tuple of an executed or boundary source entry, retaining natural multiplicity. -/
def sourceTuple {prog : Program} (q : Stack prog) (s : Source) (i : ℕ) : Vector K 16 :=
  match s with
  | .state push => let r := if push then Regs.initial else Regs.final prog
      busTuple StatePull.toRaw [r.pc, r.fp]
  | .memory push =>
      let j : Fin (2 ^ (imageOf q.execution.data).1) := ⟨i % _, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
      let v := (imageOf q.execution.data).2 j
      busTuple MemPull.toRaw [gpow i, if push then 1 else q.execution.memoryFinalize j, v.limb 0, v.limb 1, v.limb 2]
  | .bytecode push =>
      let j : Fin (2 ^ prog.logSize) := ⟨i % _, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
      busTuple BytecodePull.toRaw ([gpow i, if push then 1 else q.execution.bytecodeFinalize j] ++ (entry (prog.code j)).toList)
  | .table t f => rawTuple q t f ((q.rows t)[i]?.getD #[])
  | .count _ _ => Vector.replicate 16 0
/-- Executed table entries and all boundary entries emit a beta factor. -/
def executedEntry (l : Layout) : Source → ℕ → Bool
  | .table t _, i => decide (i < l.executed t)
  | .count _ _, _ => false
  | _, _ => true
/-- Tuple occurrences emitted by a source block, excluding commitment padding. -/
def sourceTuples {prog : Program} (l : Layout) (q : Stack prog) (s : Source) : List (Vector K 16) :=
  ((List.range (2 ^ s.height l prog)).filter (executedEntry l s)).map (sourceTuple q s)
/-- All emitted tuples on one bus side, with one occurrence per execution flush. -/
def emittedTuples {prog : Program} (l : Layout) (q : Stack prog) (side : Fin 3) : List (Vector K 16) :=
  (sources side).flatMap (sourceTuples l q)
/-- An uncorrected source value is the fingerprint factor of its fixed tuple. -/
theorem sourceLeaf_tuple {prog : Program} (l : Layout) (q : Stack prog)
    (α : Fin 4 → E) (β : E) (s : Source) (i : Fin (2 ^ s.height l prog))
    (hs : match s with | .count _ _ => False | _ => True) :
    sourceLeaf l q α β s i.val = β - fingerprint α (sourceTuple q s i.val) +
      match s with
      | .table t _ => if l.executed t ≤ i.val then 1 - form α β s (paddingRow t) else 0
      | _ => 0 := by
  cases s with
  | count _ _ => exact hs.elim
  | table t f =>
      simp only [sourceLeaf, form, fingerprint, sourceTuple]
      rw [flushTuple_rawTuple]
  | state push =>
      simp only [sourceLeaf, boundaryLeaf, sourceTuple, fingerprint, add_zero]
      congr 2
      funext j
      simp only [Fin.getElem_fin, busTuple_getElem]
      fin_cases j <;> cases push <;> simp [channelSep, StatePull, StatePush, Channel.toRaw, List.getD]
  | memory push =>
      dsimp only [Source.height] at *
      change Fin (2 ^ l.memoryLog) at i
      simp only [sourceLeaf, Source.height, boundaryLeaf, sourceTuple, fingerprint, add_zero]
      congr 2
      funext j
      simp only [Fin.getElem_fin, busTuple_getElem, boundaryValue]
      rw [indexColumn_bits l.memoryLog i]
      simp_rw [mle_bits l.memoryLog _ i]
      fin_cases j <;> cases push <;> simp [channelSep, MemPull, MemPush, StatePull, StatePush, Channel.toRaw, List.getD]
  | bytecode push =>
      dsimp only [Source.height] at *
      change Fin (2 ^ prog.logSize) at i
      simp only [sourceLeaf, Source.height, boundaryLeaf, sourceTuple, fingerprint, add_zero]
      congr 2
      funext j
      simp only [Fin.getElem_fin, busTuple_getElem, boundaryValue]
      rw [indexColumn_bits prog.logSize i]
      simp_rw [mle_bits prog.logSize _ i]
      fin_cases j <;> cases push <;> simp [channelSep, BytecodePull, BytecodePush, StatePull, StatePush, MemPull, MemPush, Channel.toRaw, List.getD] <;> rfl
/-- Symbolic alpha fingerprint of one embedded bus tuple. -/
noncomputable def tuplePolynomial (v : Vector K 16) : MvPolynomial (Fin 4) E :=
  Algebra.fingerprintPoly (n := 4) (v.map ofK)
/-- One table padding leaf, independent of beta. -/
noncomputable def paddingPolynomial {prog : Program} (q : Stack prog) (t : Fin 6)
    (f : AbstractInteraction K) (i : ℕ) : MvPolynomial (Fin 4) E :=
  1 - tuplePolynomial (sourceTuple q (.table t f) i) +
    Algebra.fingerprintPoly (n := 4) (Vector.ofFn (flushTuple t f (paddingRow t)))
/-- A padding leaf is nonzero since alpha zero selects its unchanged separator. -/
theorem paddingPolynomial_ne_zero {prog : Program} (q : Stack prog) (t : Fin 6)
    (f : AbstractInteraction K) (i : ℕ) : paddingPolynomial q t f i ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (fun _ : Fin 4 ↦ (0 : E))) h
  simp only [paddingPolynomial, map_add, map_sub, map_one, map_zero] at he
  have hv : (Algebra.boolVec (0 : Fin 16) : Vector E 4) = Vector.replicate 4 0 := by decide
  have ev (v : Vector E 16) : MvPolynomial.eval (fun _ : Fin 4 ↦ (0 : E))
      (Algebra.fingerprintPoly v) = v[0] := by
    have h := Algebra.eval_fingerprintPoly_boolVec (n := 4) v (0 : Fin 16)
    simpa only [hv, Fin.getElem_fin, Fin.val_zero, Vector.getElem_replicate] using h
  simp only [tuplePolynomial, ev, Vector.getElem_map, sourceTuple, rawTuple,
    Vector.getElem_ofFn, flushTuple, ↓reduceIte] at he
  change (1 : E) - ofK (channelSep f.channel) + ofK (channelSep f.channel) = 0 at he
  exact one_ne_zero (by linear_combination he)
/-- Padding fingerprint degree is at most four. -/
theorem paddingPolynomial_degree {prog : Program} (q : Stack prog) (t : Fin 6)
    (f : AbstractInteraction K) (i : ℕ) : (paddingPolynomial q t f i).totalDegree ≤ 4 := by
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le
    ((MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (Algebra.totalDegree_fingerprintPoly _)))
    (Algebra.totalDegree_fingerprintPoly _))
/-- Symbolic tuple evaluation agrees with the actual mixed-field fingerprint. -/
theorem tuplePolynomial_eval (α : Fin 4 → E) (v : Vector K 16) :
    MvPolynomial.eval α (tuplePolynomial v) = fingerprint α v := by
  have hv : v.map ofK = Vector.ofFn (fun i : Fin 16 ↦ ofK v[i]) := by ext i; simp
  rw [tuplePolynomial, hv, ← fingerprint_poly_eval]
  rfl
/-- Alpha-only padding factor, with the neutral value outside table blocks. -/
noncomputable def paddingAt {prog : Program} (q : Stack prog) : Source → ℕ → MvPolynomial (Fin 4) E
  | .table t f, i => paddingPolynomial q t f i
  | _, _ => 1
/-- Every alpha-only padding factor is nonzero. -/
theorem paddingAt_ne_zero {prog : Program} (q : Stack prog) (s : Source) (i : ℕ) :
    paddingAt q s i ≠ 0 := by
  cases s <;> first | exact paddingPolynomial_ne_zero _ _ _ _ | exact one_ne_zero
/-- Each alpha-only padding factor has total degree at most four. -/
theorem paddingAt_degree {prog : Program} (q : Stack prog) (s : Source) (i : ℕ) :
    (paddingAt q s i).totalDegree ≤ 4 := by
  cases s <;> first | exact paddingPolynomial_degree _ _ _ _ | simp [paddingAt]
/-- A symbolic executed beta factor or alpha-only padding leaf. -/
noncomputable def symbolicLeaf {prog : Program} (l : Layout) (q : Stack prog) (s : Source) (i : ℕ) :
    MvPolynomial (Option (Fin 4)) E :=
  if executedEntry l s i then Algebra.fingerprintFactorPoly ((sourceTuple q s i).map ofK)
  else MvPolynomial.rename some (paddingAt q s i)
/-- Symbolic leaves have joint alpha/beta degree at most four. -/
theorem symbolicLeaf_degree {prog : Program} (l : Layout) (q : Stack prog) (s : Source) (i : ℕ) :
    (symbolicLeaf l q s i).totalDegree ≤ 4 := by
  unfold symbolicLeaf
  split
  · exact Algebra.totalDegree_fingerprintFactorPoly _
  · exact (MvPolynomial.totalDegree_rename_le _ _).trans (paddingAt_degree _ _ _)
/-- Symbolic evaluation recovers a bus leaf, with arbitrary committed padding. -/
theorem symbolicLeaf_eval {prog : Program} (l : Layout) (q : Stack prog) (s : Source)
    (i : Fin (2 ^ s.height l prog)) (α : Fin 4 → E) (β : E)
    (hs : match s with | .count _ _ => False | _ => True) :
    MvPolynomial.eval (fun x : Option (Fin 4) ↦ x.elim β α) (symbolicLeaf l q s i.val) =
      sourceLeaf l q α β s i.val := by
  have hfp (v : Vector K 16) : MvPolynomial.eval (fun x : Option (Fin 4) ↦ x.elim β α)
      (Algebra.fingerprintFactorPoly (v.map ofK)) = β - fingerprint α v := by
    simp only [Algebra.fingerprintFactorPoly, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_rename]
    exact congrArg (β - ·) (tuplePolynomial_eval α v)
  rw [sourceLeaf_tuple l q α β s i hs]
  cases s with
  | count _ _ => exact hs.elim
  | state _ | memory _ | bytecode _ => simp only [symbolicLeaf, executedEntry, ↓reduceIte, hfp, add_zero]
  | table t f =>
    unfold symbolicLeaf executedEntry
    by_cases hi : i.val < l.executed t
    · simp only [hi, decide_true, ↓reduceIte, hfp, not_le.mpr hi, add_zero]
    · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.le_of_not_gt hi,
        paddingAt, paddingPolynomial, MvPolynomial.eval_rename, map_add, map_sub, map_one,
        Function.comp_def, Option.elim_some, tuplePolynomial_eval, ← fingerprint_poly_eval, form]
      simp only [sourceTuple, fingerprint]
      ring
/-- Every source leaf occurrence, in public block order. -/
def busEntries (l : Layout) (prog : Program) (side : Fin 3) : List (Source × ℕ) :=
  (sources side).flatMap fun s ↦ (List.range (2 ^ s.height l prog)).map (s, ·)
/-- Joint polynomial fixed by the committed stack before the alpha/beta challenge. -/
noncomputable def busPolynomial {prog : Program} (l : Layout) (q : Stack prog) (side : Fin 3) :
    MvPolynomial (Option (Fin 4)) E :=
  ((busEntries l prog side).map fun p ↦ symbolicLeaf l q p.1 p.2).prod
/-- The number of source leaf occurrences is the public leaf count. -/
theorem busEntries_length (l : Layout) (prog : Program) (side : Fin 3) :
    (busEntries l prog side).length = leafCount l prog side := by
  simp only [busEntries, List.length_flatMap, List.length_map, List.length_range, leafCount]
/-- The joint bus product's degree is bounded by four times the common leaf cube. -/
theorem busPolynomial_degree {prog : Program} (l : Layout) (q : Stack prog) (side : Fin 3) :
    (busPolynomial l q side).totalDegree ≤ 4 * 2 ^ l.busDepth prog := by
  have bound (xs : List (Source × ℕ)) :
      ((xs.map fun p ↦ symbolicLeaf l q p.1 p.2).prod).totalDegree ≤ 4 * xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      exact (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add (symbolicLeaf_degree _ _ _ _) ih).trans (by omega))
  exact (bound _).trans (Nat.mul_le_mul_left _ ((busEntries_length l prog side) ▸ leafCount_le l prog side))
/-- All padding contributions grouped independently of beta. -/
noncomputable def paddingProduct {prog : Program} (l : Layout) (q : Stack prog) (xs : List (Source × ℕ)) :
    MvPolynomial (Fin 4) E :=
  (xs.map fun p ↦ if executedEntry l p.1 p.2 then 1 else paddingAt q p.1 p.2).prod
/-- A padding product cannot be the zero polynomial. -/
theorem paddingProduct_ne_zero {prog : Program} (l : Layout) (q : Stack prog) (xs : List (Source × ℕ)) :
    paddingProduct l q xs ≠ 0 := by
  induction xs with
  | nil => exact one_ne_zero
  | cons x xs ih =>
      change (if executedEntry l x.1 x.2 then 1 else paddingAt q x.1 x.2) * paddingProduct l q xs ≠ 0
      apply mul_ne_zero _ ih
      split <;> first | exact one_ne_zero | exact paddingAt_ne_zero _ _ _
/-- The product separates into beta-independent padding and the emitted tuple grand product. -/
theorem symbolicProduct_factorization {prog : Program} (l : Layout) (q : Stack prog)
    (xs : List (Source × ℕ)) :
    (xs.map fun p ↦ symbolicLeaf l q p.1 p.2).prod =
      MvPolynomial.rename some (paddingProduct l q xs) *
      Algebra.grandProductPoly (((xs.filter fun p ↦ executedEntry l p.1 p.2).map
        fun p ↦ (sourceTuple q p.1 p.2).map ofK : List (Vector E 16)) : Multiset (Vector E 16)) := by
  simp only [symbolicLeaf, paddingProduct, Algebra.grandProductPoly, Multiset.map_coe,
    Multiset.prod_coe, List.map_map, Function.comp_def]
  induction xs with
  | nil => simp only [List.map_nil, List.prod_nil, List.filter_nil, map_one, mul_one]
  | cons x xs ih =>
    cases he : executedEntry l x.1 x.2 <;>
      simp only [List.map_cons, List.prod_cons, List.filter_cons, he, Bool.false_eq_true,
        ↓reduceIte, List.map_cons, List.prod_cons, map_mul, one_mul, ih] <;> ring
/-- Filtering a larger initial interval by a smaller endpoint gives that interval. -/
theorem filter_range_lt (n m : ℕ) (hm : m ≤ n) :
    (List.range n).filter (fun i ↦ decide (i < m)) = List.range m := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst m
    rfl
  | succ n ih =>
    by_cases h : m ≤ n
    · simp only [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil,
        show ¬ n < m by omega, decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil, ih h]
    · have : m = n + 1 := by omega
      subst m
      exact List.filter_eq_self.mpr (fun i hi ↦ by simpa using List.mem_range.mp hi)
/-- Executed source entries enumerate exactly the semantic row list. -/
theorem sourceTuples_table {prog : Program} (l : Layout) (q : Stack prog) (hf : q.Fits l)
    (t : Fin 6) (f : AbstractInteraction K) :
    sourceTuples l q (.table t f) = (q.execution.rows (tableOpcode t)).map (rawTuple q t f) := by
  unfold sourceTuples executedEntry
  dsimp only [Source.height]
  rw [filter_range_lt _ _ (by rw [← (hf.2.2.2 t).1, ← (hf.2.2.2 t).2.1, Stack.rows, List.length_append]; omega)]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, (hf.2.2.2 t).1]
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_range, sourceTuple]
    congr 1
    have hrow : i < (q.execution.rows (tableOpcode t)).length := by simpa using hj
    rw [Stack.rows, List.getElem?_append_left hrow, List.getElem?_eq_getElem hrow]
    rfl
/-- Channel names carry identical tuple separators on the push and pull sides. -/
theorem busTuple_push_state (xs : List K) : busTuple StatePush.toRaw xs = busTuple StatePull.toRaw xs := rfl
/-- Memory pushes and pulls have the same tuple encoding. -/
theorem busTuple_push_memory (xs : List K) : busTuple MemPush.toRaw xs = busTuple MemPull.toRaw xs := rfl
/-- Bytecode pushes and pulls have the same tuple encoding. -/
theorem busTuple_push_bytecode (xs : List K) : busTuple BytecodePush.toRaw xs = busTuple BytecodePull.toRaw xs := rfl
/-- Typed push evaluation recovers the full raw tuple. -/
theorem rawTuple_pushed {prog : Program} (q : Stack prog) (t : Fin 6) (row : Array K)
    {M : TypeMap} [ProvableType M] (c : Channel K M) (msg : M (Expression K)) :
    rawTuple q t (pushed (channel := c) msg).toRaw row =
      busTuple c.toRaw (toElements (eval (q.execution.environment (tableOpcode t) row) msg)).toList := by
  unfold rawTuple
  erw [Channel.eval_pushed]
  rfl
/-- Typed pull evaluation recovers the full raw tuple. -/
theorem rawTuple_pulled {prog : Program} (q : Stack prog) (t : Fin 6) (row : Array K)
    {M : TypeMap} [ProvableType M] (c : Channel K M) (msg : M (Expression K)) :
    rawTuple q t (pulled (channel := c) msg).toRaw row =
      busTuple c.toRaw (toElements (eval (q.execution.environment (tableOpcode t) row) msg)).toList := by
  unfold rawTuple
  erw [Channel.eval_pulled]
  rfl
/-- A tuple's first coordinate is its channel separator. -/
theorem tuple_channel_zero (c : RawChannel K) (xs : List K) :
    (busTuple c xs)[0] = channelSep c := busTuple_getElem c xs 0 (by decide)
/-- The state decoder recovers every encoded state message. -/
theorem decodeState_state (r : Regs K) : decodeState (busTuple StatePull.toRaw (toElements r).toList) = some r := by
  simp only [decodeState, tuple_channel_zero, show channelSep StatePull.toRaw = gpow 0 from rfl,
    ↓reduceIte, decodeTuple_busTuple]
/-- The memory decoder recovers every encoded memory message. -/
theorem decodeMemory_memory (r : MemMsg K) : decodeMemory (busTuple MemPull.toRaw (toElements r).toList) = some r := by
  simp only [decodeMemory, tuple_channel_zero, show channelSep MemPull.toRaw = gpow 1 from rfl,
    ↓reduceIte, decodeTuple_busTuple]
/-- The bytecode decoder recovers every encoded bytecode message. -/
theorem decodeBytecode_bytecode (r : BytecodeMsg K) : decodeBytecode (busTuple BytecodePull.toRaw (toElements r).toList) = some r := by
  simp only [decodeBytecode, tuple_channel_zero, show channelSep BytecodePull.toRaw = gpow 2 from rfl,
    ↓reduceIte, decodeTuple_busTuple]
/-- The state decoder ignores other domain separators. -/
theorem decodeState_other (c : RawChannel K) (xs : List K) (h : channelSep c ≠ gpow 0) :
    decodeState (busTuple c xs) = none := by simp only [decodeState, tuple_channel_zero, h, ↓reduceIte]
/-- The memory decoder ignores other domain separators. -/
theorem decodeMemory_other (c : RawChannel K) (xs : List K) (h : channelSep c ≠ gpow 1) :
    decodeMemory (busTuple c xs) = none := by simp only [decodeMemory, tuple_channel_zero, h, ↓reduceIte]
/-- The bytecode decoder ignores other domain separators. -/
theorem decodeBytecode_other (c : RawChannel K) (xs : List K) (h : channelSep c ≠ gpow 2) :
    decodeBytecode (busTuple c xs) = none := by simp only [decodeBytecode, tuple_channel_zero, h, ↓reduceIte]
/-- Actual direction-filtered tuple occurrences of one semantic table row. -/
def rowTuples {prog : Program} (q : Stack prog) (t : Fin 6) (row : Array K) (push : Bool) : List (Vector K 16) :=
  ((flushes t).filter fun f ↦ f.direction == (if push then .push else .pull)).map (fun f ↦ rawTuple q t f row)
/-- Range products and finite products enumerate identical occurrences. -/
theorem prod_map_range {R : Type*} [CommMonoid R] (n : ℕ) (f : ℕ → R) :
    ((List.range n).map f).prod = ∏ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.prod_range_succ, ih, Fin.prod_univ_castSucc]; rfl
/-- Products indexed by a list's positions are its mapped product. -/
theorem prod_list_positions {R : Type*} [CommMonoid R] (xs : List Source) (f : Source → R) :
    (∏ i : Fin xs.length, f xs[i]) = (xs.map f).prod := by
  exact Fin.prod_univ_fun_getElem xs f
/-- Aligned source stacking preserves the product, including neutral unused leaves. -/
theorem leaves_product_sources {prog : Program} (l : Layout) (q : Stack prog)
    (α : Fin 4 → E) (β : E) (side : Fin 3) :
    (∏ i : Fin (2 ^ l.busDepth prog), leaves l α β q side i.val) =
      ((sources side).map fun s ↦ ∏ i : Fin (2 ^ s.height l prog), sourceLeaf l q α β s i.val).prod := by
  let B := sourceBlocks l prog side
  let T : B.Tables E := fun b ↦ Vector.ofFn fun j ↦ sourceLeaf l q α β (sortedSources l prog side)[b] j.val
  have h := B.prod_stackAt T (sourceBlocks_total l prog side ▸ leafCount_le l prog side) 1
  simp only [one_pow, mul_one, T, Fin.getElem_fin, Vector.getElem_ofFn] at h
  have hleft : (∏ i : Fin (2 ^ l.busDepth prog), (B.stackAt T (l.busDepth prog) 1)[i]) =
      ∏ i : Fin (2 ^ l.busDepth prog), leaves l α β q side i.val := by
    apply Finset.prod_congr rfl
    intro i _
    exact sourceBlocks_stack l q α β side i
  have hprod := hleft.symm.trans h
  change (∏ i : Fin (2 ^ l.busDepth prog), leaves l α β q side i.val) =
    ∏ b : Fin (sortedSources l prog side).length,
      ∏ i : Fin (2 ^ ((sortedSources l prog side)[b]).height l prog),
        sourceLeaf l q α β (sortedSources l prog side)[b] i.val at hprod
  exact hprod.trans ((prod_list_positions (sortedSources l prog side)
    (fun s ↦ ∏ i : Fin (2 ^ s.height l prog), sourceLeaf l q α β s i.val)).trans
      (((List.mergeSort_perm _ _).map _).prod_eq))
/-- The bus polynomial evaluates to the actual padded product tree root. -/
theorem busPolynomial_eval {prog : Program} (l : Layout) (q : Stack prog) (side : Fin 3)
    (hside : side.val ≠ 2) (α : Fin 4 → E) (β : E) :
    MvPolynomial.eval (fun x : Option (Fin 4) ↦ x.elim β α) (busPolynomial l q side) =
      ∏ i : Fin (2 ^ l.busDepth prog), leaves l α β q side i.val := by
  rw [leaves_product_sources]
  unfold busPolynomial
  rw [map_list_prod]
  unfold busEntries
  simp only [List.map_flatMap, List.map_map, Function.comp_def]
  rw [List.flatMap, List.prod_flatten, List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro s hs
  dsimp only [Function.comp_def]
  rw [prod_map_range]
  apply Finset.prod_congr rfl
  intro i _
  apply symbolicLeaf_eval
  cases s with
  | state _ | memory _ | bytecode _ | table _ _ => trivial
  | count t c =>
    have hnone : Source.count t c ∉ sources side := by
      simp [sources, hside]
    exact hnone hs
/-- Filtering all source occurrences recovers their executed tuple enumeration. -/
theorem busEntries_emitted {prog : Program} (l : Layout) (q : Stack prog) (side : Fin 3) :
    ((busEntries l prog side).filter fun p ↦ executedEntry l p.1 p.2).map
      (fun p ↦ sourceTuple q p.1 p.2) = emittedTuples l q side := by
  unfold emittedTuples sourceTuples
  simp only [busEntries, List.filter_flatMap, List.map_flatMap, List.filter_map,
    List.map_map, Function.comp_def]
/-- The symbolic bus product has a nonzero alpha-only padding factor. -/
theorem busPolynomial_factorization {prog : Program} (l : Layout) (q : Stack prog) (side : Fin 3) :
    busPolynomial l q side = MvPolynomial.rename some (paddingProduct l q (busEntries l prog side)) *
      Algebra.grandProductPoly (((emittedTuples l q side).map (fun v ↦ v.map ofK)) : Multiset (Vector E 16)) := by
  rw [busPolynomial, symbolicProduct_factorization]
  congr 2
  rw [← busEntries_emitted, List.map_map]
  rfl

/-- Tuple decoding reads the same message coordinates as the semantic interaction decoder. -/
theorem decodeTuple_rawTuple {prog : Program} (q : Stack prog) (t : Fin 6)
    (f : AbstractInteraction K) (row : Array K) (M : TypeMap) [ProvableType M]
    (hsize : size M < 16) :
    decodeTuple M hsize (rawTuple q t f row) =
      interactionMessage (Message := M) (f.eval (q.execution.environment (tableOpcode t) row)) := by
  unfold decodeTuple rawTuple interactionMessage
  congr 1
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn, Vector.getElem_ofFn, busTuple_getElem]
  simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel]
  rw [List.getD_eq_getElem?_getD, Array.getElem?_toList]
/-- Each circuit flush has the typed channel name matching its direction. -/
def NamedDirection (f : AbstractInteraction K) : Prop :=
  (f.channel.name = StatePull.name ∧ f.direction = .pull) ∨
  (f.channel.name = StatePush.name ∧ f.direction = .push) ∨
  (f.channel.name = MemPull.name ∧ f.direction = .pull) ∨
  (f.channel.name = MemPush.name ∧ f.direction = .push) ∨
  (f.channel.name = BytecodePull.name ∧ f.direction = .pull) ∨
  (f.channel.name = BytecodePush.name ∧ f.direction = .push)
set_option maxRecDepth 4096 in
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000 in
/-- Every actual instruction flush uses one of the six typed channel directions. -/
theorem flushes_namedDirection (t : Fin 6) : ∀ f ∈ flushes t, NamedDirection f := by
  unfold NamedDirection
  fin_cases t <;> decide +kernel
/-- Raw tuple projection recovers the messages on the matching state channel. -/
theorem rawTuple_decodeState {prog : Program} (q : Stack prog) (t : Fin 6)
    (f : AbstractInteraction K) (row : Array K) (h : NamedDirection f) :
    decodeState (rawTuple q t f row) =
      if f.channel.name = StatePull.name ∨ f.channel.name = StatePush.name then
        some (interactionMessage (Message := Regs) (f.eval (q.execution.environment (tableOpcode t) row)))
      else none := by
  have hz : (rawTuple q t f row)[0] = channelSep f.channel := tuple_channel_zero _ _
  have h10 : gpow 1 ≠ gpow 0 := separator_ne 1 0 (by decide)
  have h20 : gpow 2 ≠ gpow 0 := separator_ne 2 0 (by decide)
  simp only [decodeState, hz]
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
    simp only [channelSep, h, StatePull, StatePush, MemPull, MemPush, BytecodePull,
      BytecodePush, String.reduceEq, ↓reduceIte, true_or, or_true, or_self,
      h10, h20, decodeTuple_rawTuple]

/-- Raw tuple projection recovers the messages on the matching memory channel. -/
theorem rawTuple_decodeMemory {prog : Program} (q : Stack prog) (t : Fin 6)
    (f : AbstractInteraction K) (row : Array K) (h : NamedDirection f) :
    decodeMemory (rawTuple q t f row) =
      if f.channel.name = MemPull.name ∨ f.channel.name = MemPush.name then
        some (interactionMessage (Message := MemMsg) (f.eval (q.execution.environment (tableOpcode t) row)))
      else none := by
  have hz : (rawTuple q t f row)[0] = channelSep f.channel := tuple_channel_zero _ _
  have h01 : gpow 0 ≠ gpow 1 := separator_ne 0 1 (by decide)
  have h21 : gpow 2 ≠ gpow 1 := separator_ne 2 1 (by decide)
  simp only [decodeMemory, hz]
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
    simp only [channelSep, h, StatePull, StatePush, MemPull, MemPush, BytecodePull,
      BytecodePush, String.reduceEq, ↓reduceIte, true_or, or_true, or_self,
      h01, h21, decodeTuple_rawTuple]
/-- Raw tuple projection recovers the messages on the matching bytecode channel. -/
theorem rawTuple_decodeBytecode {prog : Program} (q : Stack prog) (t : Fin 6)
    (f : AbstractInteraction K) (row : Array K) (h : NamedDirection f) :
    decodeBytecode (rawTuple q t f row) =
      if f.channel.name = BytecodePull.name ∨ f.channel.name = BytecodePush.name then
        some (interactionMessage (Message := BytecodeMsg) (f.eval (q.execution.environment (tableOpcode t) row)))
      else none := by
  have hz : (rawTuple q t f row)[0] = channelSep f.channel := tuple_channel_zero _ _
  have h02 : gpow 0 ≠ gpow 2 := separator_ne 0 2 (by decide)
  have h12 : gpow 1 ≠ gpow 2 := separator_ne 1 2 (by decide)
  simp only [decodeBytecode, hz]
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
    simp only [channelSep, h, StatePull, StatePush, MemPull, MemPush, BytecodePull,
      BytecodePush, String.reduceEq, ↓reduceIte, true_or, or_true, or_self,
      h02, h12, decodeTuple_rawTuple]

/-- Direction filtering and tuple projection recover the semantic state messages. -/
theorem rowTuples_state {prog : Program} (q : Stack prog) (t : Fin 6) (row : Array K) (push : Bool) :
    (rowTuples q t row push).filterMap decodeState =
      q.execution.rowMessages (tableOpcode t) row (if push then StatePush else StatePull)
        (if push then .push else .pull) := by
  have generic (fs : List (AbstractInteraction K)) (hs : ∀ f ∈ fs, NamedDirection f) :
      ((fs.filter fun f ↦ f.direction == (if push then .push else .pull)).map
        (fun f ↦ rawTuple q t f row)).filterMap decodeState =
      (((fs.map (AbstractInteraction.eval (q.execution.environment (tableOpcode t) row))).filter
        fun i ↦ i.channel.name = (if push then StatePush else StatePull).name ∧
          i.direction = (if push then .push else .pull)).map
        (interactionMessage (Message := Regs))) := by
    induction fs with
    | nil => rfl
    | cons f fs ih =>
      have hf := hs f List.mem_cons_self
      have ht := ih (fun g hg ↦ hs g (List.mem_cons_of_mem _ hg))
      simp only [List.filter_cons, List.map_cons, apply_ite, List.map_cons,
        List.filterMap_cons, apply_ite, rawTuple_decodeState q t f row hf,
        AbstractInteraction.eval_channel, AbstractInteraction.eval_direction]
      rcases hf with ⟨hn, hd⟩ | ⟨hn, hd⟩ | ⟨hn, hd⟩ | ⟨hn, hd⟩ | ⟨hn, hd⟩ | ⟨hn, hd⟩ <;>
        cases push <;> simp only [hn, hd, StatePull, StatePush, MemPull, MemPush,
          BytecodePull, BytecodePush, String.reduceEq, reduceCtorEq, and_true,
          and_false, or_false, or_true, ↓reduceIte,
          beq_self_eq_true, beq_iff_eq, decide_true, decide_false, Bool.false_eq_true] <;>
        first | exact ht | exact congrArg (List.cons _) ht
  exact generic (flushes t) (flushes_namedDirection t)

/-- Direction filtering and tuple projection recover the semantic memory messages. -/
theorem rowTuples_memory {prog : Program} (q : Stack prog) (t : Fin 6) (row : Array K) (push : Bool) :
    (rowTuples q t row push).filterMap decodeMemory =
      q.execution.rowMessages (tableOpcode t) row (if push then MemPush else MemPull)
        (if push then .push else .pull) := by
  have generic (fs : List (AbstractInteraction K)) (hs : ∀ f ∈ fs, NamedDirection f) :
      ((fs.filter fun f ↦ f.direction == (if push then .push else .pull)).map
        (fun f ↦ rawTuple q t f row)).filterMap decodeMemory =
      (((fs.map (AbstractInteraction.eval (q.execution.environment (tableOpcode t) row))).filter
        fun i ↦ i.channel.name = (if push then MemPush else MemPull).name ∧
          i.direction = (if push then .push else .pull)).map
        (interactionMessage (Message := MemMsg))) := by
    induction fs with
    | nil => rfl
    | cons f fs ih =>
      have hf := hs f List.mem_cons_self
      have ht := ih (fun g hg ↦ hs g (List.mem_cons_of_mem _ hg))
      simp only [List.filter_cons, List.map_cons, apply_ite, List.map_cons,
        List.filterMap_cons, apply_ite, rawTuple_decodeMemory q t f row hf,
        AbstractInteraction.eval_channel, AbstractInteraction.eval_direction]
      rcases hf with ⟨hn, hd⟩ | ⟨hn, hd⟩ | ⟨hn, hd⟩ | ⟨hn, hd⟩ | ⟨hn, hd⟩ | ⟨hn, hd⟩ <;>
        cases push <;> simp only [hn, hd, StatePull, StatePush, MemPull, MemPush,
          BytecodePull, BytecodePush, String.reduceEq, reduceCtorEq, and_true,
          and_false, or_false, or_true, ↓reduceIte,
          beq_self_eq_true, beq_iff_eq, decide_true, decide_false, Bool.false_eq_true] <;>
        first | exact ht | exact congrArg (List.cons _) ht
  exact generic (flushes t) (flushes_namedDirection t)

/-- Direction filtering and tuple projection recover the semantic bytecode messages. -/
theorem rowTuples_bytecode {prog : Program} (q : Stack prog) (t : Fin 6) (row : Array K) (push : Bool) :
    (rowTuples q t row push).filterMap decodeBytecode =
      q.execution.rowMessages (tableOpcode t) row (if push then BytecodePush else BytecodePull)
        (if push then .push else .pull) := by
  have generic (fs : List (AbstractInteraction K)) (hs : ∀ f ∈ fs, NamedDirection f) :
      ((fs.filter fun f ↦ f.direction == (if push then .push else .pull)).map
        (fun f ↦ rawTuple q t f row)).filterMap decodeBytecode =
      (((fs.map (AbstractInteraction.eval (q.execution.environment (tableOpcode t) row))).filter
        fun i ↦ i.channel.name = (if push then BytecodePush else BytecodePull).name ∧
          i.direction = (if push then .push else .pull)).map
        (interactionMessage (Message := BytecodeMsg))) := by
    induction fs with
    | nil => rfl
    | cons f fs ih =>
      have hf := hs f List.mem_cons_self
      have ht := ih (fun g hg ↦ hs g (List.mem_cons_of_mem _ hg))
      simp only [List.filter_cons, List.map_cons, apply_ite, List.map_cons,
        List.filterMap_cons, apply_ite, rawTuple_decodeBytecode q t f row hf,
        AbstractInteraction.eval_channel, AbstractInteraction.eval_direction]
      rcases hf with ⟨hn, hd⟩ | ⟨hn, hd⟩ | ⟨hn, hd⟩ | ⟨hn, hd⟩ | ⟨hn, hd⟩ | ⟨hn, hd⟩ <;>
        cases push <;> simp only [hn, hd, StatePull, StatePush, MemPull, MemPush,
          BytecodePull, BytecodePush, String.reduceEq, reduceCtorEq, and_true,
          and_false, or_false, or_true, ↓reduceIte,
          beq_self_eq_true, beq_iff_eq, decide_true, decide_false, Bool.false_eq_true] <;>
        first | exact ht | exact congrArg (List.cons _) ht
  exact generic (flushes t) (flushes_namedDirection t)

/-- Exchanging two finite occurrence enumerations preserves their multiset. -/
theorem flatMap_map_transpose {A B C : Type*} (xs : List A) (ys : List B) (f : A → B → C) :
    (xs.flatMap fun x ↦ ys.map (f x)).Perm (ys.flatMap fun y ↦ xs.map (fun x ↦ f x y)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact (List.Perm.append (List.Perm.refl _) ih).trans (List.map_append_flatMap_perm _ _ _)
/-- The three public source blocks, retaining their full logical table heights. -/
def boundaryTuples {prog : Program} (l : Layout) (q : Stack prog) (push : Bool) : List (Vector K 16) :=
  ([Source.state push, .memory push, .bytecode push]).flatMap (sourceTuples l q)
/-- Table tuples enumerated by semantic row first and flush second. -/
def tableTuples {prog : Program} (q : Stack prog) (push : Bool) : List (Vector K 16) :=
  (List.finRange 6).flatMap fun t ↦ (q.execution.rows (tableOpcode t)).flatMap fun row ↦ rowTuples q t row push
/-- Transposing source blocks into semantic rows preserves every emitted tuple occurrence. -/
theorem emittedTuples_perm {prog : Program} (l : Layout) (q : Stack prog) (hf : q.Fits l) (push : Bool) :
    (emittedTuples l q (if push then 0 else 1)).Perm (boundaryTuples l q push ++ tableTuples q push) := by
  have htable (ts : List (Fin 6)) (push : Bool) :
      (ts.flatMap fun t ↦ (((flushes t).filter fun f ↦ f.direction == (if push then .push else .pull)).map (.table t)).flatMap
        (sourceTuples l q)).Perm
      (ts.flatMap fun t ↦ (q.execution.rows (tableOpcode t)).flatMap fun row ↦ rowTuples q t row push) := by
    apply List.Perm.flatMap_left
    intro t _
    simp only [List.flatMap_map, sourceTuples_table l q hf]
    exact flatMap_map_transpose _ _ _
  cases push
  · simpa [emittedTuples, sources, tableTuples, List.flatMap_append, List.flatMap_assoc,
      boundaryTuples] using (htable (List.finRange 6) false).append_left (boundaryTuples l q false)
  · simpa [emittedTuples, sources, tableTuples, List.flatMap_append, List.flatMap_assoc,
      boundaryTuples] using (htable (List.finRange 6) true).append_left (boundaryTuples l q true)
/-- State messages use the common state-channel tuple encoding. -/
def encodeState (r : Regs K) : Vector K 16 := busTuple StatePull.toRaw (toElements r).toList
/-- Memory messages use the common memory-channel tuple encoding. -/
def encodeMemory (m : MemMsg K) : Vector K 16 := busTuple MemPull.toRaw (toElements m).toList
/-- Bytecode messages use the common bytecode-channel tuple encoding. -/
def encodeBytecode (m : BytecodeMsg K) : Vector K 16 := busTuple BytecodePull.toRaw (toElements m).toList
/-- Memory seed or finalize messages at every committed memory address. -/
def memoryBoundary {prog : Program} (q : Stack prog) (push : Bool) : List (MemMsg K) :=
  List.ofFn fun i : Fin (2 ^ (imageOf q.execution.data).1) ↦
    ⟨gpow i.val, if push then 1 else q.execution.memoryFinalize i,
      #v[((imageOf q.execution.data).2 i).limb 0,
        ((imageOf q.execution.data).2 i).limb 1, ((imageOf q.execution.data).2 i).limb 2]⟩
/-- Bytecode seed or finalize messages at every public instruction address. -/
def bytecodeBoundary {prog : Program} (q : Stack prog) (push : Bool) : List (BytecodeMsg K) :=
  List.ofFn fun i : Fin (2 ^ prog.logSize) ↦
    ⟨gpow i.val, if push then 1 else q.execution.bytecodeFinalize i,
      (entry (prog.code i))[0], Vector.ofFn fun j ↦ (entry (prog.code i))[j.val + 1]⟩
/-- The state source contains the unique initial or final register boundary. -/
theorem sourceTuples_state {prog : Program} (l : Layout) (q : Stack prog) (push : Bool) :
    sourceTuples l q (.state push) = [encodeState (if push then Regs.initial else Regs.final prog)] := by
  simp only [sourceTuples, Source.height, pow_zero, List.range_one, executedEntry,
    List.filter_cons, List.filter_nil, ↓reduceIte, List.map_cons, List.map_nil,
    sourceTuple, encodeState, regs_toElements]
/-- The memory source enumerates exactly the semantic memory boundary. -/
theorem sourceTuples_memory {prog : Program} (l : Layout) (q : Stack prog) (hf : q.Fits l) (push : Bool) :
    sourceTuples l q (.memory push) = (memoryBoundary q push).map encodeMemory := by
  unfold sourceTuples
  have hex : executedEntry l (.memory push) = fun _ ↦ true := rfl
  rw [hex, List.filter_true]
  dsimp only [Source.height]
  rw [← hf.2.2.1]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, memoryBoundary, List.length_ofFn]
  · intro i hi hj
    have hi' : i < 2 ^ (imageOf q.execution.data).1 := by simpa only [List.length_map, List.length_range] using hi
    simp only [List.getElem_map, List.getElem_range, memoryBoundary, List.getElem_ofFn]
    change sourceTuple q (.memory push) i = encodeMemory
      ⟨gpow i, if push then 1 else q.execution.memoryFinalize ⟨i, hi'⟩,
        #v[((imageOf q.execution.data).2 ⟨i, hi'⟩).limb 0,
          ((imageOf q.execution.data).2 ⟨i, hi'⟩).limb 1, ((imageOf q.execution.data).2 ⟨i, hi'⟩).limb 2]⟩
    have hfin : (⟨i % _, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ (imageOf q.execution.data).1)) = ⟨i, hi'⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hi')
    simp only [sourceTuple, hfin, encodeMemory, memMsg_toElements]
    rfl
/-- The bytecode source enumerates exactly the semantic bytecode boundary. -/
theorem sourceTuples_bytecode {prog : Program} (l : Layout) (q : Stack prog) (push : Bool) :
    sourceTuples l q (.bytecode push) = (bytecodeBoundary q push).map encodeBytecode := by
  unfold sourceTuples
  have hex : executedEntry l (.bytecode push) = fun _ ↦ true := rfl
  rw [hex, List.filter_true]
  dsimp only [Source.height]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, bytecodeBoundary, List.length_ofFn]
  · intro i hi hj
    have hi' : i < 2 ^ prog.logSize := by simpa only [List.length_map, List.length_range] using hi
    simp only [List.getElem_map, List.getElem_range, bytecodeBoundary, List.getElem_ofFn]
    change sourceTuple q (.bytecode push) i = encodeBytecode
      ⟨gpow i, if push then 1 else q.execution.bytecodeFinalize ⟨i, hi'⟩,
        (entry (prog.code ⟨i, hi'⟩))[0], Vector.ofFn fun j ↦ (entry (prog.code ⟨i, hi'⟩))[j.val + 1]⟩
    have hfin : (⟨i % _, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ prog.logSize)) = ⟨i, hi'⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hi')
    simp only [sourceTuple, hfin, encodeBytecode, bytecodeMsg_toElements]
    have he : (entry (prog.code ⟨i, hi'⟩)).toList =
        (entry (prog.code ⟨i, hi'⟩))[0] ::
          (Vector.ofFn (fun j : Fin 10 ↦ (entry (prog.code ⟨i, hi'⟩))[j.val + 1])).toList := by
      apply List.ext_getElem
      · simp
      · intro j hj hk
        cases j <;> simp
    rw [he]
    rfl
/-- Public source tuples are exactly the state, memory, and bytecode boundary messages. -/
theorem boundaryTuples_eq {prog : Program} (l : Layout) (q : Stack prog) (hf : q.Fits l) (push : Bool) :
    boundaryTuples l q push = [encodeState (if push then Regs.initial else Regs.final prog)] ++
      (memoryBoundary q push).map encodeMemory ++ (bytecodeBoundary q push).map encodeBytecode := by
  simp only [boundaryTuples, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    sourceTuples_state, sourceTuples_memory l q hf, sourceTuples_bytecode, List.append_assoc]
/-- The semantic opcode enumeration equals the six public table indices. -/
theorem opcodes_tableOpcode : opcodes = (List.finRange 6).map tableOpcode := by decide
/-- Projecting all row tuples recovers exactly the semantic state messages. -/
theorem tableTuples_state {prog : Program} (q : Stack prog) (push : Bool) :
    (tableTuples q push).filterMap decodeState =
      q.execution.messages (if push then StatePush else StatePull) (if push then .push else .pull) := by
  rw [Witness.messages_eq_flatMap, opcodes_tableOpcode, List.flatMap_map]
  simp only [tableTuples, List.filterMap_flatMap, rowTuples_state]
/-- Projecting all row tuples recovers exactly the semantic memory messages. -/
theorem tableTuples_memory {prog : Program} (q : Stack prog) (push : Bool) :
    (tableTuples q push).filterMap decodeMemory =
      q.execution.messages (if push then MemPush else MemPull) (if push then .push else .pull) := by
  rw [Witness.messages_eq_flatMap, opcodes_tableOpcode, List.flatMap_map]
  simp only [tableTuples, List.filterMap_flatMap, rowTuples_memory]
/-- Projecting all row tuples recovers exactly the semantic bytecode messages. -/
theorem tableTuples_bytecode {prog : Program} (q : Stack prog) (push : Bool) :
    (tableTuples q push).filterMap decodeBytecode =
      q.execution.messages (if push then BytecodePush else BytecodePull) (if push then .push else .pull) := by
  rw [Witness.messages_eq_flatMap, opcodes_tableOpcode, List.flatMap_map]
  simp only [tableTuples, List.filterMap_flatMap, rowTuples_bytecode]
/-- Only the public state source survives state projection of the boundaries. -/
theorem boundaryTuples_state {prog : Program} (l : Layout) (q : Stack prog) (hf : q.Fits l) (push : Bool) :
    (boundaryTuples l q push).filterMap decodeState = [if push then Regs.initial else Regs.final prog] := by
  rw [boundaryTuples_eq l q hf]
  simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
    encodeState, encodeMemory, encodeBytecode, List.filterMap_map, Function.comp_def,
    decodeState_state, decodeState_other MemPull.toRaw _ (separator_ne 1 0 (by decide)),
    decodeState_other BytecodePull.toRaw _ (separator_ne 2 0 (by decide)),
    List.filterMap_none, List.append_nil]
/-- Only the public memory source survives memory projection of the boundaries. -/
theorem boundaryTuples_memory {prog : Program} (l : Layout) (q : Stack prog) (hf : q.Fits l) (push : Bool) :
    (boundaryTuples l q push).filterMap decodeMemory = memoryBoundary q push := by
  rw [boundaryTuples_eq l q hf]
  simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
    encodeState, encodeMemory, encodeBytecode, List.filterMap_map, Function.comp_def,
    decodeMemory_memory, decodeMemory_other StatePull.toRaw _ (separator_ne 0 1 (by decide)),
    decodeMemory_other BytecodePull.toRaw _ (separator_ne 2 1 (by decide)),
    List.filterMap_none, List.filterMap_some, List.nil_append, List.append_nil]
/-- Only the public bytecode source survives bytecode projection of the boundaries. -/
theorem boundaryTuples_bytecode {prog : Program} (l : Layout) (q : Stack prog) (hf : q.Fits l) (push : Bool) :
    (boundaryTuples l q push).filterMap decodeBytecode = bytecodeBoundary q push := by
  rw [boundaryTuples_eq l q hf]
  simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
    encodeState, encodeMemory, encodeBytecode, List.filterMap_map, Function.comp_def,
    decodeBytecode_bytecode, decodeBytecode_other StatePull.toRaw _ (separator_ne 0 2 (by decide)),
    decodeBytecode_other MemPull.toRaw _ (separator_ne 1 2 (by decide)),
    List.filterMap_none, List.filterMap_some, List.nil_append, List.append_nil]
/-- Equality of the emitted tuple multisets establishes all three typed natural-multiplicity bus balances. -/
theorem emittedTuples_balanced {prog : Program} (l : Layout) (q : Stack prog) (hf : q.Fits l)
    (h : (emittedTuples l q 0).Perm (emittedTuples l q 1)) : q.execution.bus.Balanced := by
  have hraw := (emittedTuples_perm l q hf true).symm.trans (h.trans (emittedTuples_perm l q hf false))
  have hs := hraw.filterMap decodeState
  have hm := hraw.filterMap decodeMemory
  have hb := hraw.filterMap decodeBytecode
  simp only [List.filterMap_append, boundaryTuples_state l q hf, tableTuples_state] at hs
  simp only [List.filterMap_append, boundaryTuples_memory l q hf, tableTuples_memory] at hm
  simp only [List.filterMap_append, boundaryTuples_bytecode l q hf, tableTuples_bytecode] at hb
  refine ⟨?_, ?_, ?_⟩
  · exact hs
  · exact hm.trans List.perm_append_comm
  · exact hb.trans List.perm_append_comm

/-- An unbalanced semantic bus yields distinct symbolic padded product polynomials. -/
theorem busPolynomial_ne {prog : Program} (l : Layout) (q : Stack prog) (hf : q.Fits l)
    (hne : ¬ q.execution.bus.Balanced) : busPolynomial l q 0 ≠ busPolynomial l q 1 := by
  intro h
  rw [busPolynomial_factorization, busPolynomial_factorization] at h
  have hr := Algebra.paddedGrandProduct_injective _ _ (paddingProduct_ne_zero _ _ _) (paddingProduct_ne_zero _ _ _) _ _ h
  have hinj : Function.Injective (fun v : Vector K 16 ↦ v.map ofK) := by
    intro v w hw
    exact (Vector.map_inj_right (fun _ _ h ↦ (algebraMap K E).injective h)).mp hw
  have hm : (emittedTuples l q 0 : Multiset (Vector K 16)) = emittedTuples l q 1 :=
    Multiset.map_injective hinj hr
  exact hne (emittedTuples_balanced l q hf (Quotient.exact hm))
/-- Product-polynomial inequality persists with arbitrary padding: padding factors are beta-independent nonzero alpha polynomials (specification §8.3). -/
theorem padding_collision_le {prog : Program} (l : Layout) (q₀ : Stack prog)
    (hf : q₀.Fits l) (hne : ¬ q₀.execution.bus.Balanced) :
    Pr{let ab ← ($ᵗ ((Fin 4 → E) × E))}[
      (∏ i : Fin (2 ^ l.busDepth prog), leaves l ab.1 ab.2 q₀ 0 i.val) =
        ∏ i : Fin (2 ^ l.busDepth prog), leaves l ab.1 ab.2 q₀ 1 i.val] ≤
      overE (4 * 2 ^ l.busDepth prog) := by
  classical
  let P := busPolynomial l q₀ 0
  let Q := busPolynomial l q₀ 1
  have hpq : P - Q ≠ 0 := sub_ne_zero.mpr (busPolynomial_ne l q₀ hf hne)
  have hd : (P - Q).totalDegree ≤ 4 * 2 ^ l.busDepth prog :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (busPolynomial_degree _ _ _) (busPolynomial_degree _ _ _))
  let e : (Fin 4 → E) × E ≃ (Option (Fin 4) → E) := {
    toFun := fun ab i ↦ i.elim ab.2 ab.1
    invFun := fun x ↦ (fun i ↦ x (some i), x none)
    left_inv := fun _ ↦ rfl
    right_inv := fun x ↦ funext fun i ↦ by cases i <;> rfl }
  have hcount : Nat.card {ab : (Fin 4 → E) × E //
      (∏ i : Fin (2 ^ l.busDepth prog), leaves l ab.1 ab.2 q₀ 0 i.val) =
        ∏ i : Fin (2 ^ l.busDepth prog), leaves l ab.1 ab.2 q₀ 1 i.val} ≤
      4 * 2 ^ l.busDepth prog * Fintype.card E ^ 4 := by
    have hc := MvPolynomial.card_zeros_le_of_totalDegree_le (P - Q) hpq hd
    rw [Nat.card_congr (e.subtypeEquiv (q := fun x ↦ MvPolynomial.eval x (P - Q) = 0) fun ab ↦ by
      rw [MvPolynomial.eval_sub, sub_eq_zero]
      exact (congrArg₂ Eq (busPolynomial_eval l q₀ 0 (by decide) ab.1 ab.2)
        (busPolynomial_eval l q₀ 1 (by decide) ab.1 ab.2)).to_iff.symm),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    simpa only [Fintype.card_option, Fintype.card_fin, Nat.add_sub_cancel] using hc
  have hcard : Fintype.card ((Fin 4 → E) × E) = Fintype.card E * Fintype.card E ^ 4 := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_comm]
  have hdiv : overE (4 * 2 ^ l.busDepth prog) =
      ((4 * 2 ^ l.busDepth prog * Fintype.card E ^ 4 : ℕ) : ENNReal) /
        Fintype.card ((Fin 4 → E) × E) := by
    rw [overE, hcard, Nat.cast_mul (4 * 2 ^ l.busDepth prog), Nat.cast_mul (Fintype.card E),
      ENNReal.mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (pow_ne_zero _ Fintype.card_ne_zero))
        (ENNReal.natCast_ne_top _)]
  rw [hdiv, SampleableType.prEvent_uniformSample_le_div_iff, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  exact hcount

/-- The fingerprint draw's existential bad-witness event is bounded because every witness equals q₀. -/
theorem fingerprint_local_le (prog : Program) (l : Layout) (q₀ : Stack prog) :
    Pr{let ab ← ($ᵗ ((Fin 4 → E) × E))}[
      RoundExtractor.badChallenge (extractor prog l q₀) ab] ≤
        overE (4 * 2 ^ l.busDepth prog) := by
  classical
  have inclusion (ab : (Fin 4 → E) × E)
      (h : RoundExtractor.badChallenge (extractor prog l q₀) ab) :
      q₀.Fits l ∧ ¬ q₀.execution.bus.Balanced ∧
        (∏ i : Fin (2 ^ l.busDepth prog), leaves l ab.1 ab.2 q₀ 0 i.val) =
          ∏ i : Fin (2 ^ l.busDepth prog), leaves l ab.1 ab.2 q₀ 1 i.val := by
    change ∃ q, ¬ (q = q₀ ∧ Input l q) ∧ q = q₀ ∧ afterFingerprint l ab.1 ab.2 q at h
    obtain ⟨q, bad, rfl, fits, counts, riders, products⟩ := h
    exact ⟨fits, fun balanced ↦ bad ⟨rfl, fits, balanced, counts, riders⟩, products⟩
  by_cases hpre : q₀.Fits l ∧ ¬ q₀.execution.bus.Balanced
  · exact (prEvent_mono _ _ _ fun ab bad ↦ (inclusion ab bad).2.2).trans
      (padding_collision_le l q₀ hpre.1 hpre.2)
  · apply le_trans (prEvent_mono _ _ (fun _ ↦ False) fun ab bad ↦ ?_)
    · simp only [prEvent_false, zero_le]
    · exact hpre ⟨(inclusion ab bad).1, (inclusion ab bad).2.1⟩


/-- Boundary claims determine exactly the transmitted boundary values. -/
theorem boundary_claim_values {prog : Program} (l : Layout) (q : Stack prog) (o : Output)
    (hc : ∀ c ∈ o.claims prog l, c.Holds q l) : o.boundary = boundaryValue q l o.point := by
  funext b
  have hb : b ∈ [BoundaryColumn.memory 0, .memory 1, .memory 2, .memoryFinalize, .bytecodeFinalize] := by
    cases b with
    | memory j => fin_cases j <;> decide
    | memoryFinalize | bytecodeFinalize => simp only [List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]
  let κ := match b with | .memory _ | .memoryFinalize => l.memoryLog | .bytecodeFinalize => prog.logSize
  have hmem : (⟨.boundary b, o.point.take κ, o.boundary b⟩ : ColumnClaim) ∈ o.claims prog l := by
    unfold Output.claims
    exact List.mem_map.mpr ⟨b, hb, rfl⟩
  have he := hc _ hmem
  change o.boundary b = boundaryValue q l (o.point.take κ) b at he
  refine he.trans ?_
  cases b with
  | memory j =>
    dsimp only [boundaryValue, κ]
    apply mle_take
  | memoryFinalize =>
    dsimp only [boundaryValue, κ]
    apply mle_take
  | bytecodeFinalize =>
    dsimp only [boundaryValue, κ]
    apply mle_take
/-- True boundary columns and table debts recover all three final leaf claims. -/
theorem terminal_prover_preserving (prog : Program) (l : Layout) (q₀ : Stack prog)
    (α : Fin 4 → E) (β : E) (c : GrandProduct.Claim) (active : Bool) :
    (Retained.extractor q₀ (show Retained.Labels (Stack prog) terminalProtocol.tree from
      ⟨leafRelation l α β c active, fun vals ↦ Terminal l (output prog l α β c vals active)⟩)).IsProverPreserving
      terminalProtocol.roles := by
  refine ⟨?_, fun _ ↦ trivial⟩
  intro vals _ q known
  change Stack prog at q
  change q = q₀ ∧ Terminal l (output prog l α β c vals active) q at known
  obtain ⟨same, ha, hf, hz, riders, columns, debts⟩ := known
  have hvals : vals = boundaryValue q l c.point := boundary_claim_values l q (output prog l α β c vals active) columns
  change q = q₀ ∧ leafRelation l α β c active q
  refine ⟨same, ha, hf, ⟨hz, ?_⟩, riders⟩
  intro side
  rw [show GrandProduct.level (l.busDepth prog) (l.busDepth prog) (leaves l α β q) side =
    leaves l α β q side from funext (GrandProduct.level_full (l.busDepth prog) (leaves l α β q) side)]
  rw [leaf_decomposition l q hf α β c.point hz side]
  have hd := debts side
  change c.values side - publicPart prog l α β c.point vals side = _ at hd
  rw [hvals] at hd
  exact sub_eq_iff_eq_add.mp hd |>.trans (add_comm _ _)
/-- The Keccak table's committed layout makes the bus descent nonempty. -/
theorem layers_ne_nil (l : Layout) (prog : Program) : GrandProduct.layers (l.busDepth prog) ≠ [] := by
  intro he
  have hz := GrandProduct.layers_sum (l.busDepth prog)
  rw [he, List.sum_nil] at hz
  have hh := l.height_le_maxHeight 5
  have hb := maxHeight_le_depth l prog
  have h9 : 9 ≤ l.height 5 := by
    change 9 ≤ max 9 _
    exact le_max_left _ _
  omega
/-- The shared bus root and nonzero count root preserve the post-fingerprint relation. -/
theorem roots_prover_preserving (prog : Program) (l : Layout) (q₀ : Stack prog)
    (α : Fin 4 → E) (β : E) (roots : E × E) (q : Stack prog)
    (known : q = q₀ ∧ Retained.input
      (GrandProduct.labels l (l.busDepth prog) (leaves l α β) terminalProtocol
        (fun c active ↦ ⟨leafRelation l α β c active, fun vals ↦ Terminal l (output prog l α β c vals active)⟩)
        (GrandProduct.layers (l.busDepth prog)) 0 ⟨[], ![roots.1, roots.1, roots.2]⟩
        (decide (roots.2 ≠ 0))) q) :
    q = q₀ ∧ afterFingerprint l α β q := by
  have hn := layers_ne_nil l prog
  cases he : GrandProduct.layers (l.busDepth prog) with
  | nil => exact (hn he).elim
  | cons ρ rest =>
    rw [he] at known
    change q = q₀ ∧ GrandProduct.layerRelation l (l.busDepth prog) 0 (leaves l α β)
      ⟨[], ![roots.1, roots.1, roots.2]⟩ (decide (roots.2 ≠ 0)) q at known
    obtain ⟨same, ha, hf, hr, _, values⟩ := known
    have hvalue (s : Fin 3) : (![roots.1, roots.1, roots.2] : Fin 3 → E) s =
        ∏ i : Fin (2 ^ l.busDepth prog), leaves l α β q s i.val := by
      have h := values s
      rw [GrandProduct.mle_zero] at h
      simpa only [GrandProduct.level, Nat.sub_zero, zero_mul, zero_add] using h
    have h0 := hvalue 0
    have h1 := hvalue 1
    have h2 := hvalue 2
    change roots.1 = _ at h0 h1
    change roots.2 = _ at h2
    have hn : (∏ i : Fin (2 ^ l.busDepth prog), leaves l α β q 2 i.val) ≠ 0 := by
      rw [← h2]
      exact of_decide_eq_true ha
    exact ⟨same, hf, countRoot_nonzero l q hf α β hn, hr, h0.symm.trans h1⟩

/-- Prover messages cannot create knowledge under the named identity maps. -/
theorem prover_preserving (prog : Program) (l : Layout) (q₀ : Stack prog) :
    (extractor prog l q₀).IsProverPreserving (protocol prog l).roles := by
  refine ⟨?_, fun ab ↦ ⟨?_, ?_⟩⟩
  · intro ab impossible
    cases impossible
  · intro roots _ q known
    exact roots_prover_preserving prog l q₀ ab.1 ab.2 roots q known
  · intro roots
    apply GrandProduct.labels_prover_preserving l q₀ (l.busDepth prog) (leaves l ab.1 ab.2)
      terminalProtocol
      (fun c active ↦ ⟨leafRelation l ab.1 ab.2 c active, fun vals ↦ Terminal l (output prog l ab.1 ab.2 c vals active)⟩)
      (maxHeight_le_depth l prog)
    · intro c good q
      rfl
    · intro c good hc
      exact terminal_prover_preserving prog l q₀ ab.1 ab.2 c good
    · rfl
    · simp only [GrandProduct.layers_sum, Nat.zero_add]


/-- All authored prefixes satisfy the fingerprint, combiner, normalized-round, and interpolation bounds. -/
theorem locally_bounded (prog : Program) (l : Layout) (q₀ : Stack prog) :
    (extractor prog l q₀).IsLocallyBounded (protocol prog l).roles (challenges prog l) := by
  constructor
  · rw [_root_.RoundByRound.GameFamily.isBounded_iff]
    intro _ _
    exact fingerprint_local_le prog l q₀
  · intro ab roots
    apply GrandProduct.labels_locally_bounded l q₀ (l.busDepth prog) (leaves l ab.1 ab.2)
      terminalProtocol
      (fun c active ↦ ⟨leafRelation l ab.1 ab.2 c active, fun vals ↦
        Terminal l (output prog l ab.1 ab.2 c vals active)⟩)
      ⟨PUnit.unit, fun _ ↦ PUnit.unit⟩ (maxHeight_le_depth l prog)
    · intro c good q
      rfl
    · intro c good hc vals
      trivial
    · exact GrandProduct.mem_layers (l.busDepth prog)
    · rfl
    · simp only [GrandProduct.layers_sum, Nat.zero_add]

/-- Bus knowledge certificate, retaining the fixed logical committed stack. -/
noncomputable def certificate (prog : Program) (l : Layout) (q₀ : Stack prog) :
    KnowledgeCertificate (protocol prog l).tree (protocol prog l).roles
      (Retained.state q₀ (Input l)) where
  extractor := extractor prog l q₀
  challenges := challenges prog l
  prover_preserving := prover_preserving prog l q₀
  local_bound := locally_bounded prog l q₀

/-- Fingerprint plus all GKR local errors, with riders charged on the same GKR coordinates. -/
noncomputable def error (prog : Program) (l : Layout) : ENNReal :=
  overE (4 * 2 ^ l.busDepth prog +
    GrandProduct.errorNumerator (GrandProduct.layers (l.busDepth prog)) 0)

/-- The bus schedule charges exactly the fingerprint and product-tree error numerators. -/
theorem challenges_budget (prog : Program) (l : Layout) :
    Retained.Budget (protocol prog l).roles (challenges prog l) (error prog l) := by
  refine ⟨overE (GrandProduct.errorNumerator (GrandProduct.layers (l.busDepth prog)) 0),
    le_of_eq ?_, ?_⟩
  · simp only [challenges, error, overE_add]
  · intro ab roots
    have h := GrandProduct.challenges_budget terminalProtocol
      ⟨PUnit.unit, fun _ ↦ PUnit.unit⟩ 0 (by intro vals; trivial)
      (GrandProduct.layers (l.busDepth prog)) 0 ⟨[], ![roots.1, roots.1, roots.2]⟩
    simpa only [add_zero, challenges] using h

/-- Bus extraction failure against every adaptive prover, with private coins fixed. -/
theorem knowledgeSoundness (prog : Program) (l : Layout) (q₀ : Stack prog)
    (prover : Retained.Strategy (protocol prog l).tree (protocol prog l).roles) :
    Pr{let path ← Retained.play (protocol prog l).roles (challenges prog l) prover}[
      Retained.Failure (extractor prog l q₀) path] ≤ error prog l :=
  Retained.failure_le (extractor prog l q₀) (protocol prog l).roles (challenges prog l)
    (prover_preserving prog l q₀) (locally_bounded prog l q₀) (error prog l)
    (challenges_budget prog l) prover

/-- Unequal natural-multiplicity bus multisets cannot yield a true leaf-decomposition endpoint except with the fingerprint and GKR errors. The table phase and PCS discharge that endpoint. -/
theorem unbalanced_acceptance_le (prog : Program) (l : Layout) (q₀ : Stack prog)
    (hne : ¬ q₀.execution.bus.Balanced)
    (prover : Retained.Strategy (protocol prog l).tree (protocol prog l).roles) :
    Pr{let path ← Retained.play (protocol prog l).roles (challenges prog l) prover}[
      ∃ w : ((extractor prog l q₀).terminalState path).Witness,
        ((extractor prog l q₀).terminalState path).holds w] ≤ error prog l := by
  apply le_trans (prEvent_mono _ _ (Retained.Failure (extractor prog l q₀)) ?_)
  · exact knowledgeSoundness prog l q₀ prover
  · rintro path ⟨w, hw⟩
    refine ⟨w, hw, ?_⟩
    change ¬ (_ = q₀ ∧ Input l _)
    rintro ⟨same, input⟩
    have balanced := input.2.1
    rw [same] at balanced
    exact hne balanced

end LeanVmSecurity.Protocol.Bus
