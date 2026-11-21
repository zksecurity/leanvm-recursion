/-
  Recursion.NodeExtractor.KeccakCost

  The price of the verifier's Keccak reduction, compiled.
-/

module

public import Recursion.NodeExtractor.KeccakC
public import Recursion.NodeExtractor.TableCost

/-!
# The price of the Keccak reduction

On states of the invariant (`Inv L`), and claims of the reduction's shape (`ClaimOk`: at most
`24` instance weights, at most `40` coordinates and `1600` position weights):

* the reduction's tables: the transpose (`transposeDC_cost`), an opening's weights
  (`slotWeightsDC_cost`), a layer's weights (`layerWeightsDC_cost`), the projection, the flips and
  the instance weights (`projectedDC_cost`, `iotaDC_cost`, `instanceWeightsDC_cost`);
* a layer and the layers (`keccakLayerPrice`, `keccakLayersSC_cost`);
* **the Keccak phase** (`keccakPhasePrice`, `keccakPhaseSC_cost`).
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Cost.Library LeanVM.Parameters
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable (P : MachineProgram)

/-! ## The tables -/

theorem bitAtC_cost (hP : Includes P bitAtC.costDeps) (n i : ℕ) (hn : n < 2 ^ 64) (hi : i < 64) :
    machineCost P bitAtC.costIdx [encodeValue n, encodeValue i] ≤ 9 := by
  rw [bitAtC.costEq P hP]
  have h2 : 2 ^ i < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hi
  have hd : n / 2 ^ i < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hn
  rw [Nat.one_shiftLeft, limbs_of_lt h2, limbs_of_lt hd, limbs_of_lt hn,
    limbs_of_lt (show n / 2 ^ i % 2 < 2 ^ 64 by omega), limbs_of_lt (show i < 2 ^ 64 by omega)]
  simp

theorem keccakPi_lt {i : ℕ} (hi : i < 25) : keccakPi i < 25 := by
  unfold keccakPi; omega

theorem rhoPiDstC_cost (hP : Includes P rhoPiDstC.costDeps) (p : ℕ) (hp : p < 1600) :
    machineCost P rhoPiDstC.costIdx [encodeValue p] ≤ 520 := by
  rw [rhoPiDstC.costEq P hP, keccakPi_cost P (by includes) _ (by omega),
    Auto.LeanVM.Parameters.keccakRho.c288.costEq P (by includes)]
  have := getD_cost_idx P (by includes) keccakRho (p / 64) 0 (by omega)
  have hr := keccakRho_getD_le (p / 64)
  have hpi := keccakPi_lt (show p / 64 < 25 by omega)
  simp (disch := omega) only [limbs_of_lt, max_self]
  omega

theorem transposeDC_cost (hP : Includes P transposeDC.costDeps) (w : List E)
    (hw : w.length ≤ 2048) : machineCost P transposeDC.costIdx [encodeValue w] ≤ 3000000 := by
  rw [transposeDC.costEq P hP]
  have r1 := rangeLoop_cost P (by includes) 1600 [] (by norm_num)
  have r2 := rangeLoop_cost P (by includes) 5 [] (by norm_num)
  have r3 := rangeLoop_cost P (by includes) 25 [] (by norm_num)
  have m1 := map_cost P (by includes) (fun p ↦ w.toArray.getD (KeccakGkr.rhoPiDst p) 0)
    (.closure transposeDC.lam0.costIdx [encodeValue w.toArray])
    (fun x ↦ RunsApp.of_spec (transposeDC.lam0.costSpec P (by includes) w.toArray x)) 540
    (List.range 1600) (fun p hp ↦ by
      rw [appCost_fn, List.cons_append, List.nil_append, transposeDC.lam0.costEq P (by includes)]
      have := rhoPiDstC_cost P (by includes) p (List.mem_range.1 hp)
      simp only [List.length_cons, List.length_nil]
      omega)
  set A := ((List.range 1600).map fun p ↦ w.toArray.getD (KeccakGkr.rhoPiDst p) 0).toArray
  have m2 := map_cost P (by includes) _ (.closure transposeDC.lam1.costIdx [encodeValue A,
      encodeValue w.toArray])
    (fun x ↦ RunsApp.of_spec (transposeDC.lam1.costSpec P (by includes) A w.toArray x)) 50000
    (List.range 5) (fun x hx ↦ by
      have hx := List.mem_range.1 hx
      rw [appCost_fn, List.cons_append, List.cons_append, List.nil_append,
        transposeDC.lam1.costEq P (by includes)]
      have r4 := rangeLoop_cost P (by includes) 64 [] (by norm_num)
      have m3 := map_cost P (by includes) _ (.closure transposeDC.lam1.lam0.costIdx [encodeValue A,
          encodeValue x])
        (fun z ↦ RunsApp.of_spec (transposeDC.lam1.lam0.costSpec P (by includes) A x z)) 700
        (List.range 64) (fun z hz ↦ by
          have hz := List.mem_range.1 hz
          rw [appCost_fn, List.cons_append, List.cons_append, List.nil_append,
            transposeDC.lam1.lam0.costEq P (by includes)]
          have r5 := rangeLoop_cost P (by includes) 5 [] (by norm_num)
          have m4 := map_cost P (by includes) _ (.closure transposeDC.lam1.lam0.lam0.costIdx
              [encodeValue A, encodeValue x, encodeValue z])
            (fun y ↦ RunsApp.of_spec (transposeDC.lam1.lam0.lam0.costSpec P (by includes) A x z y)) 30
            (List.range 5) (fun y hy ↦ by
              have hy := List.mem_range.1 hy
              rw [appCost_fn, List.cons_append, List.cons_append, List.cons_append, List.nil_append,
                transposeDC.lam1.lam0.lam0.costEq P (by includes)]
              simp (disch := omega) only [limbs_of_lt, max_self, List.length_cons, List.length_nil]
              omega)
          have s1 := sumEC_cost P (by includes)
            ((List.range 5).map fun y ↦ A.getD (64 * (x + 5 * y) + z) 0)
          simp only [List.length_map, List.length_range] at m4 s1
          simp only [List.length_cons, List.length_nil]
          omega)
      simp only [List.length_range] at m3
      simp only [List.length_cons, List.length_nil]
      omega)
  have f1 := flatten_map_cost P (by includes) 64 (fun x ↦ (List.range 64).map fun z ↦
    sumE ((List.range 5).map fun y ↦ A.getD (64 * (x + 5 * y) + z) 0)) (List.range 5)
    (fun x _ ↦ by simp)
  rw [KeccakGkr.flatMap_length]
  set C := ((List.range 5).flatMap fun x ↦ (List.range 64).map fun z ↦
    sumE ((List.range 5).map fun y ↦ A.getD (64 * (x + 5 * y) + z) 0)).toArray
  have m5 := map_cost P (by includes) _ (.closure transposeDC.lam2.costIdx [encodeValue C,
      encodeValue A, encodeValue w.toArray])
    (fun x ↦ RunsApp.of_spec (transposeDC.lam2.costSpec P (by includes) C A w.toArray x)) 10000
    (List.range 25) (fun lane hl ↦ by
      have hl := List.mem_range.1 hl
      rw [appCost_fn, List.cons_append, List.cons_append, List.cons_append, List.nil_append,
        transposeDC.lam2.costEq P (by includes)]
      have r4 := rangeLoop_cost P (by includes) 64 [] (by norm_num)
      have m6 := map_cost P (by includes) _ (.closure transposeDC.lam2.lam0.costIdx [encodeValue C,
          encodeValue A, encodeValue lane])
        (fun z ↦ RunsApp.of_spec (transposeDC.lam2.lam0.costSpec P (by includes) C A lane z)) 120
        (List.range 64) (fun z hz ↦ by
          have hz := List.mem_range.1 hz
          rw [appCost_fn, List.cons_append, List.cons_append, List.cons_append, List.nil_append,
            transposeDC.lam2.lam0.costEq P (by includes)]
          simp (disch := omega) only [limbs_of_lt, max_self, List.length_cons, List.length_nil]
          omega)
      simp only [List.length_range] at m6
      simp only [List.length_cons, List.length_nil]
      omega)
  have f2 := flatten_map_cost P (by includes) 64 (fun lane ↦ (List.range 64).map fun z ↦
    let own := A.getD (64 * lane + z) 0
    let next := C.getD (64 * ((lane % 5 + 1) % 5) + z) 0
    let previous := C.getD (64 * ((lane % 5 + 4) % 5) + (z + 1) % 64) 0
    let sum := own + next
    sum + previous) (List.range 25) (fun x _ ↦ by simp)
  simp only [List.length_map, List.length_range] at m1 m2 m5 f1 f2 ⊢
  omega

theorem slotWeightsDC_cost (hP : Includes P slotWeightsDC.costDeps) (segments weights : List E)
    (first count : ℕ) (hs : segments.length ≤ 2) (hf : first ≤ 2) (hc : count ≤ 2) :
    machineCost P slotWeightsDC.costIdx [encodeValue segments, encodeValue weights,
      encodeValue first, encodeValue count] ≤ weights.length + 2400000 := by
  rw [slotWeightsDC.costEq P hP]
  have r1 := rangeLoop_cost P (by includes) 64 [] (by norm_num)
  have m1 := map_cost P (by includes) _ (.closure slotWeightsDC.lam0.costIdx [encodeValue segments,
      encodeValue first, encodeValue count, encodeValue weights.toArray])
    (fun o ↦ RunsApp.of_spec (slotWeightsDC.lam0.costSpec P (by includes) segments first count
      weights.toArray o)) 36000 (List.range 64) (fun o ho ↦ by
      have ho := List.mem_range.1 ho
      rw [appCost_fn]
      simp only [List.cons_append, List.nil_append]
      rw [slotWeightsDC.lam0.costEq P (by includes)]
      have r2 := rangeLoop_cost P (by includes) 64 [] (by norm_num)
      have m2 := map_cost P (by includes) _ (.closure slotWeightsDC.lam0.lam0.costIdx
          [encodeValue segments, encodeValue first, encodeValue count, encodeValue weights.toArray,
            encodeValue o])
        (fun z ↦ RunsApp.of_spec (slotWeightsDC.lam0.lam0.costSpec P (by includes) segments first
          count weights.toArray o z)) 520 (List.range 64) (fun z hz ↦ by
          have hz := List.mem_range.1 hz
          rw [appCost_fn]
          simp only [List.cons_append, List.nil_append]
          rw [slotWeightsDC.lam0.lam0.costEq P (by includes)]
          have g := getD_cost P (by includes) segments (o / 25 - first) 0 (by omega)
          simp (disch := omega) only [limbs_of_lt, max_self, List.length_cons, List.length_nil]
          split_ifs <;> omega)
      simp only [List.length_range, List.length_cons, List.length_nil] at m2 ⊢
      omega)
  simp only [List.length_range] at m1
  omega

theorem keccakAlongC_cost (hP : Includes P keccakAlongC.costDeps) (j k : ℕ) (hj : j < 1600)
    (hk : k ≤ 4) : machineCost P keccakAlongC.costIdx [encodeValue j, encodeValue k] ≤ 30 := by
  rw [keccakAlongC.costEq P hP]
  simp (disch := omega) only [limbs_of_lt, max_self]
  omega

theorem layerWeightsDC_cost (hP : Includes P layerWeightsDC.costDeps) (eq : List E) (beta : E) :
    machineCost P layerWeightsDC.costIdx [encodeValue eq, encodeValue beta] ≤
      eq.length + 3200000 := by
  rw [layerWeightsDC.costEq P hP]
  have r1 := rangeLoop_cost P (by includes) 1600 [] (by norm_num)
  have m1 := map_cost P (by includes) _ (.closure layerWeightsDC.lam0.costIdx [encodeValue beta,
      encodeValue eq.toArray])
    (fun j ↦ RunsApp.of_spec (layerWeightsDC.lam0.costSpec P (by includes) beta eq.toArray j)) 1950
    (List.range 1600) (fun j hj ↦ by
      have hj := List.mem_range.1 hj
      rw [appCost_fn]
      simp only [List.cons_append, List.nil_append]
      rw [layerWeightsDC.lam0.costEq P (by includes)]
      have := keccakAlongC_cost P (by includes) j 4 hj le_rfl
      have := keccakAlongC_cost P (by includes) j 3 hj (by norm_num)
      simp only [List.length_cons, List.length_nil]
      omega)
  simp only [List.length_range] at m1
  omega

theorem getD_lt_of_forall {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x < B) (hB : 0 < B) (i : ℕ) :
    l.getD i 0 < B := by
  rw [List.getD_eq_getElem?_getD]
  cases h' : l[i]? with
  | none => simpa using hB
  | some x => simpa using h x (List.mem_of_getElem? h')

theorem rmfeProjectD_lt : ∀ m ∈ rmfeProjectD, m < 2 ^ 64 := by decide

theorem rmfeEmbedD_lt : ∀ m ∈ rmfeEmbedD, m < 2 ^ 64 := by decide

theorem keccakRCD_lt : ∀ m ∈ keccakRCD, m < 2 ^ 64 := by decide

theorem projectedDC_cost (hP : Includes P projectedDC.costDeps) (mu product : List E)
    (hm : mu.length ≤ 16) (hp : product.length ≤ 47) :
    machineCost P projectedDC.costIdx [encodeValue mu, encodeValue product] ≤ 250000 := by
  rw [projectedDC.costEq P hP]
  have r1 := rangeLoop_cost P (by includes) 47 [] (by norm_num)
  have m1 := map_cost P (by includes) _ (.closure projectedDC.lam0.costIdx [encodeValue mu,
      encodeValue product])
    (fun c ↦ RunsApp.of_spec (projectedDC.lam0.costSpec P (by includes) mu product c)) 3500
    (List.range 47) (fun c hc ↦ by
      have hc := List.mem_range.1 hc
      rw [appCost_fn]
      simp only [List.cons_append, List.nil_append]
      rw [projectedDC.lam0.costEq P (by includes),
        Auto.Recursion.NodeExtractor.rmfeProjectD.c1365.costEq P (by includes)]
      have z := listZipWith_le P (by includes) (fun a b ↦ (a, b))
        (.closure inducedWeightDC.lam2.costIdx [])
        (fun a b ↦ RunsApp.of_spec (inducedWeightDC.lam2.costSpec P (by includes) a b)) 5 mu rmfeProjectD
        (fun a _ b _ ↦ by
          rw [appCost_fn, List.nil_append, inducedWeightDC.lam2.costEq P (by includes)]
          simp)
      have hz : min mu.length rmfeProjectD.length ≤ 16 := le_trans (min_le_left _ _) hm
      have f := filterMap_cost P (by includes) _ (.closure projectedDC.lam0.lam0.costIdx [encodeValue c])
        (fun x ↦ RunsApp.of_spec (projectedDC.lam0.lam0.costSpec P (by includes) c x)) 22
        (mu.zip rmfeProjectD) (fun x hx ↦ by
          rw [appCost_fn]
          simp only [List.cons_append, List.nil_append]
          rw [projectedDC.lam0.lam0.costEq P (by includes)]
          obtain ⟨m, mask⟩ := x
          have hmask := rmfeProjectD_lt mask (List.of_mem_zip hx).2
          have := bitAtC_cost P (by includes) mask c hmask (by omega)
          simp only [List.length_cons, List.length_nil]
          split <;> omega)
      have hl : (mu.zip rmfeProjectD).length ≤ 16 := by
        rw [List.length_zip]; exact le_trans (min_le_left _ _) hm
      have s1 := sumEC_cost P (by includes) ((mu.zip rmfeProjectD).filterMap
        fun x ↦ Prod.casesOn x fun fst snd ↦ if bitAt snd c = true then some fst else none)
      have hf : ((mu.zip rmfeProjectD).filterMap
          fun x ↦ Prod.casesOn x fun fst snd ↦ if bitAt snd c = true then some fst else none).length ≤
            16 := le_trans (List.length_filterMap_le _ _) hl
      have g := getD_cost P (by includes) product c 0 (by omega)
      simp only [List.length_cons, List.length_nil] at s1 hf ⊢
      have : (22 + 16) * (mu.zip rmfeProjectD).length ≤ 38 * 16 := Nat.mul_le_mul_left _ hl
      omega)
  have s2 := sumEC_cost P (by includes) ((List.range 47).map fun c ↦
    let weight := sumE ((List.zip mu rmfeProjectD).filterMap fun (m, mask) ↦
      if bitAt mask c then some m else none)
    let coefficient := product.getD c 0
    weight * coefficient)
  simp only [List.length_map, List.length_range] at m1 s2 ⊢
  omega

theorem iotaDC_cost (hP : Includes P iotaDC.costDeps) (step : ℕ) (segments weights : List E)
    (hs : step < 12) (hseg : segments.length ≤ 2) :
    machineCost P iotaDC.costIdx [encodeValue step, encodeValue segments, encodeValue weights] ≤
      150000 := by
  rw [iotaDC.costEq P hP]
  have r1 := rangeLoop_cost P (by includes) 2 [] (by norm_num)
  have m1 := map_cost P (by includes) _ (.closure iotaDC.lam0.costIdx [encodeValue step,
      encodeValue segments, encodeValue weights])
    (fun g ↦ RunsApp.of_spec (iotaDC.lam0.costSpec P (by includes) step segments weights g)) 70000
    (List.range 2) (fun g hg ↦ by
      have hg := List.mem_range.1 hg
      rw [appCost_fn]
      simp only [List.cons_append, List.nil_append]
      rw [iotaDC.lam0.costEq P (by includes),
        Auto.Recursion.NodeExtractor.keccakRCD.c1368.costEq P (by includes)]
      have hc := getD_lt_of_forall keccakRCD_lt (by norm_num) (12 * (g + 1) - step - 1)
      have g1 := getD_cost_idx P (by includes) keccakRCD (12 * (g + 1) - step - 1) 0 (by omega)
      have g2 := getD_cost P (by includes) segments g 0 (by omega)
      have r2 := rangeLoop_cost P (by includes) 64 [] (by norm_num)
      have f := filterMap_cost P (by includes) _ (.closure iotaDC.lam0.lam0.costIdx [encodeValue weights,
          encodeValue (keccakRCD.getD (12 * (g + 1) - step - 1) 0)])
        (fun z ↦ RunsApp.of_spec (iotaDC.lam0.lam0.costSpec P (by includes) weights
          (keccakRCD.getD (12 * (g + 1) - step - 1) 0) z)) 1000 (List.range 64) (fun z hz ↦ by
          have hz := List.mem_range.1 hz
          rw [appCost_fn]
          simp only [List.cons_append, List.nil_append]
          rw [iotaDC.lam0.lam0.costEq P (by includes)]
          have := bitAtC_cost P (by includes) _ z hc hz
          have := getD_cost_idx P (by includes) weights z 0 (by omega)
          simp only [List.length_cons, List.length_nil]
          split <;> omega)
      have s1 := sumEC_cost P (by includes) ((List.range 64).filterMap fun z ↦
        if bitAt (keccakRCD.getD (12 * (g + 1) - step - 1) 0) z = true then some (weights.getD z 0)
          else none)
      have hf := List.length_filterMap_le (fun z ↦
        if bitAt (keccakRCD.getD (12 * (g + 1) - step - 1) 0) z = true then some (weights.getD z 0)
          else none) (List.range 64)
      simp (disch := omega) only [limbs_of_lt, max_self, List.length_cons, List.length_nil,
        List.length_range] at s1 hf f ⊢
      omega)
  have s2 := sumEC_cost P (by includes) ((List.range 2).map fun segment ↦
    let constant := keccakRCD.getD (12 * (segment + 1) - step - 1) 0
    let scale := segments.getD segment 0
    let flips := sumE ((List.range 64).filterMap fun z ↦
      if bitAt constant z then some (weights.getD z 0) else none)
    scale * flips)
  simp only [List.length_map, List.length_range] at m1 s2 ⊢
  omega

theorem length_powersFrom (base : E) : ∀ (acc : E) (n : ℕ), (powersFrom acc base n).length = n
  | _, 0 => rfl
  | acc, n + 1 => by rw [powersFrom, List.length_cons, length_powersFrom base (acc * base) n]

theorem instanceWeightsDC_cost (hP : Includes P instanceWeightsDC.costDeps) (x : E) :
    machineCost P instanceWeightsDC.costIdx [encodeValue x] ≤ 200000 := by
  rw [instanceWeightsDC.costEq P hP, Auto.Recursion.NodeExtractor.rmfeEmbedD.c1372.costEq P
    (by includes)]
  have p1 := powersC_cost P (by includes) x 24 (by norm_num)
  have hl : (powers x 24).length = 24 := by
    unfold powers; exact length_powersFrom x 1 24
  have m1 := map_cost P (by includes) _ (.closure instanceWeightsDC.lam0.costIdx
      [encodeValue (powers x 24)])
    (fun e ↦ RunsApp.of_spec (instanceWeightsDC.lam0.costSpec P (by includes) (powers x 24) e)) 11500
    rmfeEmbedD (fun e he ↦ by
      have he := rmfeEmbedD_lt e he
      rw [appCost_fn]
      simp only [List.cons_append, List.nil_append]
      rw [instanceWeightsDC.lam0.costEq P (by includes)]
      have r2 := rangeLoop_cost P (by includes) 24 [] (by norm_num)
      have f := filterMap_cost P (by includes) _ (.closure iotaDC.lam0.lam0.costIdx
          [encodeValue (powers x 24), encodeValue e])
        (fun b ↦ RunsApp.of_spec (iotaDC.lam0.lam0.costSpec P (by includes) (powers x 24) e b)) 400
        (List.range 24) (fun b hb ↦ by
          have hb := List.mem_range.1 hb
          rw [appCost_fn]
          simp only [List.cons_append, List.nil_append]
          rw [iotaDC.lam0.lam0.costEq P (by includes)]
          have := bitAtC_cost P (by includes) e b he (by omega)
          have := getD_cost_idx P (by includes) (powers x 24) b 0 (by omega)
          simp only [List.length_cons, List.length_nil]
          split <;> omega)
      have s1 := sumEC_cost P (by includes) ((List.range 24).filterMap fun b ↦
        if bitAt e b = true then some ((powers x 24).getD b 0) else none)
      have hf := List.length_filterMap_le (fun b ↦
        if bitAt e b = true then some ((powers x 24).getD b 0) else none) (List.range 24)
      simp only [List.length_cons, List.length_nil, List.length_range] at s1 hf f ⊢
      omega)
  have : rmfeEmbedD.length = 16 := rfl
  omega

theorem length_getD_le {l : List (List E)} {M : ℕ} (h : ∀ r ∈ l, r.length ≤ M) (k : ℕ) :
    (l.getD k []).length ≤ M := by
  rw [List.getD_eq_getElem?_getD]
  cases h' : l[k]? with
  | none => simp
  | some x => simpa using h x (List.mem_of_getElem? h')

theorem foldAllC_cost (hP : Includes P foldAllC.costDeps) (slot : List E) (rows : List (List E))
    (hr : rows.length ≤ 64) (hr' : ∀ r ∈ rows, r.length ≤ 64) :
    machineCost P foldAllC.costIdx [encodeValue slot, encodeValue rows] ≤
      4400011 * slot.length + 7 := by
  rw [foldAllC.costEq P hP]
  have := listFoldl_le P (by includes) _ (.closure foldAllC.lam0.costIdx [])
    (fun a b ↦ RunsApp.of_spec (foldAllC.lam0.costSpec P (by includes) a b)) 4400000
    (fun rows : List (List E) ↦ rows.length ≤ 64 ∧ ∀ r ∈ rows, r.length ≤ 64) slot rows ⟨hr, hr'⟩
    (fun acc ⟨ha, ha'⟩ c _ ↦ ⟨⟨by simp only [List.length_map, List.length_range]; omega,
      fun r hr ↦ by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
        rw [List.length_zipWith]
        exact le_trans (min_le_left _ _) (length_getD_le ha' _)⟩, by
      rw [appCost_fn]
      simp only [List.nil_append]
      rw [foldAllC.lam0.costEq P (by includes), limbs_of_lt (by omega)]
      have l1 := length_cost P (by includes) acc
      have r1 := rangeLoop_cost P (by includes) (acc.length / 2) [] (by omega)
      have m1 := map_cost P (by includes) _ (.closure foldAllC.lam0.lam0.costIdx [encodeValue acc,
          encodeValue c])
        (fun i ↦ RunsApp.of_spec (foldAllC.lam0.lam0.costSpec P (by includes) acc c i)) 135000
        (List.range (acc.length / 2)) (fun i hi ↦ by
          have hi := List.mem_range.1 hi
          rw [appCost_fn]
          simp only [List.cons_append, List.nil_append]
          rw [foldAllC.lam0.lam0.costEq P (by includes)]
          have g1 := getD_cost P (by includes) acc (2 * i) [] (by omega)
          have g2 := getD_cost P (by includes) acc (2 * i + 1) [] (by omega)
          have z := listZipWith_le P (by includes) (fun lo hi ↦ lo + c * (lo + hi))
            (.closure foldAllC.lam0.lam0.lam0.costIdx [encodeValue c])
            (fun a b ↦ RunsApp.of_spec (foldAllC.lam0.lam0.lam0.costSpec P (by includes) c a b)) 2000
            (acc.getD (2 * i) []) (acc.getD (2 * i + 1) []) (fun a _ b _ ↦ by
              rw [appCost_fn]
              simp only [List.cons_append, List.nil_append]
              rw [foldAllC.lam0.lam0.lam0.costEq P (by includes)]
              simp)
          have hz : min (acc.getD (2 * i) []).length (acc.getD (2 * i + 1) []).length ≤ 64 :=
            le_trans (min_le_left _ _) (length_getD_le ha' _)
          have : (2000 + 19) * min (acc.getD (2 * i) []).length (acc.getD (2 * i + 1) []).length ≤
              2019 * 64 := Nat.mul_le_mul_left _ hz
          simp (disch := omega) only [limbs_of_lt, max_self, List.length_cons, List.length_nil]
          omega)
      have : (135000 + 13) * (List.range (acc.length / 2)).length ≤ 135013 * 32 := by
        rw [List.length_range]; exact Nat.mul_le_mul_left _ (by omega)
      simp only [List.length_nil]
      omega⟩)
  omega

theorem keccakFirstClaimC_cost (hP : Includes P keccakFirstClaimC.costDeps)
    (inst segment lanePoint output : List E) (committed : E) (hi : inst.length ≤ 64)
    (hs : segment.length ≤ 1) (hl : lanePoint.length ≤ 5) :
    machineCost P keccakFirstClaimC.costIdx [encodeValue inst, encodeValue segment,
      encodeValue lanePoint, encodeValue output, encodeValue committed] ≤ 3700000 := by
  rw [keccakFirstClaimC.costEq P hP, show keccakBits = 1600 from rfl,
    show keccakDepth = 12 from rfl, show keccakSegments = 2 from rfl]
  have e1 := eqKernelC_cost P (by includes) lanePoint
  have e1' : lanePoint.length * (2100 * 2 ^ lanePoint.length + 40) ≤ 5 * (2100 * 32 + 40) :=
    Nat.mul_le_mul hl (by have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hl; omega)
  have e2 := eqKernelC_cost P (by includes) segment
  have e2' : segment.length * (2100 * 2 ^ segment.length + 40) ≤ 1 * (2100 * 2 + 40) :=
    Nat.mul_le_mul hs (by have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hs; omega)
  have h4 : (inst.take 4).length ≤ 4 := by rw [List.length_take]; omega
  have e3 := eqKernelC_cost P (by includes) (inst.take 4)
  have e3' : (inst.take 4).length * (2100 * 2 ^ (inst.take 4).length + 40) ≤ 4 * (2100 * 16 + 40) :=
    Nat.mul_le_mul h4 (by have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h4; omega)
  have hk : (eqKernel lanePoint).length ≤ 32 := by
    rw [length_eqKernel]; exact le_trans (Nat.pow_le_pow_right (by norm_num) hl) (by norm_num)
  have hk2 : (eqKernel segment).length ≤ 2 := by
    rw [length_eqKernel]; exact le_trans (Nat.pow_le_pow_right (by norm_num) hs) (by norm_num)
  have r1 := rangeLoop_cost P (by includes) 1600 [] (by norm_num)
  have m1 := map_cost P (by includes) _ (.closure keccakFirstClaimC.lam0.costIdx
      [encodeValue (eqKernel lanePoint)])
    (fun j ↦ RunsApp.of_spec (keccakFirstClaimC.lam0.costSpec P (by includes) (eqKernel lanePoint) j))
    1900 (List.range 1600) (fun j hj ↦ by
      have hj := List.mem_range.1 hj
      rw [appCost_fn]
      simp only [List.cons_append, List.nil_append]
      rw [keccakFirstClaimC.lam0.costEq P (by includes), Nat.one_shiftLeft]
      have g := getD_cost P (by includes) (eqKernel lanePoint) (j / 64) 0 (by omega)
      have h2 : 2 ^ (j % 64) < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (Nat.mod_lt _ (by norm_num))
      rw [limbs_of_lt h2]
      simp (disch := omega) only [limbs_of_lt, max_self, List.length_cons, List.length_nil]
      omega)
  have g2 := getD_cost P (by includes) (eqKernel segment) (2 - 1) 0 (by norm_num)
  have t1 := take_cost P (by includes) 25 (eqKernel lanePoint)
  have d1 := dotC_cost P (by includes) ((eqKernel lanePoint).take 25) output
  have d1' : min ((eqKernel lanePoint).take 25).length output.length ≤ 25 :=
    le_trans (min_le_left _ _) (by rw [List.length_take]; omega)
  have t2 := take_cost P (by includes) 4 inst
  have dr := drop_cost P (by includes) 4 inst
  have ap := append_cost P (by includes) (inst.drop 4) segment
  have hd : (inst.drop 4).length ≤ 64 := by rw [List.length_drop]; omega
  simp only [List.length_range] at m1
  rw [limbs_of_lt (by norm_num : (12 : ℕ) < 2 ^ 64), limbs_of_lt (by norm_num : (2 : ℕ) < 2 ^ 64)]
  omega

end

end Recursion.NodeExtractor
