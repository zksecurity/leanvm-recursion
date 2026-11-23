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
          first | omega | (split_ifs <;> omega))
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
        Auto.Recursion.NodeExtractor.rmfeProjectD.c1344.costEq P (by includes)]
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
        Auto.Recursion.NodeExtractor.keccakRCD.c1347.costEq P (by includes)]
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
  rw [instanceWeightsDC.costEq P hP, Auto.Recursion.NodeExtractor.rmfeEmbedD.c1351.costEq P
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

/-! ## A layer and the layers -/

/-- **A claim of the reduction's shape** at log-height `logSteps`: at most `16` instance weights,
a point of at most `logSteps - 4 + 1` coordinates, at most `1600` position weights. -/
def ClaimOk (logSteps : ℕ) (c : KeccakClaim) : Prop :=
  c.mu.length ≤ 16 ∧ c.point.length ≤ logSteps - 4 + 1 ∧ c.weights.length ≤ 1600

theorem packRoundsS_spec : ∀ (rs : List E) (value scale : E) (s : VerifierProgramState) {L : ℕ}
    {r : (E × E × List E) × VerifierProgramState}, Inv L s → packRoundsS rs value scale s = some r →
    Inv L r.2 ∧ r.1.2.2.length = rs.length
  | [], _, _, s, L, r, h, hr => by
    simp only [packRoundsS, Option.some.injEq] at hr; subst hr; exact ⟨h, rfl⟩
  | x :: rs, value, scale, s, L, r, h, hr => by
    simp only [packRoundsS] at hr
    rcases h1 : roundEqS 3 value x s with _ | ⟨message, s1⟩
    · simp [h1] at hr
    simp only [h1] at hr
    have i1 := roundEqS_inv h h1
    obtain ⟨i2, -⟩ := sampleS_inv i1
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
    obtain ⟨i3, l3⟩ := packRoundsS_spec rs _ _ _ i2 ht
    exact ⟨i3, by simp [l3]⟩

/-- **The pack and segment rounds** over `k` coordinates. -/
def packRoundsPrice (k : ℕ) : ℕ := k * (roundPrice 3 + sampleSPrice + 5200) + 17

theorem packRoundsSC_cost (hP : Includes P packRoundsSC.costDeps) :
    ∀ (rs : List E) (value scale : E) (s : VerifierProgramState) {L : ℕ}, Inv L s →
      machineCost P packRoundsSC.costIdx [encodeValue rs, encodeValue value, encodeValue scale,
        encodeValue s] ≤ packRoundsPrice rs.length
  | [], _, _, _, _, _ => by rw [packRoundsSC.costEq_nil P hP]; unfold packRoundsPrice; omega
  | x :: rs, value, scale, s, L, h => by
    rw [packRoundsSC.costEq_cons P hP]
    have c1 := roundEqSC_cost P (by includes) 3 value x s (by norm_num) h.1
    have e : (rs.length + 1) * (roundPrice 3 + sampleSPrice + 5200) =
        rs.length * (roundPrice 3 + sampleSPrice + 5200) + (roundPrice 3 + sampleSPrice + 5200) := by
      ring
    unfold packRoundsPrice
    simp only [List.length_cons]
    rcases h1 : roundEqS 3 value x s with _ | ⟨message, s1⟩
    · simp only; omega
    simp only
    have i1 := roundEqS_inv h h1
    have l1 : message.length = 3 := by
      unfold roundEqS at h1
      obtain ⟨t, ht, ht'⟩ := Option.map_eq_some_iff.1 h1
      have := readNS_length _ _ ht
      simp only [Prod.mk.injEq] at ht'
      rw [← ht'.1, List.length_cons, this]
    have c2 := sampleSC_cost P (by includes) s1 i1.1
    rcases h2 : sampleS s1 with ⟨c, s2⟩
    obtain ⟨i2, -⟩ := sampleS_inv i1
    rw [h2] at i2
    simp only
    have c3 := polyEvalC_cost P (by includes) message c
    have c4 := packRoundsSC_cost hP rs ((1 + x + c) * polyEval message c) (scale * (1 + x + c)) s2 i2
    have c5 := optionMap_cost P (by includes) _ (.closure packRoundsSC.lam0.costIdx [encodeValue c])
      (fun r ↦ RunsApp.of_spec (packRoundsSC.lam0.costSpec P (by includes) c r)) 40
      (packRoundsS rs ((1 + x + c) * polyEval message c) (scale * (1 + x + c)) s2) (fun r _ ↦ by
        simp only [appCost_fn, List.cons_append, List.nil_append]
        rw [packRoundsSC.lam0.costEq P (by includes)]
        norm_num)
    unfold packRoundsPrice at c4
    rw [l1] at c3
    omega

theorem length_transposeD (w : List E) : (transposeD w).length = 1600 := by
  rw [transposeD_eq, KeccakGkr.keccakLinearTranspose_length]

theorem length_instanceWeightsD (x : E) : (instanceWeightsD x).length = 16 := by
  simp [instanceWeightsD, rmfeEmbedD]

theorem keccakLayerS_spec (logSteps step : ℕ) (claim : KeccakClaim) {L : ℕ}
    {s : VerifierProgramState} (h : Inv L s) {r : KeccakClaim × VerifierProgramState}
    (hr : keccakLayerS logSteps step claim s = some r) :
    Inv L r.2 ∧ r.1.mu.length = 16 ∧ r.1.point.length = claim.point.length ∧
      r.1.weights.length = 1600 := by
  unfold keccakLayerS at hr
  rcases h1 : readNS 47 s with _ | ⟨product, s1⟩
  · simp [h1] at hr
  simp only [h1] at hr
  obtain ⟨i1, -⟩ := readNS_inv _ h h1
  split at hr
  · rcases h2 : sampleS s1 with ⟨sv, s2⟩
    obtain ⟨i2, -⟩ := sampleS_inv i1
    rw [h2] at i2
    simp only [h2] at hr
    rcases h3 : packRoundsS claim.point (polyEval product sv) 1 s2 with _ | ⟨⟨value, scale, point⟩, s3⟩
    · simp [h3] at hr
    simp only [h3] at hr
    obtain ⟨i3, l3⟩ := packRoundsS_spec _ _ _ _ i2 h3
    split at hr
    · simp at hr
    rename_i lp v' s4 h4
    obtain ⟨i4, -⟩ := sumcheckS_spec _ _ _ _ i3 h4
    rcases h5 : readNS 3 s4 with _ | ⟨t, s5⟩
    · simp [h5] at hr
    simp only [h5] at hr
    obtain ⟨i5, -⟩ := readNS_inv _ i4 h5
    split at hr
    · rcases h6 : sampleS s5 with ⟨beta, s6⟩
      obtain ⟨i6, -⟩ := sampleS_inv i5
      rw [h6] at i6
      simp only [h6, Option.some.injEq] at hr
      subst hr
      exact ⟨i6, length_instanceWeightsD _, l3, length_transposeD _⟩
    · simp at hr
  · simp at hr

/-- **A layer** at a log-height of at most `T`. -/
def keccakLayerPrice (T : ℕ) : ℕ :=
  (readSPrice + 60) * 50 + 2 * sampleSPrice + packRoundsPrice (T + 1) + sumcheckPrice 4 11 + 15 * T +
    11 * (2100 * 2048 + 40) + 9000000

theorem keccakLayerSC_cost (hP : Includes P keccakLayerSC.costDeps) (logSteps step : ℕ)
    (claim : KeccakClaim) (s : VerifierProgramState) {L T : ℕ} (h : Inv L s) (hT : logSteps ≤ T)
    (hT' : T < 2 ^ 32) (hst : step < 12) (hc : ClaimOk logSteps claim) :
    machineCost P keccakLayerSC.costIdx [encodeValue logSteps, encodeValue step, encodeValue claim,
      encodeValue s] ≤ keccakLayerPrice T := by
  obtain ⟨hmu, hpt, hw⟩ := hc
  rw [keccakLayerSC.costEq P hP, limbs_of_lt (by omega : logSteps < 2 ^ 64)]
  have c1 := readNS_cost P (by includes) 47 s (by norm_num) h.1
  have hd : (claim.point.drop (logSteps - 4)).length ≤ 1 := by rw [List.length_drop]; omega
  have hseg : (eqKernel (claim.point.drop (logSteps - 4))).length ≤ 2 := by
    rw [length_eqKernel]; exact le_trans (Nat.pow_le_pow_right (by norm_num) hd) (by norm_num)
  have c3 := drop_cost P (by includes) (logSteps - 4) claim.point (by omega)
  have c4 := eqKernelC_cost P (by includes) (claim.point.drop (logSteps - 4))
  have c4' : (claim.point.drop (logSteps - 4)).length *
      (2100 * 2 ^ (claim.point.drop (logSteps - 4)).length + 40) ≤ 1 * (2100 * 2 + 40) :=
    Nat.mul_le_mul hd (by have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hd; omega)
  have c5 := iotaDC_cost P (by includes) step _ claim.weights hst hseg
  have c6 := sumEC_cost P (by includes) claim.mu
  have hpk : packRoundsPrice claim.point.length ≤ packRoundsPrice (T + 1) := by
    unfold packRoundsPrice; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
  unfold keccakLayerPrice
  rcases h1 : readNS 47 s with _ | ⟨product, s1⟩
  · simp only
    omega
  simp only
  obtain ⟨i1, -⟩ := readNS_inv _ h h1
  have l1 := readNS_length _ _ h1
  simp only at l1
  have c2 := projectedDC_cost P (by includes) claim.mu product hmu (by omega)
  have c7 := sampleSC_cost P (by includes) s1 i1.1
  rcases h2 : sampleS s1 with ⟨sv, s2⟩
  obtain ⟨i2, -⟩ := sampleS_inv i1
  rw [h2] at i2
  have c8 := instanceWeightsDC_cost P (by includes) sv
  have c9 := sumEC_cost P (by includes) (instanceWeightsD sv)
  rw [length_instanceWeightsD] at c9
  have c10 := polyEvalC_cost P (by includes) product sv
  have c11 := packRoundsSC_cost P (by includes) claim.point (polyEval product sv) 1 s2 i2
  have c12 := replicate_cost P (by includes) (none : Option E) 11 (by norm_num)
  by_cases hc1 : projectedD claim.mu product +
      iotaD step (eqKernel (List.drop (logSteps - 4) claim.point)) claim.weights * sumE claim.mu =
        claim.value
  · simp only [hc1, ↓reduceIte]
    rcases h3 : packRoundsS claim.point (polyEval product sv) 1 s2 with _ | ⟨⟨value, scale, point⟩, s3⟩
    · simp only; omega
    simp only
    obtain ⟨i3, -⟩ := packRoundsS_spec _ _ _ _ i2 h3
    have c13 := sumcheckSC_cost P (by includes) 4 (by norm_num) (by norm_num)
      (List.replicate 11 none) value s3 i3
    rw [List.length_replicate] at c13
    rcases h4 : sumcheckS value 4 (List.replicate 11 none) s3 with _ | ⟨⟨lp, v'⟩, s4⟩
    · simp only; omega
    simp only
    obtain ⟨i4, l4⟩ := sumcheckS_spec _ _ _ _ i3 h4
    simp only [List.length_replicate] at l4
    have c14 := readNS_cost P (by includes) 3 s4 (by norm_num) i4.1
    rcases h5 : readNS 3 s4 with _ | ⟨t, s5⟩
    · simp only; omega
    simp only
    obtain ⟨i5, -⟩ := readNS_inv _ i4 h5
    have l5 := readNS_length _ _ h5
    simp only at l5
    have c15 := eqKernelC_cost P (by includes) lp
    rw [l4] at c15
    have g0 := getD_cost P (by includes) t 0 0 (by norm_num)
    have g1 := getD_cost P (by includes) t 1 0 (by norm_num)
    have g2 := getD_cost P (by includes) t 2 0 (by norm_num)
    have c16 := take_cost P (by includes) 1600 (eqKernel lp)
    have c17 := dotC_cost P (by includes) ((eqKernel lp).take 1600) claim.weights
    have c17' : min ((eqKernel lp).take 1600).length claim.weights.length ≤ 1600 :=
      le_trans (min_le_right _ _) hw
    have c18 := sampleSC_cost P (by includes) s5 i5.1
    have hk : (eqKernel lp).length = 2048 := by rw [length_eqKernel, l4]; norm_num
    have c19 := layerWeightsDC_cost P (by includes) (eqKernel lp) (sampleS s5).1
    have c20 := transposeDC_cost P (by includes) (layerWeightsD (eqKernel lp) (sampleS s5).1)
      (by simp [layerWeightsD])
    split_ifs <;> omega
  · simp only [hc1, ↓reduceIte]
    split_ifs <;> omega

theorem keccakLayersS_spec (logSteps : ℕ) : ∀ (steps : List ℕ) (claim : KeccakClaim)
    (s : VerifierProgramState) {L : ℕ} {r : KeccakClaim × VerifierProgramState}, Inv L s →
    ClaimOk logSteps claim → keccakLayersS logSteps steps claim s = some r →
    Inv L r.2 ∧ ClaimOk logSteps r.1 ∧ r.1.mu.length = (if steps = [] then claim.mu.length else 16)
  | [], _, _, L, r, h, hc, hr => by
    simp only [keccakLayersS, Option.some.injEq] at hr; subst hr; exact ⟨h, hc, by simp⟩
  | step :: steps, claim, s, L, r, h, hc, hr => by
    simp only [keccakLayersS] at hr
    rcases h1 : keccakLayerS logSteps step claim s with _ | ⟨claim', s1⟩
    · simp [h1] at hr
    simp only [h1] at hr
    obtain ⟨i1, l1, l2, l3⟩ := keccakLayerS_spec logSteps step claim h h1
    have hc' : ClaimOk logSteps claim' := ⟨by simp only at l1; omega,
      by simp only at l2; rw [l2]; exact hc.2.1, by simp only at l3; omega⟩
    obtain ⟨i2, c2, m2⟩ := keccakLayersS_spec logSteps steps claim' s1 i1 hc' hr
    refine ⟨i2, c2, ?_⟩
    simp only [reduceCtorEq, ↓reduceIte] at m2 ⊢
    split at m2 <;> simp_all

theorem keccakLayersSC_cost (hP : Includes P keccakLayersSC.costDeps) (logSteps : ℕ) {T : ℕ}
    (hT : logSteps ≤ T) (hT' : T < 2 ^ 32) :
    ∀ (steps : List ℕ) (claim : KeccakClaim) (s : VerifierProgramState) {L : ℕ}, Inv L s →
      (∀ st ∈ steps, st < 12) → ClaimOk logSteps claim →
      machineCost P keccakLayersSC.costIdx [encodeValue logSteps, encodeValue steps,
        encodeValue claim, encodeValue s] ≤ steps.length * (keccakLayerPrice T + 20) + 13
  | [], _, _, _, _, _, _ => by rw [keccakLayersSC.costEq_nil P hP]; omega
  | step :: steps, claim, s, L, h, hs, hc => by
    rw [keccakLayersSC.costEq_cons P hP]
    have c1 := keccakLayerSC_cost P (by includes) logSteps step claim s h hT hT'
      (hs _ List.mem_cons_self) hc
    have e : (steps.length + 1) * (keccakLayerPrice T + 20) =
        steps.length * (keccakLayerPrice T + 20) + (keccakLayerPrice T + 20) := by ring
    simp only [List.length_cons]
    rcases h1 : keccakLayerS logSteps step claim s with _ | ⟨claim', s1⟩
    · simp only; omega
    simp only
    obtain ⟨i1, l1, l2, l3⟩ := keccakLayerS_spec logSteps step claim h h1
    have hc' : ClaimOk logSteps claim' := ⟨by simp only at l1; omega,
      by simp only at l2; rw [l2]; exact hc.2.1, by simp only at l3; omega⟩
    have c2 := keccakLayersSC_cost hP logSteps hT hT' steps claim' s1 i1
      (fun st hst ↦ hs st (List.mem_cons_of_mem _ hst)) hc'
    omega

theorem length_slotWeightsD (segments weights : List E) (first count : ℕ) :
    (slotWeightsD segments weights first count).length = 64 := by
  simp [slotWeightsD]

theorem slotWeightsD_rows (segments weights : List E) (first count : ℕ) :
    ∀ r ∈ slotWeightsD segments weights first count, r.length ≤ 64 := by
  intro r hr
  simp only [slotWeightsD, List.mem_map, List.mem_range] at hr
  obtain ⟨o, -, rfl⟩ := hr
  simp

/-- **An opening of `q_keccak`**: the slot's sumcheck and the folded weights. -/
def keccakOpenPrice (T : ℕ) : ℕ := sumcheckPrice 3 6 + 15 * T + 60000000

theorem keccakOpenSC_cost (hP : Includes P keccakOpenSC.costDeps) (logSteps : ℕ)
    (claim : KeccakClaim) (first count : ℕ) (value : E) (s : VerifierProgramState) {L T : ℕ}
    (h : Inv L s) (hT : logSteps ≤ T) (hT' : T < 2 ^ 32) (hf : first ≤ 2) (hcnt : count ≤ 2)
    (hc : ClaimOk logSteps claim) :
    machineCost P keccakOpenSC.costIdx [encodeValue logSteps, encodeValue claim, encodeValue first,
      encodeValue count, encodeValue value, encodeValue s] ≤ keccakOpenPrice T := by
  obtain ⟨-, hpt, hw⟩ := hc
  rw [keccakOpenSC.costEq P hP]
  have c0 := replicate_cost P (by includes) (none : Option E) 6 (by norm_num)
  have c1 := sumcheckSC_cost P (by includes) 3 (by norm_num) (by norm_num) (List.replicate 6 none)
    value s h
  rw [List.length_replicate] at c1
  unfold keccakOpenPrice
  rcases h1 : sumcheckS value 3 (List.replicate 6 none) s with _ | ⟨⟨slot, v⟩, s1⟩
  · simp only; omega
  simp only
  obtain ⟨-, l1⟩ := sumcheckS_spec _ _ _ _ h h1
  simp only [List.length_replicate] at l1
  have hd : (claim.point.drop (logSteps - 4)).length ≤ 1 := by rw [List.length_drop]; omega
  have hseg : (eqKernel (claim.point.drop (logSteps - 4))).length ≤ 2 := by
    rw [length_eqKernel]; exact le_trans (Nat.pow_le_pow_right (by norm_num) hd) (by norm_num)
  have c3 := drop_cost P (by includes) (logSteps - 4) claim.point (by omega)
  have c4 := eqKernelC_cost P (by includes) (claim.point.drop (logSteps - 4))
  have c4' : (claim.point.drop (logSteps - 4)).length *
      (2100 * 2 ^ (claim.point.drop (logSteps - 4)).length + 40) ≤ 1 * (2100 * 2 + 40) :=
    Nat.mul_le_mul hd (by have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hd; omega)
  have c5 := slotWeightsDC_cost P (by includes) _ claim.weights first count hseg hf hcnt
  have c6 := foldAllC_cost P (by includes) slot
    (slotWeightsD (eqKernel (claim.point.drop (logSteps - 4))) claim.weights first count)
    (by rw [length_slotWeightsD]) (slotWeightsD_rows _ _ _ _)
  rw [l1] at c6
  rw [limbs_of_lt (by omega : logSteps < 2 ^ 64)]
  cases KeccakGkr.foldAll slot
    (slotWeightsD (eqKernel (claim.point.drop (logSteps - 4))) claim.weights first count) <;>
    simp only <;> omega

theorem listBeqN_cost (hP : Includes P Auto.List.beq.c1368.costDeps) :
    ∀ (a b : List ℕ), (∀ x ∈ a, x < 2 ^ 64) → (∀ x ∈ b, x < 2 ^ 64) →
      machineCost P Auto.List.beq.c1368.costIdx [encodeValue a, encodeValue b] ≤ 20 * a.length + 10
  | [], b, _, _ => by rw [Auto.List.beq.c1368.costEq_nil P hP]; cases b <;> simp
  | x :: a, b, ha, hb => by
    rw [Auto.List.beq.c1368.costEq_cons P hP]
    cases b with
    | nil => simp only [List.length_cons]; omega
    | cons y b =>
      simp only [List.length_cons]
      rw [limbs_of_lt (ha x List.mem_cons_self), limbs_of_lt (hb y List.mem_cons_self), max_self]
      have := listBeqN_cost hP a b (fun z hz ↦ ha z (List.mem_cons_of_mem _ hz))
        (fun z hz ↦ hb z (List.mem_cons_of_mem _ hz))
      split_ifs <;> omega

theorem listBeqE_cost (hP : Includes P Auto.List.beq.c1371.costDeps) :
    ∀ (a b : List E), machineCost P Auto.List.beq.c1371.costIdx [encodeValue a, encodeValue b] ≤
      30 * a.length + 10
  | [], b => by rw [Auto.List.beq.c1371.costEq_nil P hP]; cases b <;> simp
  | x :: a, b => by
    rw [Auto.List.beq.c1371.costEq_cons P hP]
    cases b with
    | nil => simp only [List.length_cons]; omega
    | cons y b =>
      simp only [List.length_cons]
      have := listBeqE_cost hP a b
      split_ifs <;> omega

/-! ## The reduction and the phase -/

/-- **The Keccak reduction** at a log-height of at most `T`. -/
def verifyKeccakPrice (T : ℕ) : ℕ :=
  12 * (keccakLayerPrice T + 20) + 2 * keccakOpenPrice T + sumcheckPrice 3 4 +
    (readSPrice + 60) * 70 + 7 * (sampleSPrice + 30) + 100 * T + 5000000

theorem verifyKeccakSC_cost (hP : Includes P verifyKeccakSC.costDeps) (logSteps : ℕ)
    (inst output : List E) (s : VerifierProgramState) {L T : ℕ} (h : Inv L s) (hT : logSteps ≤ T)
    (hT64 : T ≤ 64) (hi : inst.length ≤ logSteps) :
    machineCost P verifyKeccakSC.costIdx [encodeValue logSteps, encodeValue inst,
      encodeValue output, encodeValue s] ≤ verifyKeccakPrice T := by
  rw [verifyKeccakSC.costEq P hP]
  unfold verifyKeccakPrice
  have c1 := sampleNS_cost P (by includes) 1 s (by norm_num) h.1
  rcases h1 : sampleNS 1 s with ⟨segment, s1⟩
  obtain ⟨i1, -⟩ := sampleNS_inv 1 h
  have l1 := length_sampleNS 1 s
  rw [h1] at i1 l1
  simp only at i1 l1 ⊢
  have c2 := sampleNS_cost P (by includes) 5 s1 (by norm_num) i1.1
  rcases h2 : sampleNS 5 s1 with ⟨lanePoint, s2⟩
  obtain ⟨i2, -⟩ := sampleNS_inv 5 i1
  have l2 := length_sampleNS 5 s1
  rw [h2] at i2 l2
  simp only at i2 l2 ⊢
  have c3 := readSC_cost P (by includes) s2 i2.1
  rcases h3 : readS s2 with _ | ⟨committed, s3⟩
  · simp only; omega
  simp only
  obtain ⟨i3, -⟩ := readS_inv i2 h3
  simp only at i3
  have c4 := keccakFirstClaimC_cost P (by includes) inst segment lanePoint output committed
    (by omega) (by omega) (by omega)
  have r12 := rangeLoop_cost P (by includes) 12 [] (by norm_num)
  have hfirst : ClaimOk logSteps (keccakFirstClaim inst segment lanePoint output committed) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [keccakFirstClaim, length_eqKernel, List.length_take]
      exact le_trans (Nat.pow_le_pow_right (by norm_num) (min_le_left _ _)) (by norm_num)
    · simp only [keccakFirstClaim, List.length_append, List.length_drop]; omega
    · simp [keccakFirstClaim, keccakBits]
  have c5 := keccakLayersSC_cost P (by includes) logSteps hT (by omega) (List.range 12) _ s3 i3
    (fun st hst ↦ List.mem_range.1 hst) hfirst
  rw [List.length_range] at c5
  rcases h4 : keccakLayersS logSteps (List.range 12)
      (keccakFirstClaim inst segment lanePoint output committed) s3 with _ | ⟨claim, s4⟩
  · simp only; omega
  simp only
  obtain ⟨i4, hc4, -⟩ := keccakLayersS_spec logSteps _ _ _ i3 hfirst h4
  simp only at i4 hc4
  have c6 := keccakOpenSC_cost P (by includes) logSteps
    (keccakFirstClaim inst segment lanePoint output committed) 1 1 committed s4 i4 hT (by omega)
    (by norm_num) (by norm_num) hfirst
  rcases h5 : keccakOpenS logSteps (keccakFirstClaim inst segment lanePoint output committed) 1 1
      committed s4 with _ | ⟨⟨slot, weights, value⟩, s5⟩
  · simp only; omega
  simp only
  have i5 : Inv L s5 := by
    unfold keccakOpenS at h5
    split at h5
    · simp at h5
    · rename_i sl v s' hs
      simp only [Option.some.injEq, Prod.mk.injEq] at h5
      rw [← h5.2]; exact (sumcheckS_spec _ _ _ _ i4 hs).1
  have c7 := readSC_cost P (by includes) s5 i5.1
  rcases h6 : readS s5 with _ | ⟨word, s6⟩
  · simp only; omega
  simp only
  obtain ⟨i6, -⟩ := readS_inv i5 h6
  simp only at i6
  have hw7 : @List.rec E (fun _ ↦ ℕ) 7 (fun _ _ _ ↦ 3) weights ≤ 7 := by cases weights <;> simp
  by_cases hc1 : weights.headD 0 * word = value
  · simp only [hc1, ↓reduceIte]
    have c8 := replicate_cost P (by includes) (none : Option E) 4 (by norm_num)
    have c9 := sumcheckSC_cost P (by includes) 3 (by norm_num) (by norm_num) (List.replicate 4 none)
      claim.value s6 i6
    rw [List.length_replicate] at c9
    rcases h7 : sumcheckS claim.value 3 (List.replicate 4 none) s6 with _ | ⟨⟨low, value2⟩, s7⟩
    · simp only; omega
    simp only
    obtain ⟨i7, l7⟩ := sumcheckS_spec _ _ _ _ i6 h7
    simp only [List.length_replicate] at l7
    have c10 := keccakOpenSC_cost P (by includes) logSteps claim 0 2 value2 s7 i7 hT (by omega)
      (by norm_num) (by norm_num) hc4
    rcases h8 : keccakOpenS logSteps claim 0 2 value2 s7 with _ | ⟨⟨slot2, weights2, value3⟩, s8⟩
    · simp only; omega
    simp only
    have i8 : Inv L s8 := by
      unfold keccakOpenS at h8
      split at h8
      · simp at h8
      · rename_i sl v s' hs
        simp only [Option.some.injEq, Prod.mk.injEq] at h8
        rw [← h8.2]; exact (sumcheckS_spec _ _ _ _ i7 hs).1
    have c11 := readNS_cost P (by includes) 64 s8 (by norm_num) i8.1
    rcases h9 : readNS 64 s8 with _ | ⟨slices, s9⟩
    · simp only; omega
    simp only
    have c12 := multilinearEvalC_cost P (by includes) claim.mu low
    have c12' : low.length * (1100 * claim.mu.length + 30) ≤ 4 * (1100 * 16 + 30) :=
      Nat.mul_le_mul (by omega) (by obtain ⟨hm4, -, -⟩ := hc4; omega)
    have c13 := dotC_cost P (by includes) weights2 slices
    have l9 := readNS_length _ _ h9
    simp only at l9
    have c13' : min weights2.length slices.length ≤ 64 := le_trans (min_le_right _ _) (by omega)
    have c14 := take_cost P (by includes) 4 inst (by norm_num)
    have c15 := drop_cost P (by includes) 4 inst (by norm_num)
    have c16 := append_cost P (by includes) (inst.take 4) (inst.drop 4)
    have c17 := append_cost P (by includes) (inst.take 4 ++ inst.drop 4) slot
    have c18 := take_cost P (by includes) (logSteps - 4) claim.point (by omega)
    have c19 := append_cost P (by includes) low (claim.point.take (logSteps - 4) ++ slot2)
    have c20 := append_cost P (by includes) (claim.point.take (logSteps - 4)) slot2
    have c21 := append_cost P (by includes) low (claim.point.take (logSteps - 4))
    have c22 := append_cost P (by includes) (low ++ claim.point.take (logSteps - 4)) slot2
    have h41 : (inst.take 4).length ≤ 4 := by rw [List.length_take]; omega
    have h42 : (inst.take 4 ++ inst.drop 4).length ≤ 64 := by
      rw [List.take_append_drop]; omega
    have h43 : (claim.point.take (logSteps - 4)).length ≤ 64 := by rw [List.length_take]; omega
    have h44 : (low ++ claim.point.take (logSteps - 4)).length ≤ 68 := by
      rw [List.length_append]; omega
    rw [limbs_of_lt (by omega : logSteps < 2 ^ 64)] at *
    split_ifs <;> omega
  · simp only [hc1, ↓reduceIte]
    split_ifs <;> omega

/-- **The Keccak phase** on a list of at most `N` claims, at a log-height of at most `T`. -/
def keccakPhasePrice (N T : ℕ) : ℕ := 3000 * N + 30 * 25 * T + verifyKeccakPrice T + 100000

theorem keccakPhaseSC_cost (hP : Includes P keccakPhaseSC.costDeps) (logSteps : ℕ)
    (claims : List ColumnClaim) (s : VerifierProgramState) {L N T : ℕ} (h : Inv L s)
    (hT : logSteps ≤ T) (hT64 : T ≤ 64) (hN : claims.length ≤ N)
    (hcol : ∀ c ∈ claims, c.column < 2 ^ 64)
    (hpt : ∀ c ∈ claims, c.column ∈ keccakOutputColumnsD → c.point.length ≤ logSteps) :
    machineCost P keccakPhaseSC.costIdx [encodeValue logSteps, encodeValue claims, encodeValue s] ≤
      keccakPhasePrice N T := by
  rw [keccakPhaseSC.costEq P hP]
  have hko : ∀ x ∈ keccakOutputColumnsD, x < 2 ^ 64 := by decide
  have hkc : machineCost P Auto.Recursion.NodeExtractor.keccakOutputColumnsD.c1367.costIdx [] ≤ 800 := by
    rw [Auto.Recursion.NodeExtractor.keccakOutputColumnsD.c1367.costEq P (by includes)]
    have hr := rangeLoop_cost P (by includes) 25 [] (by norm_num)
    have hm := map_cost P (by includes) (fun x : ℕ ↦ 113 + x)
      (.closure LeanVM.Cost.Extractor.placementsOfC.lam0.lam0.costIdx [])
      (fun x ↦ RunsApp.of_spec (LeanVM.Cost.Extractor.placementsOfC.lam0.lam0.costSpec P
        (by includes) x)) 3 (List.range 25) (fun x hx ↦ by
        simp only [List.mem_range] at hx
        rw [appCost_fn, List.length_nil, Nat.add_zero, List.nil_append,
          LeanVM.Cost.Extractor.placementsOfC.lam0.lam0.costEq P (by includes),
          limbs_of_lt (by omega : x < 2 ^ 64), limbs_of_lt (by omega : 113 + x < 2 ^ 64), max_self])
    simp only [List.length_range] at hm
    omega
  have hmem : ∀ c ∈ claims, machineCost P Auto.List.elem.c340.costIdx
      [encodeValue c.column, encodeValue keccakOutputColumnsD] ≤ 11 * 25 + 3 := fun c hc ↦
    elem_cost P (by includes) c.column (hcol c hc) keccakOutputColumnsD hko
  have f1 := filter_cost P (by includes) _ (.closure keccakPhaseSC.lam0.costIdx [])
    (fun c ↦ RunsApp.of_spec (keccakPhaseSC.lam0.costSpec P (by includes) c)) 1100 claims
    (fun c hc ↦ by
      rw [appCost_fn, List.nil_append, keccakPhaseSC.lam0.costEq P (by includes)]
      have := hmem c hc
      simp only [List.length_nil]
      omega)
  have f2 := filter_cost P (by includes) _ (.closure keccakPhaseSC.lam3.costIdx [])
    (fun c ↦ RunsApp.of_spec (keccakPhaseSC.lam3.costSpec P (by includes) c)) 1100 claims
    (fun c hc ↦ by
      rw [appCost_fn, List.nil_append, keccakPhaseSC.lam3.costEq P (by includes)]
      have := hmem c hc
      simp only [List.length_nil]
      omega)
  set lanes := claims.filter fun c ↦ decide (c.column ∈ keccakOutputColumnsD)
  have hl : lanes.length ≤ claims.length := List.length_filter_le _ _
  have hlm : ∀ c ∈ lanes, c ∈ claims ∧ c.column ∈ keccakOutputColumnsD := fun c hc ↦ by
    simpa [lanes] using hc
  have fp : machineCost P firstPointC.costIdx [encodeValue lanes] ≤ 6 := by
    rw [firstPointC.costEq P (by includes)]; cases lanes <;> simp
  have hfp : (firstPoint lanes).length ≤ logSteps := by
    rcases hcl : lanes with _ | ⟨c, rest⟩
    · simp [firstPoint]
    · have := hlm c (by rw [hcl]; exact List.mem_cons_self)
      simpa [firstPoint] using hpt c this.1 this.2
  have m1 := map_cost P (by includes) (fun x : ColumnClaim ↦ x.column)
    (.closure keccakPhaseSC.lam1.costIdx [])
    (fun c ↦ RunsApp.of_spec (keccakPhaseSC.lam1.costSpec P (by includes) c)) 5 lanes
    (fun c _ ↦ by rw [appCost_fn, List.nil_append, keccakPhaseSC.lam1.costEq P (by includes)]; simp)
  have m2 := map_cost P (by includes) (fun x : ColumnClaim ↦ x.value)
    (.closure keccakPhaseSC.lam5.costIdx [])
    (fun c ↦ RunsApp.of_spec (keccakPhaseSC.lam5.costSpec P (by includes) c)) 5 lanes
    (fun c _ ↦ by rw [appCost_fn, List.nil_append, keccakPhaseSC.lam5.costEq P (by includes)]; simp)
  have b1 := listBeqN_cost P (by includes) (lanes.map fun x ↦ x.column) keccakOutputColumnsD
    (fun x hx ↦ by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      exact hcol c (hlm c hc).1) hko
  rw [List.length_map] at b1
  have a1 := all_cost P (by includes) _ (.closure keccakPhaseSC.lam2.costIdx
      [encodeValue (firstPoint lanes), encodeValue lanes]) (fun c ↦ RunsApp.of_spec
      (keccakPhaseSC.lam2.costSpec P (by includes) (firstPoint lanes) lanes c)) (30 * logSteps + 20)
    lanes (fun c hc ↦ by
      rw [appCost_fn]
      simp only [List.cons_append, List.nil_append]
      rw [keccakPhaseSC.lam2.costEq P (by includes)]
      have := listBeqE_cost P (by includes) c.point (firstPoint lanes)
      have := hpt c (hlm c hc).1 (hlm c hc).2
      simp only [List.length_cons, List.length_nil]
      omega)
  have v1 := verifyKeccakSC_cost P (by includes) logSteps (firstPoint lanes)
    (lanes.map fun x ↦ x.value) s h hT hT64 hfp
  have o1 := optionMap_cost P (by includes) _ (.closure keccakPhaseSC.lam4.costIdx
      [encodeValue (claims.filter fun c ↦ decide (c.column ∉ keccakOutputColumnsD))])
    (fun r ↦ RunsApp.of_spec (keccakPhaseSC.lam4.costSpec P (by includes) _ r)) (11 * N + 40)
    (verifyKeccakS logSteps (firstPoint lanes) (lanes.map fun x ↦ x.value) s) (fun r _ ↦ by
      rw [appCost_fn]
      simp only [List.cons_append, List.nil_append]
      rw [keccakPhaseSC.lam4.costEq P (by includes)]
      have := append_cost P (by includes)
        (claims.filter fun c ↦ decide (c.column ∉ keccakOutputColumnsD)) r.1.1
      have := List.length_filter_le (fun c : ColumnClaim ↦ decide (c.column ∉ keccakOutputColumnsD))
        claims
      simp only [List.length_cons, List.length_nil]
      omega)
  have hmul : (30 * logSteps + 20 + 11) * lanes.length ≤ (30 * logSteps + 31) * 25 ∨
      lanes.length ≠ 25 := by
    by_cases h25 : lanes.length = 25
    · left; rw [h25]
    · right; exact h25
  have hko25 : keccakOutputColumnsD.length = 25 := rfl
  unfold keccakPhasePrice
  have : (1100 + 15) * claims.length ≤ 1115 * N := Nat.mul_le_mul_left _ hN
  have hT' : (30 * logSteps + 31) * 25 ≤ 30 * 25 * T + 775 := by nlinarith
  by_cases hc1 : lanes.map (fun x ↦ x.column) = keccakOutputColumnsD
  · have h25 : lanes.length = 25 := by rw [← List.length_map (f := fun x ↦ x.column), hc1]; rfl
    rw [h25] at m1 m2 hmul a1
    simp only [hc1, ↓reduceIte, true_and] at b1 ⊢
    split_ifs <;> omega
  · simp only [hc1, ↓reduceIte, false_and]
    have : (5 + 13) * lanes.length ≤ 18 * N := Nat.mul_le_mul_left _ (by omega)
    omega

end

end Recursion.NodeExtractor
