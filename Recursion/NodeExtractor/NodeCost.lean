/-
  Recursion.NodeExtractor.NodeCost

  The price of a node's extraction compiled.
-/

module

public import Recursion.NodeExtractor.NodeC
public import Recursion.NodeExtractor.NodeFacts
public import Recursion.ErasureTree.KeyedCost
public import Recursion.ErasureCost.MarkedCost
import all LeanVM.Protocol.Extraction.Fast.Lookup
import all LeanVM.Protocol.Extraction.Fast.SortedMap

/-!
# The price of a node's extraction

* `nodeHashC_cost`: the answers under the seed through an index of `D` levels, on an input of at
  most `512` bytes: within `nodeHashPrice D W`.
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Cost.Library LeanVM.Cost.Extractor
open LeanVM.Parameters LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Semantics Recursion.ErasureCost
open Recursion.ErasureTree

@[expose] public section

attribute [local instance] lexOrd

variable (P : MachineProgram)

/-! ## The answers -/

/-- **A preimage looked up in an index of `D` levels** (leanVM's compiled `preimageIn`). -/
theorem preimageInC_cost (hP : Includes P Auto.LeanVM.Extraction.Fast.preimageIn.c705.costDeps)
    (pairs : List (Bytes × Digest)) (hp : ∀ p ∈ pairs, p.1.length < 2 ^ 64) (D W : ℕ)
    (hW : ∀ x, x ≤ 2 * 2 ^ D → limbCount x ≤ W) (hN : pairs.length + 2 ≤ 2 ^ D) (d : Digest)
    (len : ℕ) (hlen : len < 2 ^ 64) :
    machineCost P Auto.LeanVM.Extraction.Fast.preimageIn.c705.costIdx
        [encodeValue (preimageIndex pairs), encodeValue d, encodeValue len] ≤ lookupPrice D W := by
  rw [Auto.LeanVM.Extraction.Fast.preimageIn.c705.costEq P hP]
  obtain ⟨hg, hw⟩ := preimageIndex_good pairs
  obtain ⟨hlev, hsz⟩ := smGood_levels_le hg (D := D) (by omega)
  have hget := getPre_cost P (by includes) (preimageIndex pairs) (2 ^ D) W hW
    (fun l hl ↦ (hsz l hl).1.trans (hsz l hl).2) (preimageIndex_keys pairs hp)
    (d.toList, len) ⟨by simp, hlen⟩
  rw [Nat.log2_two_pow] at hget
  have hlv : (preimageIndex pairs).levels.length * (20 + (162 + 9 * W) * (D + 2)) ≤
      D * (20 + (162 + 9 * W) * (D + 2)) := Nat.mul_le_mul_right _ hlev
  unfold lookupPrice
  simp only [Vector.size_toArray]
  generalize (preimageIndex pairs).get? (d.toList, len) = o1
  generalize (preimageIndex pairs).getD (d.toList, len) Hits.none = o2
  cases o1 <;> cases o2 <;> dsimp only <;> omega

/-- **The answers' price** on an input of at most `512` bytes, through an index of `D` levels. -/
def nodeHashPrice (D W : ℕ) : ℕ := 4 * keccakBlockBudget + lookupPrice D W + 20000

theorem nodeHashC_cost (hP : Includes P nodeHashC.costDeps) (iv : Bytes) (seed : Digest)
    (st : KeccakState) (pairs : List (Bytes × Digest)) (hp : ∀ p ∈ pairs, p.1.length < 2 ^ 64)
    (D W : ℕ) (hW : ∀ x, x ≤ 2 * 2 ^ D → limbCount x ≤ W) (hN : pairs.length + 2 ≤ 2 ^ D)
    (x : Bytes) (hx : x.length ≤ 512) :
    machineCost P nodeHashC.costIdx [encodeValue iv, encodeValue seed, encodeValue st,
      encodeValue (preimageIndex pairs), encodeValue x] ≤ nodeHashPrice D W := by
  rw [nodeHashC.costEq P hP]
  have c0 := bytesBeq_cost_left P (by includes) x iv
  unfold nodeHashPrice
  split
  · omega
  have c1 := length_cost P (by includes) x (by omega)
  have c2 := keyedDigestC_cost P (by includes) st x
  have c3 := preimageInC_cost P (by includes) pairs hp D W hW hN (keyedDigest st x) x.length
    (by omega)
  have c4 : x.length / 136 + 1 ≤ 4 := by omega
  have c5 : (x.length / 136 + 1) * keccakBlockBudget ≤ 4 * keccakBlockBudget :=
    Nat.mul_le_mul_right _ c4
  generalize preimageIn (preimageIndex pairs) (keyedDigest st x) x.length = o
  cases o with
  | none => dsimp only; omega
  | some y =>
    have c6 := bytesBeq_cost_left P (by includes) x y
    dsimp only; split <;> omega


/-! ## The replay -/

theorem seedStateDC_cost (hP : Includes P seedStateDC.costDeps) (seed d : Digest) (π : Proof) :
    machineCost P seedStateDC.costIdx [encodeValue seed, encodeValue d, encodeValue π] ≤ 400000 := by
  rw [seedStateDC.costEq P hP, seedInputDC.costEq P (by includes),
    Auto.LeanVM.Parameters.keccakRC.c295.costEq P (by includes)]
  have := keccakF_cost P (by includes) (by includes) (seedInputD seed d seed)
  omega


theorem whirPrice_mono {n n' Hc L : ℕ} (h : n ≤ n') : whirPrice n Hc L ≤ whirPrice n' Hc L := by
  unfold whirPrice levelsPrice levelFinPrice finFinishPrice runWDPrice batchedWDPrice
  have := Nat.mul_le_mul_left (stackWeightPrice 64 35 + 1400) h
  omega

/-- **The replay's price**: the seed's call, the front at a bytecode of at most `BL` words, the
opening of at most `200` claims with the answers at a price of `Hc` and leaf indices of `L`
limbs, the ladder. -/
def replayPrice (BL Hc L : ℕ) : ℕ := 400000 + frontPrice BL 0 + whirPrice 200 Hc L + 3700

theorem replaySC_cost (hP : Includes P replaySC.costDeps) (H : Bytes → Option Digest)
    (hVal : MachineValue) (hH : ∀ x, RunsApp P hVal [encodeValue x] (encodeValue (H x))) (Hc : ℕ)
    (hHc : ∀ x : Bytes, x.length ≤ 512 → appCost P hVal [encodeValue x] ≤ Hc)
    (bytecode : List K) {BL : ℕ} (hb : bytecode.length ≤ BL) (hBL : BL < 2 ^ 63)
    (seed d : Digest) (π : Proof) :
    machineCost P replaySC.costIdx [hVal, encodeValue bytecode, encodeValue seed, encodeValue d,
      encodeValue π] ≤ replayPrice BL Hc (proofLimbs π) := by
  rw [replaySC.costEq P hP H hVal hH]
  have c0 := seedStateDC_cost P (by includes) seed d π
  have c1 := frontSC_cost P (by includes) bytecode d seed (seedState seed d π)
    (inv_seedState seed d π) hb hBL
  have hr0 : (seedState seed d π).roots.length = 0 := rfl
  rw [hr0] at c1
  unfold replayPrice
  generalize he : frontS bytecode d seed (seedState seed d π) = o at c1 ⊢
  rcases o with _ | ⟨⟨⟨layout, R⟩, cs, ρ⟩, s1⟩
  · simp only; omega
  obtain ⟨i1, r1, hs, hR, hn, hc⟩ := frontS_ok (inv_seedState seed d π) he
  simp only [seedState, List.length_nil, Nat.zero_add] at i1 r1 hs hR hn hc
  simp only
  have c2 := whirSC_cost P (by includes) H hVal hH Hc hHc layout.stackLog R cs ρ s1 i1 (by omega)
    hs (by omega) (by omega) hc
  have c2' := whirPrice_mono (Hc := Hc) (L := proofLimbs π) hn
  have c3 := ladder_cost P (by includes) layout.stackLog R (by omega) (by omega)
  generalize whirS H layout.stackLog R cs ρ s1 = w at c2 ⊢
  rcases w with _ | ⟨out, s2⟩
  · simp only; omega
  simp only
  generalize Whir.ladder layout.stackLog R = lad at c3 ⊢
  rcases s2 with ⟨sp, st, op, rt⟩
  dsimp only
  rcases st with _ | ⟨_, _⟩ <;> rcases op with _ | ⟨_, _⟩ <;> rcases lad with _ | _ <;>
    simp only [List.isEmpty_nil, List.isEmpty_cons, Bool.and_self, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte] <;> omega


/-! ## The backward pass through the index -/

/-- **The committed words inverted through a preimage index of `D` levels.** -/
theorem leavesOfRootsC_cost' (hP : Includes P leavesOfRootsC.costDeps) (pairs : List (Bytes × Digest))
    (hp : ∀ p ∈ pairs, p.1.length < 2 ^ 64) (D W : ℕ) (hW : ∀ x, x ≤ 2 * 2 ^ D → limbCount x ≤ W)
    (hN : pairs.length + 2 ≤ 2 ^ D) (roots : List (Digest × ℕ × ℕ))
    (hr : ∀ r ∈ roots, r.2.1 < 64 ∧ r.2.2 < 2 ^ 40) :
    machineCost P leavesOfRootsC.costIdx [encodeValue (preimageIndex pairs), encodeValue roots] ≤
      inversionsPrice (lookupPrice D W) (roots.map fun r ↦ (r.2.1, r.2.2)) := by
  rw [leavesOfRootsC.costEq P hP]
  have := map_cost_sum P (by includes) _ (.closure leavesOfRootsC.lam0.costIdx
      [encodeValue (preimageIndex pairs)])
    (fun r ↦ RunsApp.of_spec (leavesOfRootsC.lam0.costSpec P (by includes) _ r))
    (fun r ↦ markedLeavesPrice (lookupPrice D W) r.2.2 r.2.1 + 23) roots
    (fun r hr' ↦ by
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [leavesOfRootsC.lam0.costEq P (by includes)]
      have := markedLeavesInC_cost P (by includes) pairs hp D W hW hN r.2.2 r.2.1
        (by have := (hr r hr').2; omega) (hr r hr').1 r.1
      omega)
  unfold inversionsPrice
  simp only [List.map_map]
  have e : (roots.map fun r ↦ markedLeavesPrice (lookupPrice D W) r.2.2 r.2.1 + 23 + 13).sum =
      (roots.map ((fun x ↦ markedLeavesPrice (lookupPrice D W) x.2 x.1 + 36) ∘
        fun r ↦ (r.2.1, r.2.2))).sum := by
    congr 1
  omega

/-- **The backward pass from the roots through a preimage index of `D` levels.** -/
theorem backwardTopC_cost' (hP : Includes P backwardTopC.costDeps) (μ : ℕ) (hμ : μ ≤ 64)
    (pairs : List (Bytes × Digest)) (hp : ∀ p ∈ pairs, p.1.length < 2 ^ 64) (D W : ℕ)
    (hW : ∀ x, x ≤ 2 * 2 ^ D → limbCount x ≤ W) (hN : pairs.length + 2 ≤ 2 ^ D)
    (roots : List (Digest × ℕ × ℕ)) (hr : ∀ r ∈ roots, r.2.1 < 64 ∧ r.2.2 < 2 ^ 40)
    (levels : List Whir.Level) (hlev : levels.length ≤ 64) (lfs : List (List E))
    (hF : Fits μ 0 levels lfs) (res : List E) :
    machineCost P backwardTopC.costIdx [encodeValue μ, encodeValue (preimageIndex pairs),
      encodeValue roots, encodeValue levels, encodeValue lfs, encodeValue res] ≤
      backwardTopPrice μ (lookupPrice D W) (levels.map fun l ↦ (l.fold, l.logInvRate))
        (roots.map fun r ↦ (r.2.1, r.2.2)) res.length := by
  rw [backwardTopC.costEq P hP]
  have h1 := leavesOfRootsC_cost' P (by includes) pairs hp D W hW hN roots hr
  have h2 := backwardMC_cost P (by includes) μ hμ levels 0 0 lfs
    (leavesOfRoots (preimageIndex pairs) roots) res (by omega) hF (commitFits_leavesOfRoots _ hr)
  have hw : (leavesOfRoots (preimageIndex pairs) roots).map (·.2.1) =
      (roots.map fun r ↦ (r.2.1, r.2.2)).map (·.2) := by
    simp [leavesOfRoots, List.map_map, Function.comp_def]
  rw [hw] at h2
  unfold backwardTopPrice
  omega


/-! ## The stack and the test -/

theorem limbCount_one {x : ℕ} (h : x < 2 ^ 64) : limbCount x = 1 := limbs_of_lt h

/-- **The stack of the decoded lanes**, `2^μ` cells, `μ, κ ≤ 30`. -/
theorem stackOfArraysC_cost (hP : Includes P stackOfArraysC.costDeps) (μ κ : ℕ) (hμ : μ ≤ 30)
    (hκ : κ ≤ 30) (LA : Array (Array E)) :
    machineCost P stackOfArraysC.costIdx [encodeValue μ, encodeValue κ, encodeValue LA] ≤
      50 * 2 ^ μ + 30 := by
  rw [stackOfArraysC.costEq P hP]
  have hp2 : 2 ^ μ ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hμ
  have hk2 : 2 ^ κ ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hκ
  have h1 := ofFnFrom_cost P (by includes) (n := 2 ^ μ) (by omega) _
    (.closure stackOfArraysC.lam0.costIdx [encodeValue μ, encodeValue κ, encodeValue LA])
    (fun p ↦ RunsApp.of_spec (stackOfArraysC.lam0.costSpec P (by includes) μ κ LA p)) 30
    (fun p ↦ by
      rw [appCost_fn]
      simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [stackOfArraysC.lam0.costEq P (by includes), Nat.shiftLeft_eq, Nat.one_mul,
        limbCount_one (by omega : 2 ^ κ < 2 ^ 64), limbCount_one (by omega : κ < 2 ^ 64),
        limbCount_one (lt_of_lt_of_le (lt_of_lt_of_le p.isLt hp2) (by norm_num) : p.val < 2 ^ 64)]
      omega) 0 (Nat.zero_le _)
  rw [Nat.shiftLeft_eq, Nat.one_mul, limbCount_one (by omega : 2 ^ μ < 2 ^ 64),
    limbCount_one (by omega : μ < 2 ^ 64), ofFnFrom_length]
  omega

/-- **The second digest's test on the stack**, a layout of a memory of at most `2^62` words and
placements of indices below `2^63`. -/
theorem holdsOfStackC_cost (hP : Includes P holdsOfStackC.costDeps) (seed : Digest)
    (layout : LayoutLite) (hm : layout.logMemory ≤ 62)
    (hidx : ∀ c, (layout.placement c).index < 2 ^ 63) {μ : ℕ} (q : Vector K (2 ^ μ)) :
    machineCost P holdsOfStackC.costIdx [encodeValue seed, encodeValue layout, encodeValue μ,
      encodeValue q] ≤ 5000 := by
  rw [holdsOfStackC.costEq P hP]
  have hl := limbCount_one (by omega : layout.logMemory < 2 ^ 64)
  split
  · rename_i h
    have h2 := memoryImageLite_cost P (by includes) layout hm hidx q
      ⟨2, by have := three_lt_two_pow h; omega⟩
    have h3 := memoryImageLite_cost P (by includes) layout hm hidx q ⟨3, three_lt_two_pow h⟩
    split_ifs <;> omega
  · omega


/-! ## The node's extraction -/

theorem runnerTablesPrice_mono {κ κ' ℓ : ℕ} (h : κ ≤ κ') :
    runnerTablesPrice κ ℓ ≤ runnerTablesPrice κ' ℓ := by
  unfold runnerTablesPrice
  have h1 : 2 ^ κ ≤ 2 ^ κ' := Nat.pow_le_pow_right (by norm_num) h
  have h2 : (74 * κ + 121) * 2 ^ κ ≤ (74 * κ' + 121) * 2 ^ κ' :=
    Nat.mul_le_mul (by omega) h1
  omega

theorem stackRunPrice_mono {κ κ' ℓ : ℕ} (h : κ ≤ κ') : stackRunPrice κ ℓ ≤ stackRunPrice κ' ℓ := by
  unfold stackRunPrice runnerStepPrice
  have h1 : 2 ^ κ ≤ 2 ^ κ' := Nat.pow_le_pow_right (by norm_num) h
  have h2 : (366000 + 36 * ℓ + 936 * κ + 41) * 2 ^ 35 ≤ (366000 + 36 * ℓ + 936 * κ' + 41) * 2 ^ 35 :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- **A node's extraction**: the key's state, the bytecode's words (a program of `2^ℓ`
instructions), the replay at the bytecode's `BL` words with the answers through an index of `D`
levels and leaf indices of `L` limbs, the backward pass, the stack, the second digest's test, the
runner's tables and the candidate's run. -/
def nodePrice (BL D W ℓ L : ℕ) : ℕ :=
  2 * keccakBlockBudget + bytecodeWordsPrice ℓ + replayPrice BL (nodeHashPrice D W + 10) L +
    (2 * lookupPrice D W * 2 ^ 29 + 2 ^ 49) + (50 * 2 ^ 30 + 30) + 5000 + runnerTablesPrice 30 ℓ +
    stackRunPrice 30 ℓ + 10000

theorem includes_replaySC (hP : Includes P nodeExtractNC.costDeps) :
    Includes P replaySC.costDeps := by includes

theorem includes_backwardTopC (hP : Includes P nodeExtractNC.costDeps) :
    Includes P backwardTopC.costDeps := by includes

theorem includes_runWithTablesC (hP : Includes P nodeExtractNC.costDeps) :
    Includes P runWithTablesC.costDeps := by includes

theorem includes_runnerTablesC (hP : Includes P nodeExtractNC.costDeps) :
    Includes P runnerTablesC.costDeps := by includes

theorem includes_stackOfArraysC (hP : Includes P nodeExtractNC.costDeps) :
    Includes P stackOfArraysC.costDeps := by includes

theorem includes_holdsOfStackC (hP : Includes P nodeExtractNC.costDeps) :
    Includes P holdsOfStackC.costDeps := by includes

theorem nodeExtractNC_cost (hP : Includes P nodeExtractNC.costDeps) (iv : Bytes)
    (prog : LeanIsaProgram) (seed d : Digest) (pairs : List (Bytes × Digest))
    (hp : ∀ p ∈ pairs, p.1.length < 2 ^ 64) (D W : ℕ) (hW : ∀ x, x ≤ 2 * 2 ^ D → limbCount x ≤ W)
    (hN : pairs.length + 2 ≤ 2 ^ D) (π : Proof) :
    machineCost P nodeExtractNC.costIdx [encodeValue iv, encodeValue prog, encodeValue seed,
      encodeValue d, encodeValue (preimageIndex pairs), encodeValue π] ≤
      nodePrice (bytecodeWords prog).length D W prog.logSize (proofLimbs π) := by
  rw [nodeExtractNC.costEq P hP]
  have hlen : (bytecodeWords prog).length = 16 * 2 ^ prog.logSize := by
    simp [bytecodeWords, List.length_flatMap]
    omega
  have hls := prog.logSize_le
  unfold maxLogBytecode at hls
  have hBL : (bytecodeWords prog).length < 2 ^ 63 := by
    rw [hlen]
    have : 2 ^ prog.logSize ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hls
    omega
  have hH : ∀ x, RunsApp P (.closure nodeExtractNC.lam0.costIdx [encodeValue iv, encodeValue seed,
      encodeValue (preimageIndex pairs), encodeValue (keyState seed)]) [encodeValue x]
      (encodeValue (nodeHash iv seed (keyState seed) (preimageIndex pairs) x)) :=
    fun x ↦ RunsApp.of_spec (nodeExtractNC.lam0.costSpec P (by includes) _ _ _ _ x)
  have hHc : ∀ x : Bytes, x.length ≤ 512 → appCost P (.closure nodeExtractNC.lam0.costIdx
      [encodeValue iv, encodeValue seed, encodeValue (preimageIndex pairs),
        encodeValue (keyState seed)]) [encodeValue x] ≤ nodeHashPrice D W + 10 := by
    intro x hx
    rw [appCost_fn]
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil]
    rw [nodeExtractNC.lam0.costEq P (by includes)]
    have := nodeHashC_cost P (by includes) iv seed (keyState seed) pairs hp D W hW hN x hx
    omega
  have c0 := keyStateC_cost P (by includes) seed
  have c1 := bytecodeWordsC_cost P (by includes) prog
  have c2 := replaySC_cost P (includes_replaySC P hP) (nodeHash iv seed (keyState seed) (preimageIndex pairs))
    (.closure nodeExtractNC.lam0.costIdx [encodeValue iv, encodeValue seed,
      encodeValue (preimageIndex pairs), encodeValue (keyState seed)]) hH (nodeHashPrice D W + 10)
    hHc (bytecodeWords prog) (BL := (bytecodeWords prog).length) le_rfl hBL seed d π
  unfold nodePrice
  generalize he : replayS (nodeHash iv seed (keyState seed) (preimageIndex pairs))
    (bytecodeWords prog) seed d π = o at c2 ⊢
  rcases o with _ | r
  · simp only; omega
  obtain ⟨hs, hR, hlad⟩ := replayS_facts _ _ _ _ _ he
  have hw := replayS_rootsW _ _ _ _ _ he
  have hh := replayS_heights _ _ _ _ _ he
  have hF := replayS_fits _ _ _ _ _ he
  obtain ⟨hhw, hres⟩ := replayS_hw _ _ _ _ _ he
  have hlf := replayS_layoutFacts _ _ _ _ _ he
  obtain ⟨hl6, -⟩ := ladderOk_of_ladder hlad
  have hbo := backwardOk_table r.layout.stackLog (by omega) r.rate (by omega)
  rw [hlad] at hbo
  simp only [Option.map_some, Option.getD_some, BackwardOk, Bool.and_eq_true,
    decide_eq_true_eq] at hbo
  obtain ⟨hsum, hb0⟩ := hbo
  have hhw' : r.roots.map (fun x ↦ (x.2.1, x.2.2)) = replayHW r.layout.stackLog r.levels := by
    rw [← hhw]
  simp only
  have cL : (List.rec 1 (fun _ _ _ ↦ 5) r.levels : ℕ) ≤ 5 := by cases r.levels <;> simp
  generalize hl0 : r.levels.head? = lh
  rcases lh with _ | level₀
  · simp only; omega
  simp only
  have c3 := backwardTopC_cost' P (includes_backwardTopC P hP) r.layout.stackLog (by omega) pairs hp
    D W hW hN r.roots (fun x hx ↦ ⟨hh x hx, by rcases hw x hx with h | h <;> omega⟩) r.levels
    (by omega) r.out.folds hF r.out.residual
  rw [backwardTopPrice_eq, hhw', hres] at c3
  have c3' : 2 * lookupPrice D W * ((replayHW r.layout.stackLog r.levels).map fun x ↦ 2 ^ x.1).sum ≤
      2 * lookupPrice D W * 2 ^ 29 := Nat.mul_le_mul_left _ hsum
  generalize ErasureCost.backwardTop r.layout.stackLog (preimageIndex pairs) r.roots r.levels
    r.out.folds r.out.residual = ob at c3 ⊢
  rcases ob with _ | LA
  · simp only; omega
  simp only
  have c4 := stackOfArraysC_cost P (includes_stackOfArraysC P hP) r.layout.stackLog
    (r.layout.stackLog - level₀.fold) hs (by omega) LA
  have c5 := holdsOfStackC_cost P (includes_holdsOfStackC P hP) seed (layoutLite r.layout)
    (by have := hlf.logMemory_le; omega) hlf.index_lt_word
    (stackOfArrays r.layout.stackLog (r.layout.stackLog - level₀.fold) LA)
  have c6 := runnerTables_cost P (includes_runnerTablesC P hP) prog (layoutLite r.layout)
    hlf.logMemory_le hlf.logBytecode_le hlf.heights_le hlf.heights_length
  have c6' := le_trans c6 (runnerTablesPrice_mono (ℓ := prog.logSize) hlf.logMemory_le)
  have c7 := runWithTables_le P (includes_runWithTablesC P hP) prog (publicOfDigest d)
    (layoutLite r.layout) hlf (stackOfArrays r.layout.stackLog (r.layout.stackLog - level₀.fold) LA)
  have c7' := stackRunPrice_mono (ℓ := prog.logSize) hlf.logMemory_le
  have c8 := Auto.Recursion.NodeExtractor.publicOfDigest.c1497.costEq P (by includes) d
  have c9 : max (limbCount r.layout.stackLog) (limbCount level₀.fold) ≤ 1 := by
    have hf6 : level₀.fold < 2 ^ 64 := by
      obtain ⟨-, hlv, -⟩ := ladderOk_of_ladder hlad
      have := (hlv level₀ (by
        rcases hr : r.levels with _ | ⟨l, rest⟩
        · rw [hr] at hl0; simp at hl0
        · rw [hr] at hl0; simp only [List.head?_cons, Option.some.injEq] at hl0; subst hl0; simp)).1
      omega
    rw [limbCount_one (by omega : r.layout.stackLog < 2 ^ 64), limbCount_one hf6]
    simp
  have c8a := ofFnFrom_cost P (by includes) (n := 4) (by norm_num) (fun i ↦ K.ofLane d[i])
    (.closure Auto.Recursion.NodeExtractor.publicOfDigest.c1497.lam0.costIdx [encodeValue d])
    (fun i ↦ RunsApp.of_spec
      (Auto.Recursion.NodeExtractor.publicOfDigest.c1497.lam0.costSpec P (by includes) d i)) 10
    (fun i ↦ by
      rw [appCost_fn]
      simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [Auto.Recursion.NodeExtractor.publicOfDigest.c1497.lam0.costEq P (by includes)]
      omega) 0 (Nat.zero_le _)
  rw [ofFnFrom_length] at c8
  have c3'' := c3.trans (Nat.add_le_add c3' hb0)
  have hx : 2 ^ r.layout.stackLog ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hs
  split_ifs <;> omega

end

end Recursion.NodeExtractor
