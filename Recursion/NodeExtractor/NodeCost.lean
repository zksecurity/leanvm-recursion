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

end

end Recursion.NodeExtractor
