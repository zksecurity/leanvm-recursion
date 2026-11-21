/-
  Recursion.ErasureTree.NormalizeCost

  The price of the normalization and of the setup, in the size of the adversary's output.
-/

module

public import Recursion.ErasureTree.CompareCost
public import Recursion.ErasureTree.DigestCost

/-!
# The price of the normalization and the setup

Each normalization costs at most a constant times the size of the raw value (`sz`): it reads every
number of it once, at the number's limbs.

* `mapC_cost`: a list mapped by a function within `c` times an element's size;
* `normStatementC_cost`, `normProofC_cost`, `normListC_cost`: at most `250` times the raw value's
  size;
* **`setupOfC_cost`**: the setup on a raw output of size at most `size`, its list of at most
  `2^D` inputs, within `setupPrice size D W`.
-/

namespace Recursion.ErasureTree

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Node Recursion.ErasureCost Recursion.TreeProgram

public section

variable (P : MachineProgram)

theorem sz_nat (n : ℕ) : sz n = limbCount n := rfl

theorem sz_rawE (r : RawE) : sz r = limbCount r.a + limbCount r.b + limbCount r.c + 1 := by
  show (MachineValue.constructor 0 [encodeValue r.a, encodeValue r.b, encodeValue r.c]).size = _
  simp only [MachineValue.size, MachineValue.sizeList]
  rw [show (encodeValue r.a).size = limbCount r.a from rfl, show (encodeValue r.b).size =
    limbCount r.b from rfl, show (encodeValue r.c).size = limbCount r.c from rfl]
  omega

/-- **A list mapped**, an element within `c` times its size: within `c + 13` times the list's
size. -/
theorem mapC_cost {α β : Type} [MachineEncoding α] [MachineEncoding β] (hP : Includes P
    Auto.List.map.c30.costDeps) (f : α → β) (fVal : MachineValue)
    (hf : ∀ a, RunsApp P fVal [encodeValue a] (encodeValue (f a))) (c : ℕ)
    (hc : ∀ a : α, appCost P fVal [encodeValue a] ≤ c * sz a) :
    ∀ l : List α, machineCost P Auto.List.map.c30.costIdx [fVal, encodeValue l] ≤ (c + 13) * sz l
  | [] => by
    rw [Auto.List.map.c30.costEq_nil P hP f fVal hf]
    have := one_le_sz ([] : List α)
    nlinarith
  | a :: l => by
    rw [Auto.List.map.c30.costEq_cons P hP f fVal hf, sz_cons]
    have h1 := hc a
    have h2 := mapC_cost hP f fVal hf c hc l
    nlinarith


theorem size_le_sizeList {v : MachineValue} : ∀ {l : List MachineValue}, v ∈ l →
    v.size ≤ MachineValue.sizeList l
  | _ :: _, .head _ => by simp only [MachineValue.sizeList]; omega
  | _ :: l, .tail _ h => by
    simp only [MachineValue.sizeList]
    have := size_le_sizeList (l := l) h
    omega

theorem limbs_getD_le (r : Array ℕ) (i : ℕ) : limbCount (r.getD i 0) ≤ sz r := by
  have h1 : sz r = MachineValue.sizeList (r.map encodeValue).toList + 1 := rfl
  by_cases hi : i < r.size
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
    have hm : encodeValue r[i] ∈ (r.map encodeValue).toList := by
      simp only [Array.toList_map, List.mem_map]
      exact ⟨r[i], Array.getElem_mem_toList hi, rfl⟩
    have := size_le_sizeList hm
    rw [show (encodeValue r[i]).size = limbCount r[i] from rfl] at this
    omega
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none]
    have := one_le_sz r
    simp [limbs_zero]
    omega

theorem limbs_pow_sub_one_le {w : ℕ} (hw : w ≤ 256) : limbCount (2 ^ w - 1) ≤ 4 := by
  rw [limbs_le_iff (by norm_num)]
  have : 2 ^ w ≤ 2 ^ 256 := Nat.pow_le_pow_right (by norm_num) hw
  omega

theorem normKC_cost (hP : Includes P normKC.costDeps) (n : ℕ) :
    machineCost P normKC.costIdx [encodeValue n] ≤ 3 * sz n := by
  rw [normKC.costEq P hP, sz_nat]
  have := one_le_limbs n
  omega

theorem normEC_cost (hP : Includes P normEC.costDeps) (r : RawE) :
    machineCost P normEC.costIdx [encodeValue r] ≤ 22 * sz r := by
  rw [normEC.costEq P hP, sz_rawE]
  have := normKC_cost P (by includes) r.a
  have := normKC_cost P (by includes) r.b
  have := normKC_cost P (by includes) r.c
  rw [sz_nat] at *
  omega

theorem normDigestC_cost (hP : Includes P normDigestC.costDeps) (r : Array ℕ) :
    machineCost P normDigestC.costIdx [encodeValue r] ≤ 108 * sz r := by
  rw [normDigestC.costEq P hP, ofFnFrom_length]
  have := ofFnFrom_cost P (by includes) (n := 4) (by norm_num) _
    (.closure normDigestC.lam0.costIdx [encodeValue r])
    (fun a ↦ RunsApp.of_spec (normDigestC.lam0.costSpec P (by includes) r a)) (sz r + 6)
    (fun i ↦ by
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons,
        List.length_nil]
      rw [normDigestC.lam0.costEq P (by includes)]
      have := limbs_getD_le r i.val
      omega) 0 (by omega)
  have := one_le_sz r
  omega

theorem sz_rawKeyPair (r : RawKey × ℕ) : sz r = limbCount r.1.x + limbCount r.1.y + limbCount r.2 + 2 := by
  rw [sz_pair]
  show (MachineValue.constructor 0 [encodeValue r.1.x, encodeValue r.1.y]).size + limbCount r.2 + 1 = _
  simp only [MachineValue.size, MachineValue.sizeList]
  rw [show (encodeValue r.1.x).size = limbCount r.1.x from rfl,
    show (encodeValue r.1.y).size = limbCount r.1.y from rfl]
  omega

theorem normXmssC_cost (hP : Includes P normXmssC.costDeps) (r : RawKey × ℕ) :
    machineCost P normXmssC.costIdx [encodeValue r] ≤ 30 * sz r := by
  rw [normXmssC.costEq P hP, sz_rawKeyPair]
  have h1 := limbs_pow_sub_one_le (w := HashSig.digestBits) (by decide)
  have h2 := limbs_pow_sub_one_le (w := 128) (by norm_num)
  have h3 := limbs_pow_sub_one_le (w := 256) (by norm_num)
  omega

theorem normSphincsC_cost (hP : Includes P normSphincsC.costDeps) (r : RawKey × ℕ) :
    machineCost P normSphincsC.costIdx [encodeValue r] ≤ 30 * sz r := by
  rw [normSphincsC.costEq P hP, sz_rawKeyPair]
  have h1 := limbs_pow_sub_one_le (w := HashSig.digestBits) (by decide)
  have h2 := limbs_pow_sub_one_le (w := 128) (by norm_num)
  have h3 := limbs_pow_sub_one_le (w := 256) (by norm_num)
  omega

theorem sz_rawStatement (r : RawStatement) :
    sz r = sz r.claims.xmss + sz r.claims.sphincs + sz r.claims.da + sz r.deferred.point +
      sz r.deferred.value + 3 := by
  show (MachineValue.constructor 0 [.constructor 0 [encodeValue r.claims.xmss,
    encodeValue r.claims.sphincs, encodeValue r.claims.da],
    .constructor 0 [encodeValue r.deferred.point, encodeValue r.deferred.value]]).size = _
  simp only [MachineValue.size, MachineValue.sizeList, sz]
  omega

theorem normStatementC_cost (hP : Includes P normStatementC.costDeps) (r : RawStatement) :
    machineCost P normStatementC.costIdx [encodeValue r] ≤ 200 * sz r := by
  rw [normStatementC.costEq P hP]
  have h1 := mapC_cost P (by includes) normXmss (.closure normStatementC.lam0.costIdx [])
    (fun a ↦ RunsApp.of_spec (normStatementC.lam0.costSpec P (by includes) a)) 32
    (fun a ↦ by
      rw [appCost_fn, List.nil_append, normStatementC.lam0.costEq P (by includes), List.length_nil]
      have := normXmssC_cost P (by includes) a
      have := one_le_sz a
      omega) r.claims.xmss
  have h2 := mapC_cost P (by includes) normSphincs (.closure normStatementC.lam1.costIdx [])
    (fun a ↦ RunsApp.of_spec (normStatementC.lam1.costSpec P (by includes) a)) 32
    (fun a ↦ by
      rw [appCost_fn, List.nil_append, normStatementC.lam1.costEq P (by includes), List.length_nil]
      have := normSphincsC_cost P (by includes) a
      have := one_le_sz a
      omega) r.claims.sphincs
  have h3 := normDigestC_cost P (by includes) r.claims.da
  have h4 := mapC_cost P (by includes) normE (.closure normStatementC.lam2.costIdx [])
    (fun a ↦ RunsApp.of_spec (normStatementC.lam2.costSpec P (by includes) a)) 24
    (fun a ↦ by
      rw [appCost_fn, List.nil_append, normStatementC.lam2.costEq P (by includes), List.length_nil]
      have := normEC_cost P (by includes) a
      have := one_le_sz a
      omega) r.deferred.point
  have h5 := normEC_cost P (by includes) r.deferred.value
  rw [sz_rawStatement]
  omega

theorem sz_rawOpening (r : RawOpening) : sz r = limbCount r.leafIndex + sz r.leaf + sz r.path + 1 := by
  show (MachineValue.constructor 0 [encodeValue r.leafIndex, encodeValue r.leaf,
    encodeValue r.path]).size = _
  have : (encodeValue r.leafIndex).size = limbCount r.leafIndex := rfl
  simp only [MachineValue.size, MachineValue.sizeList, sz]
  omega

theorem normOpeningC_cost (hP : Includes P normOpeningC.costDeps) (r : RawOpening) :
    machineCost P normOpeningC.costIdx [encodeValue r] ≤ 200 * sz r := by
  rw [normOpeningC.costEq P hP]
  have h1 := mapC_cost P (by includes) normK (.closure normOpeningC.lam0.costIdx [])
    (fun a ↦ RunsApp.of_spec (normOpeningC.lam0.costSpec P (by includes) a)) 5
    (fun a ↦ by
      rw [appCost_fn, List.nil_append, normOpeningC.lam0.costEq P (by includes), List.length_nil]
      have := normKC_cost P (by includes) a
      have := one_le_sz a
      omega) r.leaf
  have h2 := mapC_cost P (by includes) normDigest (.closure normOpeningC.lam1.costIdx [])
    (fun a ↦ RunsApp.of_spec (normOpeningC.lam1.costSpec P (by includes) a)) 110
    (fun a ↦ by
      rw [appCost_fn, List.nil_append, normOpeningC.lam1.costEq P (by includes), List.length_nil]
      have := normDigestC_cost P (by includes) a
      have := one_le_sz a
      omega) r.path
  rw [sz_rawOpening]
  have := one_le_limbs r.leafIndex
  omega

theorem sz_rawProof (r : RawProof) : sz r = sz r.stream + sz r.openings + 1 := by
  show (MachineValue.constructor 0 [encodeValue r.stream, encodeValue r.openings]).size = _
  simp only [MachineValue.size, MachineValue.sizeList, sz]
  omega

theorem normProofC_cost (hP : Includes P normProofC.costDeps) (r : RawProof) :
    machineCost P normProofC.costIdx [encodeValue r] ≤ 250 * sz r := by
  rw [normProofC.costEq P hP]
  have h1 := mapC_cost P (by includes) normE (.closure normStatementC.lam2.costIdx [])
    (fun a ↦ RunsApp.of_spec (normStatementC.lam2.costSpec P (by includes) a)) 24
    (fun a ↦ by
      rw [appCost_fn, List.nil_append, normStatementC.lam2.costEq P (by includes), List.length_nil]
      have := normEC_cost P (by includes) a
      have := one_le_sz a
      omega) r.stream
  have h2 := mapC_cost P (by includes) (fun phase : List RawOpening ↦ phase.map normOpening)
    (.closure normProofC.lam0.costIdx [])
    (fun a ↦ RunsApp.of_spec (normProofC.lam0.costSpec P (by includes) a)) 218
    (fun a ↦ by
      rw [appCost_fn, List.nil_append, normProofC.lam0.costEq P (by includes), List.length_nil]
      have := mapC_cost P (by includes) normOpening (.closure normProofC.lam0.lam0.costIdx [])
        (fun b ↦ RunsApp.of_spec (normProofC.lam0.lam0.costSpec P (by includes) b)) 202
        (fun b ↦ by
          rw [appCost_fn, List.nil_append, normProofC.lam0.lam0.costEq P (by includes),
            List.length_nil]
          have := normOpeningC_cost P (by includes) b
          have := one_le_sz b
          omega) a
      have := one_le_sz a
      omega) r.openings
  rw [sz_rawProof]
  omega

theorem normListC_cost (hP : Includes P normListC.costDeps) (r : List (List ℕ)) :
    machineCost P normListC.costIdx [encodeValue r] ≤ 41 * sz r := by
  rw [normListC.costEq P hP]
  have := mapC_cost P (by includes) normBytes (.closure normListC.lam0.costIdx [])
    (fun a ↦ RunsApp.of_spec (normListC.lam0.costSpec P (by includes) a)) 25
    (fun a ↦ by
      rw [appCost_fn, List.nil_append, normListC.lam0.costEq P (by includes), List.length_nil,
        normBytesC.costEq P (by includes)]
      have := mapC_cost P (by includes) (fun n : ℕ ↦ n.toUInt64.toUInt8)
        (.closure normBytesC.lam0.costIdx [])
        (fun b ↦ RunsApp.of_spec (normBytesC.lam0.costSpec P (by includes) b)) 5
        (fun b ↦ by
          rw [appCost_fn, List.nil_append, normBytesC.lam0.costEq P (by includes),
            List.length_nil, ← sz_nat]
          have := one_le_sz b
          omega) a
      have := one_le_sz a
      omega) r
  have := one_le_sz r
  omega

theorem length_normList (r : List (List ℕ)) : (normList r).length = r.length := by
  simp [normList]

theorem sz_rawOutput (r : RawOutput) :
    sz r = sz r.statement + sz r.proof + sz r.list + sz r.daRoot + 1 := by
  show (MachineValue.constructor 0 [encodeValue r.statement, encodeValue r.proof,
    encodeValue r.list, encodeValue r.daRoot]).size = _
  simp only [MachineValue.size, MachineValue.sizeList, sz]
  omega

/-- **The setup** on a raw output of size at most `size`, its list of at most `2^D` inputs: the
normalizations, the key's state and the index of the list. -/
theorem setupOfC_cost (hP : Includes P setupOfC.costDeps) (iv : Bytes) (seed : Digest)
    (r : RawOutput) (size D W : ℕ) (hs : sz r ≤ size) (hL : sz (normList r.list) ≤ size)
    (hD : (normList r.list).length ≤ 2 ^ D) (hW : ∀ x, x ≤ 2 * 2 ^ D → limbCount x ≤ W) :
    machineCost P setupOfC.costIdx [encodeValue iv, encodeValue seed, encodeValue r] ≤
      250 * size + 2 * keccakBlockBudget + keyedIndexPrice size D W + 19 := by
  rw [setupOfC.costEq P hP]
  have h1 := normStatementC_cost P (by includes) r.statement
  have h2 := normProofC_cost P (by includes) r.proof
  have h3 := keyStateC_cost P (by includes) seed
  have h4 := normListC_cost P (by includes) r.list
  have hr := sz_rawOutput r
  have h5 := keyedIndexOfC_cost P (by includes) iv seed (normList r.list) D W hW hD
  have h6 : keyedIndexPrice (encodeValue (normList r.list)).size D W ≤ keyedIndexPrice size D W := by
    unfold keyedIndexPrice
    have := Nat.div_le_div_right (c := 128) (Nat.mul_le_mul_right (keccakBlockBudget + 26400) hL)
    have := Nat.div_le_div_right (c := 128)
      (Nat.mul_le_mul_right (LeanVM.Cost.preimageStepPrice 512 D W + 11) hL)
    simp only [sz] at *
    omega
  have := one_le_sz r.daRoot
  simp only [sz] at *
  omega

end

end Recursion.ErasureTree
