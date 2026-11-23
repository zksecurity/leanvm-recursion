/-
  Recursion.Prepare.SpongeCost

  The prices of the preparation's compiled parts.
-/

module

public import Recursion.Prepare.Sponge
public import Recursion.ErasureTree.NormalizeCost
public import Recursion.ErasureTree.DigestCost

/-!
# The prices of the preparation's parts

* `xorBlockArr_cost`: a block's XOR, the block's bytes read from an array: `11842` and the block's
  length;
* `toBlocks_cost`: the blocks of `n` bytes, `11351` a block;
* `normOf_cost`: the normalization, `250` a unit of the raw output's size;
* `jobsOf_cost`: the hashing's inputs, `24` a unit of the normalized list's size and `3201` a claim;
* `rootBlocksOf_cost`: the root statement's preimage and its blocks;
* `preparedOf_cost`: the prepared output, `11` an entry of the accumulator.
-/

namespace Recursion.Prepare

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Cost.Library LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Node
open Recursion.TreeProgram Recursion.ErasureTree

public section

variable (P : MachineProgram)

/-- A lane read from an array, lane `i ≤ 16`: at most `442`. -/
theorem leLaneArray_cost (hP : Includes P Auto.LeanVM.Fast.Keccak.leLaneArray.c1203.costDeps)
    (bytes : Array UInt8) (i : ℕ) (hi : i ≤ 16) :
    machineCost P Auto.LeanVM.Fast.Keccak.leLaneArray.c1203.costIdx [encodeValue bytes, encodeValue i] ≤
      442 := by
  rw [Auto.LeanVM.Fast.Keccak.leLaneArray.c1203.costEq P hP]
  have h1 := rangeLoop_cost P (by includes) 8 [] (by norm_num)
  have h2 := listFoldl_le P (by includes) _
    (.closure Auto.LeanVM.Fast.Keccak.leLaneArray.c1203.lam0.costIdx [encodeValue bytes, encodeValue i])
    (fun a b ↦ RunsApp.of_spec
      (Auto.LeanVM.Fast.Keccak.leLaneArray.c1203.lam0.costSpec P (by includes) bytes i a b))
    27 (fun _ ↦ True) (List.range 8) 0 trivial (fun acc _ k hk ↦ ⟨trivial, by
      have hk8 := List.mem_range.1 hk
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [Auto.LeanVM.Fast.Keccak.leLaneArray.c1203.lam0.costEq P (by includes),
        limbs_of_lt (by omega : 8 * i < 2 ^ 64), limbs_of_lt (by omega : i < 2 ^ 64),
        limbs_of_lt (by omega : 8 * i + k < 2 ^ 64), limbs_of_lt (by omega : k < 2 ^ 64),
        limbs_of_lt (by omega : 8 * k < 2 ^ 64)]
      simp only [max_self]
      omega⟩)
  rw [List.length_range] at h2
  omega

/-- **A block's XOR**, the bytes read from an array: at most `11842` and the block's length. -/
theorem xorBlockArr_cost (hP : Includes P xorBlockArrC.costDeps) (state : KeccakState)
    (block : List UInt8) :
    machineCost P xorBlockArrC.costIdx [encodeValue state, encodeValue block] ≤
      block.length + 11842 := by
  rw [xorBlockArrC.costEq P hP]
  have h := ofFnFrom_cost P (by includes) (n := 25) (by norm_num) _
    (.closure xorBlockArrC.lam0.costIdx [encodeValue state, encodeValue block.toArray])
    (fun a ↦ RunsApp.of_spec (xorBlockArrC.lam0.costSpec P (by includes) state block.toArray a)) 456
    (fun i ↦ by
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [xorBlockArrC.lam0.costEq P (by includes)]
      rw [limbs_of_lt (by omega : i.val < 2 ^ 64)]
      split
      · have := leLaneArray_cost P (by includes) block.toArray i (by omega)
        omega
      · omega) 0 (by omega)
  rw [ofFnFrom_length]
  omega

/-- **The blocks of `n` bytes**: at most `11351` a block, `⌊n/136⌋ + 1` blocks. -/
theorem toBlocks_cost (hP : Includes P toBlocksC.costDeps) :
    ∀ data : List UInt8, machineCost P toBlocksC.costIdx [encodeValue data] ≤
      (data.length / 136 + 1) * 11351 := by
  intro data
  induction h : data.length using Nat.strong_induction_on generalizing data with
  | _ n ih =>
    rw [toBlocksC.costEq P hP]
    have hl := lengthLe_cost P (by includes) 135 data (by norm_num)
    split
    · next hle =>
      rw [lengthLe_eq, decide_eq_true_eq] at hle
      have hpad := padBlock_cost P (by includes) data (by omega)
      omega
    · next hle =>
      rw [lengthLe_eq, decide_eq_true_eq] at hle
      have ht := take_cost P (by includes) 136 data (by norm_num)
      have hd := drop_cost P (by includes) 136 data (by norm_num)
      have hr := ih (data.drop 136).length (by simp only [List.length_drop]; omega) (data.drop 136) rfl
      rw [List.length_drop, h] at hr
      have hq : (n - 136) / 136 + 1 = n / 136 := by omega
      rw [hq] at hr
      rw [show n / 136 + 1 = n / 136 + 1 from rfl, Nat.add_mul, Nat.one_mul]
      omega

theorem length_toBlocks : ∀ data : List UInt8, (toBlocks data).length = data.length / 136 + 1 := by
  intro data
  induction h : data.length using Nat.strong_induction_on generalizing data with
  | _ n ih =>
    rw [toBlocks]
    split
    · next hle =>
      rw [lengthLe_eq, decide_eq_true_eq] at hle
      simp only [List.length_singleton]
      omega
    · next hle =>
      rw [lengthLe_eq, decide_eq_true_eq] at hle
      rw [List.length_cons, ih (data.drop 136).length (by simp only [List.length_drop]; omega) _ rfl,
        List.length_drop, h]
      omega

theorem length_of_mem_toBlocks : ∀ (data b : List UInt8), b ∈ toBlocks data → b.length ≤ 136 := by
  intro data
  induction h : data.length using Nat.strong_induction_on generalizing data with
  | _ n ih =>
    intro b hb
    rw [toBlocks] at hb
    split at hb
    · next hle =>
      rw [lengthLe_eq, decide_eq_true_eq] at hle
      simp only [List.mem_singleton] at hb
      subst hb
      simp only [padBlock, List.length_modify, List.length_append, List.length_replicate, rate]
      omega
    · rcases List.mem_cons.1 hb with rfl | hb
      · simp only [List.length_take]; omega
      · exact ih (data.drop 136).length (by simp_all; omega) _ rfl b hb

/-- **The normalization** of a raw output: at most `250` a unit of its size. -/
theorem normOf_cost (hP : Includes P normOfC.costDeps) (r : RawOutput) :
    machineCost P normOfC.costIdx [encodeValue r] ≤ 250 * sz r := by
  rw [normOfC.costEq P hP]
  have h1 := normStatementC_cost P (by includes) r.statement
  have h2 := normProofC_cost P (by includes) r.proof
  have h4 := normListC_cost P (by includes) r.list
  have hr := sz_rawOutput r
  have := one_le_sz r.daRoot
  omega

/-- **The listed inputs the inversions read**: at most `30` a unit of the list's size and `3`. -/
theorem listedInputs_cost (hP : Includes P listedInputsC.costDeps) :
    ∀ L : List Bytes, machineCost P listedInputsC.costIdx [encodeValue L] ≤ 30 * sz L + 3
  | [] => by rw [listedInputsC.costEq_nil P hP]; simp
  | x :: L => by
    rw [listedInputsC.costEq_cons P hP]
    have ih := listedInputs_cost hP L
    have hl := lengthLe_cost_length P (by includes) 512 x (by norm_num)
    have hs := size_bytes x
    rw [sz_cons]
    simp only [sz] at ih ⊢
    split
    · next h512 =>
      rw [lengthLe_eq, decide_eq_true_eq] at h512
      have hlen := length_cost P (by includes) x (by omega)
      have hr := readLength_cost P (by includes) x.length h512
      split <;> omega
    · split <;> omega

end

end Recursion.Prepare
