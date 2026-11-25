/-
  Recursion.Prepare.Price

  The preparation's price in the size of the raw output.
-/

module

public import Recursion.Prepare.Correct

/-!
# The preparation's price in the output's size

**`preparation_continues`**: in a program that holds the preparation shifted by `o`, a call at
`callPrice` steps, its function `o` on a continuation, the seed and an output that parses as a tree
output `t` continues, its calls answered by Keccak-f[1600], as the continuation on the prepared
output of `t` (`preparedOutput`), within `2700` a unit of the output's size, `300000`, the
continuation's captured values, and `callPrice` steps for each of at most `size / 12 + 7` calls.

**`preparationPrice_le`**: on a raw output of size `s` that parses as a tree output, the
preparation costs at most `2700 · s + 300000` steps besides its calls' charges: the normalization
`250` a unit; the listed inputs' hashing, at most `127` a unit of the list (a node of `64` bytes,
one block, `16454` steps for `130` units of size); the claim lists' bytes and hashing, `3201 + 5575`
a claim, of size at least `6`; the root statement's preimage and its sponge, `1856 + 2090` a
deferred cell, of size at least `5`; and the key's state and the bodies' own steps once.

**`preparationCalls_le`**: it makes at most `s / 12 + 7` calls, one a block hashed: the key's two
blocks; a listed input's at most one block a `128` of its size (a node of `64` bytes, one block, of
size `130`); a claim's `64` bytes in the claim lists, less than half a block for a claim of size at
least `6`; and `24` bytes a deferred cell in the root statement's preimage, of size at least `5`.
-/

namespace Recursion.Prepare

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Node
open Recursion.TreeProgram Recursion.ErasureTree Recursion.Salted

public section

theorem jobStepPrice_eq (x : Bytes) :
    jobStepPrice x = x.length / 136 * 11844 + 16454 := by
  unfold jobStepPrice jobCalls blockStepPrice
  ring

/-- **The listed inputs' hashing**: at most `127` a unit of the list's size. -/
theorem listedJobs_le : ∀ L : List Bytes, ((listedInputs L).map jobStepPrice).sum ≤ 127 * sz L
  | [] => by simp [listedInputs]
  | x :: L => by
    have ih := listedJobs_le L
    have hs := size_bytes x
    rw [sz_cons]
    simp only [sz] at ih ⊢
    rw [listedInputs]
    split
    · next h =>
      rw [Bool.and_eq_true, readLength_iff] at h
      simp only [List.map_cons, List.sum_cons, jobStepPrice_eq]
      rcases h.2 with h | h | h <;> rw [h] <;> rw [h] at hs <;> omega
    · omega

theorem claimJob_le (b : Bytes) (k : ℕ) (hb : b.length = 64 * k) :
    jobStepPrice b ≤ 5575 * k + 16455 := by
  rw [jobStepPrice_eq, hb]
  omega

/-- **The preparation's price** on a raw output of size `s` that parses as a tree output: at most
`2700 · s + 300000`. -/
theorem preparationPrice_le (r : RawOutput) (o : TreeOutput)
    (ho : decodeValue (encodeValue r) = some o) (hs : normStatement r.statement = o.statement)
    (hl : normList r.list = o.list) :
    preparationPrice r ≤ 2700 * sz r + 300000 := by
  have hroot : sz o.statement + sz o.proof ≤ sz r := sz_root_le _ o ho
  have hLsz : sz o.list ≤ sz r := by
    have h1 := sz_normList_le r.list
    have h2 := sz_rawOutput r
    have h3 := one_le_sz r.daRoot
    rw [← hl]
    simp only [sz] at *
    omega
  have hn1 : (normOf r).1 = o.statement := hs
  have hn3 : (normOf r).2.2.1 = o.list := hl
  have hn4 : (normOf r).2.2.2 = r.nodeCount := rfl
  have hcnt : limbCount r.nodeCount ≤ sz r := by
    have := sz_rawOutput r
    have : sz r.nodeCount = limbCount r.nodeCount := rfl
    omega
  have hcl := claims_mul_le_sz o.statement
  have hcells := length_cells o.statement.deferredClaim
  have hlj := listedJobs_le o.list
  have hll := length_listedInputs_le o.list
  have hlsz := length_le_sz o.list
  have hx := claimJob_le (xmssListBytes o.statement.claims.xmss) o.statement.claims.xmss.length
    (by rw [length_xmssListBytes])
  have hsp := claimJob_le (sphincsListBytes o.statement.claims.sphincs)
    o.statement.claims.sphincs.length (by rw [length_sphincsListBytes])
  have hjobs : ((jobsOf (normOf r)).map jobStepPrice).sum =
      ((listedInputs o.list).map jobStepPrice).sum +
        jobStepPrice (xmssListBytes o.statement.claims.xmss) +
        jobStepPrice (sphincsListBytes o.statement.claims.sphincs) := by
    simp only [jobsOf, hashJobs, claimJobs, hn1, hn3, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  have hjl : (jobsOf (normOf r)).length = (listedInputs o.list).length + 2 := by
    simp [jobsOf, hashJobs, claimJobs, hn3]
  have hpp : preparationPrice r = 250 * sz r + 6000 + 2 * (blockStepPrice + 2) +
      (41 * sz (normOf r).2.2.1 + 3201 * ((normOf r).1.claims.xmss.length +
        (normOf r).1.claims.sphincs.length) + 50) +
      ((jobsOf (normOf r)).map jobStepPrice).sum +
      (2120 * (normOf r).1.deferredClaim.cells.length +
        (24 * (normOf r).1.deferredClaim.cells.length + 168) / 136 * 6818 +
          limbCount (normOf r).2.2.2 + 33500) +
      ((24 * (normOf r).1.deferredClaim.cells.length + 168) / 136 + 1) * (blockStepPrice + 2) +
      (11 * (jobsOf (normOf r)).length + 80) + 200 := rfl
  rw [hpp, hjobs, hjl, hn1, hn3, hn4]
  unfold blockStepPrice
  simp only [sz] at *
  omega

/-- **The listed inputs' calls**: at most one a `128` of the list's size. -/
theorem listedCalls_le : ∀ L : List Bytes, 128 * ((listedInputs L).map jobCalls).sum ≤ sz L
  | [] => by simp [listedInputs]
  | x :: L => by
    have ih := listedCalls_le L
    have hs := size_bytes x
    rw [sz_cons]
    simp only [sz] at ih ⊢
    rw [listedInputs]
    split
    · next h =>
      rw [Bool.and_eq_true, readLength_iff] at h
      simp only [List.map_cons, List.sum_cons, jobCalls]
      rcases h.2 with h | h | h <;> rw [h] <;> rw [h] at hs <;> omega
    · omega

/-- **The root statement and the list are together smaller than the output** they are parsed
from. -/
theorem sz_statement_list_le (v : MachineValue) (o : TreeOutput) (h : decodeValue v = some o) :
    sz o.statement + sz o.list ≤ v.size := by
  unfold decodeValue instMachineDecodingTreeOutput at h
  dsimp only at h
  split at h
  · next s c p l d =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨st, hst, k, -, π, hπ, L, hL, r, hr, rfl⟩ := h
    have h1 := shrink_statement s st hst
    obtain ⟨rl, rfl, hrl⟩ := raw_list normBytes raw_bytes l L hL
    have h2 : sz L ≤ sz rl := by
      have := sz_normList_le rl
      rwa [show normList rl = L from hrl] at this
    simp only [MachineValue.size, MachineValue.sizeList]
    simp only [sz] at h1 h2 ⊢
    omega
  · cases h

/-- **The preparation's calls** on a raw output of size `s` that parses as a tree output: at most
`s / 12 + 7`, one a block hashed. -/
theorem preparationCalls_le (r : RawOutput) (o : TreeOutput)
    (ho : decodeValue (encodeValue r) = some o) (hs : normStatement r.statement = o.statement)
    (hl : normList r.list = o.list) :
    12 * preparationCalls r ≤ sz r + 84 := by
  have hsl := sz_statement_list_le _ o ho
  have hn1 : (normOf r).1 = o.statement := hs
  have hn3 : (normOf r).2.2.1 = o.list := hl
  have hcl := claims_mul_le_sz o.statement
  have hcells := length_cells o.statement.deferredClaim
  have hlc := listedCalls_le o.list
  have hjobs : ((jobsOf (normOf r)).map jobCalls).sum =
      ((listedInputs o.list).map jobCalls).sum +
        jobCalls (xmssListBytes o.statement.claims.xmss) +
        jobCalls (sphincsListBytes o.statement.claims.sphincs) := by
    simp only [jobsOf, hashJobs, claimJobs, hn1, hn3, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  have hx : jobCalls (xmssListBytes o.statement.claims.xmss) =
      64 * o.statement.claims.xmss.length / 136 + 1 := by
    simp only [jobCalls, length_xmssListBytes]
  have hsp : jobCalls (sphincsListBytes o.statement.claims.sphincs) =
      64 * o.statement.claims.sphincs.length / 136 + 1 := by
    simp only [jobCalls, length_sphincsListBytes]
  have hpc : preparationCalls r = 2 + ((jobsOf (normOf r)).map jobCalls).sum +
      ((24 * (normOf r).1.deferredClaim.cells.length + 168) / 136 + 1) := rfl
  rw [hpc, hjobs, hx, hsp, hn1]
  simp only [sz] at hsl hcl hlc ⊢
  omega

/-- **The preparation continues as its continuation on the prepared output**: in a program that
holds the preparation shifted by `o`, a call at `callPrice` steps, the start on a continuation, the
seed and an output that parses as a tree output `t` continues, its calls answered by
Keccak-f[1600], as the continuation on the prepared output of `t`, within `2700` a unit of the
output's size, `300000` and the continuation's captured values, and `callPrice` steps for each of
at most `size / 12 + 7` calls. -/
theorem preparation_continues {P : MachineProgram} {o : ℕ}
    (hP : HoldsShifted o preparationProgram P) (callPrice : ℕ) (seed : Digest) (v : MachineValue)
    (t : TreeOutput) (ht : decodeValue v = some t) {j : ℕ} {us : List MachineValue}
    {out : MachineValue} {c : ℕ}
    (hk : BodyContinues P callPrice keccakF j (us ++ [encodeValue (preparedOutput seed t)]) out c) :
    ∃ c', BodyContinues P callPrice keccakF o [.closure j us, encodeValue seed, v] out c' ∧
      c' ≤ c + us.length + 2700 * v.size + 300000 + callPrice * (v.size / 12 + 7) := by
  obtain ⟨r, rfl, hs, hc, hp, hl⟩ := raw_of_decode _ t ht
  rw [← preparedWith_keccakF seed r t hs hc hp hl] at hk
  obtain ⟨c', hc', hle⟩ := start_continues hP callPrice keccakF seed r (DecodeFixed.fixed _ ht) hk
  have := preparationPrice_le r t ht hs hl
  have hcalls := preparationCalls_le r t ht hs hl
  have hm : callPrice * preparationCalls r ≤ callPrice * ((encodeValue r).size / 12 + 7) :=
    Nat.mul_le_mul_left _ (by simp only [sz] at hcalls; omega)
  exact ⟨c', hc', by simp only [sz] at this; omega⟩
end

end Recursion.Prepare
