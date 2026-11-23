/-
  Recursion.Prepare.Price

  The preparation's price in the size of the raw output.
-/

module

public import Recursion.Prepare.Correct

/-!
# The preparation's price in the output's size

**`preparation_continues`**: in a program that holds the preparation shifted by `o`, its function
`o` on a continuation, the seed and an output that parses as a tree output `t` continues, its calls
answered by Keccak-f[1600], as the continuation on the prepared output of `t` (`preparedOutput`),
within `4100` a unit of the output's size, `300000` and the continuation's captured values.

**`preparationPrice_le`**: on a raw output of size `s` that parses as a tree output, the
preparation costs at most `4100 · s + 300000`: the normalization `250` a unit; the listed inputs'
hashing, at most `182` a unit of the list (a node of `64` bytes, one block of `11351 + 12002` steps
and `77`, for `130` units of size); the claim lists' bytes and hashing, `3201 + 10990` a claim, of
size at least `6`; the root statement's preimage and its sponge, `1856 + 4121` a deferred cell, of
size at least `5`; and the key's state and the bodies' own steps once.
-/

namespace Recursion.Prepare

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Node
open Recursion.TreeProgram Recursion.ErasureTree Recursion.Salted

public section

theorem jobStepPrice_eq (x : Bytes) :
    jobStepPrice x = (x.length / 136 + 1) * 23353 + 77 := by
  unfold jobStepPrice blockStepPrice
  ring

/-- **The listed inputs' hashing**: at most `182` a unit of the list's size. -/
theorem listedJobs_le : ∀ L : List Bytes, ((listedInputs L).map jobStepPrice).sum ≤ 182 * sz L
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
    jobStepPrice b ≤ 10990 * k + 23430 := by
  rw [jobStepPrice_eq, hb]
  omega

/-- **The preparation's price** on a raw output of size `s` that parses as a tree output: at most
`4100 · s + 300000`. -/
theorem preparationPrice_le (r : RawOutput) (o : TreeOutput)
    (ho : decodeValue (encodeValue r) = some o) (hs : normStatement r.statement = o.statement)
    (hl : normList r.list = o.list) :
    preparationPrice r ≤ 4100 * sz r + 300000 := by
  have hroot : sz o.statement + sz o.proof ≤ sz r := sz_root_le _ o ho
  have hLsz : sz o.list ≤ sz r := by
    have h1 := sz_normList_le r.list
    have h2 := sz_rawOutput r
    have h3 := one_le_sz r.daRoot
    rw [← hl]
    simp only [sz] at *
    omega
  have hn1 : (normOf r).1 = o.statement := hs
  have hn3 : (normOf r).2.2 = o.list := hl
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
  have hpp : preparationPrice r = 250 * sz r + 6000 + 2 * (blockStepPrice + 3) +
      (41 * sz (normOf r).2.2 + 3201 * ((normOf r).1.claims.xmss.length +
        (normOf r).1.claims.sphincs.length) + 35) +
      ((jobsOf (normOf r)).map jobStepPrice).sum +
      (1856 * (normOf r).1.deferredClaim.cells.length +
        ((24 * (normOf r).1.deferredClaim.cells.length + 152) / 136 + 1) * 11351 + 15000) +
      ((24 * (normOf r).1.deferredClaim.cells.length + 152) / 136 + 1) * (blockStepPrice + 3) +
      (11 * (jobsOf (normOf r)).length + 65) + 200 := rfl
  rw [hpp, hjobs, hjl, hn1, hn3]
  unfold blockStepPrice
  simp only [sz] at *
  omega

/-- **The preparation continues as its continuation on the prepared output**: in a program that
holds the preparation shifted by `o`, the start on a continuation, the seed and an output that
parses as a tree output `t` continues, its calls answered by Keccak-f[1600], as the continuation on
the prepared output of `t`, within `4100` a unit of the output's size, `300000` and the
continuation's captured values. -/
theorem preparation_continues {P : MachineProgram} {o : ℕ}
    (hP : HoldsShifted o preparationProgram P) (seed : Digest) (v : MachineValue) (t : TreeOutput)
    (ht : decodeValue v = some t) {j : ℕ} {us : List MachineValue} {out : MachineValue} {c : ℕ}
    (hk : BodyContinues P keccakF j (us ++ [encodeValue (preparedOutput seed t)]) out c) :
    ∃ c', BodyContinues P keccakF o [.closure j us, encodeValue seed, v] out c' ∧
      c' ≤ c + us.length + 4100 * v.size + 300000 := by
  obtain ⟨r, rfl, hs, hp, hl⟩ := raw_of_decode _ t ht
  rw [← preparedWith_keccakF seed r t hs hp hl] at hk
  obtain ⟨c', hc', hle⟩ := start_continues hP keccakF seed r (DecodeFixed.fixed _ ht) hk
  have := preparationPrice_le r t ht hs hl
  exact ⟨c', hc', by simp only [sz] at this; omega⟩

end

end Recursion.Prepare
