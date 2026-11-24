/-
  Recursion.Prepare.Price

  The preparation's price in the size of the raw output.
-/

module

public import Recursion.Prepare.Correct

/-!
# The preparation's price in the output's size

**`preparation_continues`**: in a program that holds the preparation shifted by `o`, a call at
`callPrice` steps, its function `o` on a continuation, the seed and an output that parses as a root
output `t` continues, its calls answered by Keccak-f[1600], as the continuation on the prepared
root of `t` (`preparedRoot`), within `2700` a unit of the output's size, `300000`, the
continuation's captured values, and `callPrice` steps for each of at most `size / 12 + 7` calls.

**`preparationPrice_le`**: on a raw output of size `s` that parses as a root output, the
preparation costs at most `2700 · s + 300000` steps besides its calls' charges: the normalization
`250` a unit; the claim lists' bytes and hashing, `3201 + 5575` a claim, of size at least `6`; the
root statement's preimage and its sponge, `1856 + 2090` a deferred cell, of size at least `5`; and
the key's state and the bodies' own steps once.

**`preparationCalls_le`**: it makes at most `s / 12 + 7` calls, one a block hashed: the key's two
blocks; a claim's `64` bytes in the claim lists, less than half a block for a claim of size at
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

theorem claimJob_le (b : Bytes) (k : ℕ) (hb : b.length = 64 * k) :
    jobStepPrice b ≤ 5575 * k + 16455 := by
  rw [jobStepPrice_eq, hb]
  omega

/-- **The preparation's price** on a raw output of size `s` that parses as a root output: at most
`2700 · s + 300000`. -/
theorem preparationPrice_le (r : RawOutput) (o : RootOutput)
    (ho : decodeValue (encodeValue r) = some o) (hs : normStatement r.statement = o.statement) :
    preparationPrice r ≤ 2700 * sz r + 300000 := by
  have hroot : sz o.statement + sz o.proof ≤ sz r := sz_root_le _ o ho
  have hn1 : (normOf r).1 = o.statement := hs
  have hcl := claims_mul_le_sz o.statement
  have hcells := length_cells o.statement.deferredClaim
  have hx := claimJob_le (xmssListBytes o.statement.claims.xmss) o.statement.claims.xmss.length
    (by rw [length_xmssListBytes])
  have hsp := claimJob_le (sphincsListBytes o.statement.claims.sphincs)
    o.statement.claims.sphincs.length (by rw [length_sphincsListBytes])
  have hjobs : ((jobsOf (normOf r)).map jobStepPrice).sum =
      jobStepPrice (xmssListBytes o.statement.claims.xmss) +
        jobStepPrice (sphincsListBytes o.statement.claims.sphincs) := by
    simp only [jobsOf, claimJobs, hn1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  have hpp : preparationPrice r = 250 * sz r + 6000 + 2 * (blockStepPrice + 2) +
      (3201 * ((normOf r).1.claims.xmss.length + (normOf r).1.claims.sphincs.length) + 35) +
      ((jobsOf (normOf r)).map jobStepPrice).sum +
      (1856 * (normOf r).1.deferredClaim.cells.length +
        (24 * (normOf r).1.deferredClaim.cells.length + 152) / 136 * 6818 + 26351) +
      ((24 * (normOf r).1.deferredClaim.cells.length + 152) / 136 + 1) * (blockStepPrice + 2) +
      50 + 200 := rfl
  rw [hpp, hjobs, hn1]
  unfold blockStepPrice
  simp only [sz] at *
  omega

/-- **The preparation's calls** on a raw output of size `s` that parses as a root output: at most
`s / 12 + 7`, one a block hashed. -/
theorem preparationCalls_le (r : RawOutput) (o : RootOutput)
    (ho : decodeValue (encodeValue r) = some o) (hs : normStatement r.statement = o.statement) :
    12 * preparationCalls r ≤ sz r + 84 := by
  have hsl := sz_root_le _ o ho
  have hn1 : (normOf r).1 = o.statement := hs
  have hcl := claims_mul_le_sz o.statement
  have hcells := length_cells o.statement.deferredClaim
  have hjobs : ((jobsOf (normOf r)).map jobCalls).sum =
      jobCalls (xmssListBytes o.statement.claims.xmss) +
        jobCalls (sphincsListBytes o.statement.claims.sphincs) := by
    simp only [jobsOf, claimJobs, hn1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  have hx : jobCalls (xmssListBytes o.statement.claims.xmss) =
      64 * o.statement.claims.xmss.length / 136 + 1 := by
    simp only [jobCalls, length_xmssListBytes]
  have hsp : jobCalls (sphincsListBytes o.statement.claims.sphincs) =
      64 * o.statement.claims.sphincs.length / 136 + 1 := by
    simp only [jobCalls, length_sphincsListBytes]
  have hpc : preparationCalls r = 2 + ((jobsOf (normOf r)).map jobCalls).sum +
      ((24 * (normOf r).1.deferredClaim.cells.length + 152) / 136 + 1) := rfl
  rw [hpc, hjobs, hx, hsp, hn1]
  simp only [sz] at hsl hcl ⊢
  omega

/-- **The preparation continues as its continuation on the prepared root**: in a program that
holds the preparation shifted by `o`, a call at `callPrice` steps, the start on a continuation, the
seed and an output that parses as a root output `t` continues, its calls answered by
Keccak-f[1600], as the continuation on the prepared root of `t`, within `2700` a unit of the
output's size, `300000` and the continuation's captured values, and `callPrice` steps for each of
at most `size / 12 + 7` calls. -/
theorem preparation_continues {P : MachineProgram} {o : ℕ}
    (hP : HoldsShifted o preparationProgram P) (callPrice : ℕ) (seed : Digest) (v : MachineValue)
    (t : RootOutput) (ht : decodeValue v = some t) {j : ℕ} {us : List MachineValue}
    {out : MachineValue} {c : ℕ}
    (hk : BodyContinues P callPrice keccakF j (us ++ [encodeValue (preparedRoot seed t)]) out c) :
    ∃ c', BodyContinues P callPrice keccakF o [.closure j us, encodeValue seed, v] out c' ∧
      c' ≤ c + us.length + 2700 * v.size + 300000 + callPrice * (v.size / 12 + 7) := by
  obtain ⟨r, rfl, hs, hp⟩ := raw_of_decode _ t ht
  rw [← preparedWith_keccakF seed r t hs hp] at hk
  obtain ⟨c', hc', hle⟩ := start_continues hP callPrice keccakF seed r (DecodeFixed.fixed _ ht) hk
  have := preparationPrice_le r t ht hs
  have hcalls := preparationCalls_le r t ht hs
  have hm : callPrice * preparationCalls r ≤ callPrice * ((encodeValue r).size / 12 + 7) :=
    Nat.mul_le_mul_left _ (by simp only [sz] at hcalls; omega)
  exact ⟨c', hc', by simp only [sz] at this; omega⟩
end

end Recursion.Prepare
