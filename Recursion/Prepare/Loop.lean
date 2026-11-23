/-
  Recursion.Prepare.Loop

  The sponge's loop and the hashing of a list, in the protocol of oracle programs, with their runs
  and prices.
-/

module

public import Recursion.Prepare.SpongeCost
public import Recursion.Salted.Continues

/-!
# The sponge's loop and the hashing of a list

Two loops in the protocol of oracle programs, each a pair of bodies: a loop that ends a round, and
its resumption, the continuation of the round's call.

* **The sponge's loop** (`blocksLoopBody`), on a continuation `k`, a state and a list of blocks: on
  a block, the round ends with a forward query at the block XORed into the state
  (`xorBlockArr`), its continuation the resumption (`blocksResumeBody`) capturing `k` and the
  remaining blocks, which runs the loop on the answer and the remaining blocks; on no block, `k`
  applied to the state. **`blocksLoop_continues`**: the loop continues as `k` on the sponge's state
  (`spongeWith`), a call at `callPrice` steps, at most `blockStepPrice` steps a block and its call's
  two captured values, and `callPrice` steps a block for its call.
* **The hashing of a list** (`hashAllBody`), on a continuation, a state, a list of byte strings and
  an accumulator: on a byte string `x`, the sponge's loop on its blocks (`toBlocks`) from the state,
  its continuation the resumption (`hashResumeBody`) that puts `x` and the final state's digest in
  front of the accumulator and hashes the rest; on none, the continuation applied to the
  accumulator. **`hashAll_continues`**: it continues as the continuation on `hashAcc`, at most each
  byte string's `jobStepPrice` and `callPrice` steps for each of its `jobCalls` blocks.
-/

namespace Recursion.Prepare

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Node
open Recursion.TreeProgram Recursion.ErasureTree Recursion.Salted Common

public section

/-! ## The bodies -/

/-- **The sponge's loop**, on a continuation (position `0`), a state (`1`) and a list of blocks
(`2`), the block's XOR (`xorBlockArr`) at `xorIdx`, its resumption at `resumeIdx`. -/
@[expose] def blocksLoopBody (xorIdx resumeIdx : ℕ) : Term :=
  .case (.position 2)
    [.applyClosure (.position 0) [.position 1],
     .constructor 1 [.constructor 0 [.call xorIdx [.position 3, .position 0]],
       .closure resumeIdx [.position 2, .position 1]]]

/-- **The sponge's resumption**, on the continuation (position `0`), the remaining blocks (`1`) and
the permutation's answer (`2`): the loop at `loopIdx`. -/
@[expose] def blocksResumeBody (loopIdx : ℕ) : Term :=
  .call loopIdx [.position 0, .position 2, .position 1]

/-- **The hashing of a list**, on a continuation (position `0`), a state (`1`), a list of byte
strings (`2`) and an accumulator (`3`), the sponge's loop at `loopIdx`, the blocks of a byte string
(`toBlocks`) at `blocksIdx`, the resumption at `resumeIdx`. -/
@[expose] def hashAllBody (loopIdx blocksIdx resumeIdx : ℕ) : Term :=
  .case (.position 2)
    [.applyClosure (.position 0) [.position 3],
     .call loopIdx [.closure resumeIdx [.position 2, .position 3, .position 1, .position 5,
         .position 0],
       .position 3, .call blocksIdx [.position 0]]]

/-- **The hashing's resumption**, on the continuation (position `0`), the state (`1`), the
remaining byte strings (`2`), the accumulator (`3`), the byte string hashed (`4`) and its final
state (`5`): the hashing at `hashIdx` of the rest, the byte string and its digest (`stateDigest`,
at `digestIdx`) in front of the accumulator. -/
@[expose] def hashResumeBody (hashIdx digestIdx : ℕ) : Term :=
  .call hashIdx [.position 0, .position 1, .position 2,
    .constructor 1 [.constructor 0 [.position 4, .call digestIdx [.position 5]],
      .position 3]]

/-! ## The hashing's value -/

/-- **The hashing's accumulator**: each byte string with the digest of the sponge on its blocks
from `st`, put in front of the accumulator in turn. -/
@[expose] def hashAcc (f : KeccakState → KeccakState) (st : KeccakState) :
    List Bytes → List (Bytes × Digest) → List (Bytes × Digest)
  | [], acc => acc
  | x :: xs, acc => hashAcc f st xs ((x, stateDigest (spongeWith f st (toBlocks x))) :: acc)

/-! ## The runs -/

/-- **The steps of a block in the sponge's loop**, besides the call's charge and its two captured
values: the block's XOR, at most `136 + 4867`, and the loop's and the resumption's own `21`. -/
@[expose] def blockStepPrice : ℕ := 5024

/-- **The calls of a byte string in the hashing**: one a block, `⌊length / 136⌋ + 1`. -/
@[expose] def jobCalls (x : Bytes) : ℕ := x.length / 136 + 1

/-- **The steps of a byte string in the hashing**, besides its calls' charges: its blocks cut, at
most `6818` a whole block and `11351` for the last; each block's steps and its call's two captured
values; and the hashing's and its resumption's own `77`. -/
@[expose] def jobStepPrice (x : Bytes) : ℕ :=
  x.length / 136 * 6818 + 11351 + jobCalls x * (blockStepPrice + 2) + 77

section Runs

variable {P : MachineProgram} (callPrice : ℕ) (f : Permutation)

theorem decode_forward (x : KeccakState) :
    decodeValue (MachineValue.constructor 0 [encodeValue x]) = some (PermutationQuery.forward x) := by
  show (decodeValue (encodeValue x) : Option KeccakState).map PermutationQuery.forward = _
  rw [decodeValue_encodeValue]
  rfl

/-- **The sponge's loop continues as its continuation on the sponge's state**, a call at
`callPrice` steps: on blocks of at most `136` bytes, at most `blockStepPrice` steps and the call's
two captured values a block, the continuation's captured values and `5`, and `callPrice` steps a
block for its call. -/
theorem blocksLoop_continues {xorIdx loopIdx resumeIdx : ℕ}
    (hL : P[loopIdx]? = some (blocksLoopBody xorIdx resumeIdx))
    (hR : P[resumeIdx]? = some (blocksResumeBody loopIdx))
    (hX : ∀ st b, b.length ≤ 136 → ∃ c, RunsBody P xorIdx [encodeValue st, encodeValue b]
      (encodeValue (xorBlockArr st b)) c ∧ c ≤ b.length + 4867)
    {j : ℕ} {us : List MachineValue} {out : MachineValue} {c : ℕ} :
    ∀ (blocks : List (List UInt8)) (st : KeccakState), (∀ b ∈ blocks, b.length ≤ 136) →
      BodyContinues P callPrice f j (us ++ [encodeValue (spongeWith f st blocks)]) out c →
      ∃ c', BodyContinues P callPrice f loopIdx [.closure j us, encodeValue st,
          encodeValue blocks] out c' ∧
        c' ≤ c + us.length + 5 + blocks.length * (blockStepPrice + 2) +
          callPrice * blocks.length := by
  intro blocks
  induction blocks with
  | nil =>
    intro st _ ⟨v, p, hv, hc⟩
    refine ⟨c + us.length + 5, ⟨v, p + us.length + 5, ?_, ?_⟩, by simp⟩
    · obtain ⟨n, hn⟩ := hv
      refine RunsBody.intro hL ((Runs.case (k := 0) (fs := []) (Runs.var rfl) rfl
        (Runs.applyClosure (Runs.var rfl) (RunsList.cons (Runs.var rfl) RunsList.nil)
          ⟨n, hn⟩)).cost_eq ?_)
      simp only [List.length_nil]
      omega
    · have := hc.shift (us.length + 5)
      rwa [← Nat.add_assoc, ← Nat.add_assoc] at this
  | cons b bs ih =>
    intro st hb hk
    obtain ⟨c₁, ⟨v₁, p₁, hv₁, hc₁⟩, hle⟩ :=
      ih (f (xorBlockArr st b)) (fun b' h ↦ hb b' (List.mem_cons_of_mem _ h)) hk
    have hb136 := hb b List.mem_cons_self
    obtain ⟨xc, hxs, hxc⟩ := hX st b hb136
    -- the round
    have hround : RunsBody P loopIdx [.closure j us, encodeValue st, encodeValue (b :: bs)]
        (.constructor 1 [.constructor 0 [encodeValue (xorBlockArr st b)],
          .closure resumeIdx [.closure j us, encodeValue bs]]) (xc + 17) := by
      refine RunsBody.intro hL ((Runs.case (k := 1) (fs := [encodeValue b, encodeValue bs])
        (Runs.var rfl) rfl (Runs.ctor (RunsList.cons (Runs.ctor (RunsList.cons
          (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl) RunsList.nil)) hxs)
          RunsList.nil)) (RunsList.cons (Runs.closure (RunsList.cons (Runs.var rfl)
            (RunsList.cons (Runs.var rfl) RunsList.nil))) RunsList.nil)))).cost_eq ?_)
      simp only [List.length_cons, List.length_nil]
      omega
    -- the resumption
    have hres : RunsBody P resumeIdx ([.closure j us, encodeValue bs] ++
        [encodeValue (permutationAnswer f (.forward (xorBlockArr st b)))]) v₁ (p₁ + 4) := by
      obtain ⟨n, hn⟩ := hv₁
      refine RunsBody.intro hR ((Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
        (Runs.var rfl) (RunsList.cons (Runs.var rfl) RunsList.nil))) ⟨n, hn⟩).cost_eq ?_)
      omega
    refine ⟨c₁ + (xc + 23 + callPrice), ⟨_, _, hround, .call (decode_forward _) hres ?_⟩, ?_⟩
    · have := hc₁.shift (xc + 23 + callPrice)
      rwa [show p₁ + (xc + 23 + callPrice) = xc + 17 + (p₁ + 4) +
        [MachineValue.closure j us, encodeValue bs].length + callPrice by simp; omega] at this
    · have e : (bs.length + 1) * (blockStepPrice + 2) =
          bs.length * (blockStepPrice + 2) + (blockStepPrice + 2) := by ring
      have e' : callPrice * (bs.length + 1) = callPrice * bs.length + callPrice := by ring
      simp only [List.length_cons]
      rw [e, e']
      unfold blockStepPrice at hle ⊢
      omega

/-- **The hashing of a list continues as its continuation on the accumulator**, a call at
`callPrice` steps: at most each byte string's `jobStepPrice`, the continuation's captured values
and `5`, and `callPrice` steps for each of the byte strings' `jobCalls` calls. -/
theorem hashAll_continues {xorIdx blocksIdx digestIdx loopIdx resumeIdx hashIdx hresIdx : ℕ}
    (hL : P[loopIdx]? = some (blocksLoopBody xorIdx resumeIdx))
    (hR : P[resumeIdx]? = some (blocksResumeBody loopIdx))
    (hH : P[hashIdx]? = some (hashAllBody loopIdx blocksIdx hresIdx))
    (hHR : P[hresIdx]? = some (hashResumeBody hashIdx digestIdx))
    (hX : ∀ st b, b.length ≤ 136 → ∃ c, RunsBody P xorIdx [encodeValue st, encodeValue b]
      (encodeValue (xorBlockArr st b)) c ∧ c ≤ b.length + 4867)
    (hT : ∀ x : Bytes, ∃ c, RunsBody P blocksIdx [encodeValue x] (encodeValue (toBlocks x)) c ∧
      c ≤ x.length / 136 * 6818 + 11351)
    (hD : ∀ st, RunsBody P digestIdx [encodeValue st] (encodeValue (stateDigest st)) 34)
    (st : KeccakState)
    {j : ℕ} {us : List MachineValue} {out : MachineValue} {c : ℕ} :
    ∀ (xs : List Bytes) (acc : List (Bytes × Digest)),
      BodyContinues P callPrice f j (us ++ [encodeValue (hashAcc f st xs acc)]) out c →
      ∃ c', BodyContinues P callPrice f hashIdx [.closure j us, encodeValue st, encodeValue xs,
          encodeValue acc] out c' ∧
        c' ≤ c + us.length + 5 + (xs.map jobStepPrice).sum +
          callPrice * (xs.map jobCalls).sum := by
  intro xs
  induction xs with
  | nil =>
    intro acc ⟨v, p, hv, hc⟩
    refine ⟨c + us.length + 5, ⟨v, p + us.length + 5, ?_, ?_⟩, by simp⟩
    · obtain ⟨n, hn⟩ := hv
      refine RunsBody.intro hH ((Runs.case (k := 0) (fs := []) (Runs.var rfl) rfl
        (Runs.applyClosure (Runs.var rfl) (RunsList.cons (Runs.var rfl) RunsList.nil)
          ⟨n, hn⟩)).cost_eq ?_)
      simp only [List.length_nil]
      omega
    · have := hc.shift (us.length + 5)
      rwa [← Nat.add_assoc, ← Nat.add_assoc] at this
  | cons x xs ih =>
    intro acc hk
    obtain ⟨c₁, ⟨v₁, p₁, hv₁, hc₁⟩, hle⟩ :=
      ih ((x, stateDigest (spongeWith f st (toBlocks x))) :: acc) hk
    -- the resumption on the final state
    have hds := hD (spongeWith f st (toBlocks x))
    have hres : BodyContinues P callPrice f hresIdx
        ([.closure j us, encodeValue st, encodeValue xs, encodeValue acc, encodeValue x] ++
          [encodeValue (spongeWith f (st) (toBlocks x))]) out (c₁ + 48) := by
      refine ⟨v₁, p₁ + 48, ?_, ?_⟩
      · obtain ⟨n, hn⟩ := hv₁
        refine RunsBody.intro hHR ((Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
          (Runs.var rfl) (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.ctor (RunsList.cons
            (Runs.ctor (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.call (RunsList.cons
              (Runs.var rfl) RunsList.nil) hds) RunsList.nil))) (RunsList.cons (Runs.var rfl)
                RunsList.nil))) RunsList.nil)))) ⟨n, hn⟩).cost_eq ?_)
        simp only [List.length_cons, List.length_nil]
        omega
      · exact hc₁.shift 48
    obtain ⟨c₂, ⟨v₂, p₂, hv₂, hc₂⟩, hle₂⟩ := blocksLoop_continues callPrice f hL hR hX (toBlocks x) st
      (length_of_mem_toBlocks x) hres
    obtain ⟨tc, hts, htc⟩ := hT x
    simp only [List.length_cons, List.length_nil] at hle₂
    refine ⟨c₂ + tc + 19, ⟨v₂, p₂ + tc + 19, ?_, ?_⟩, ?_⟩
    · obtain ⟨n, hn⟩ := hv₂
      refine RunsBody.intro hH ((Runs.case (k := 1) (fs := [encodeValue x, encodeValue xs])
        (Runs.var rfl) rfl (Runs.call (RunsList.cons (Runs.closure (RunsList.cons (Runs.var rfl)
          (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl) (RunsList.cons
            (Runs.var rfl) (RunsList.cons (Runs.var rfl) RunsList.nil)))))) (RunsList.cons
              (Runs.var rfl) (RunsList.cons (Runs.call (RunsList.cons (Runs.var rfl) RunsList.nil)
                hts) RunsList.nil))) ⟨n, hn⟩)).cost_eq ?_)
      simp only [List.length_cons, List.length_nil]
      omega
    · have := hc₂.shift (tc + 19)
      rwa [← Nat.add_assoc, ← Nat.add_assoc] at this
    · rw [length_toBlocks] at hle₂
      have hj : jobStepPrice x = x.length / 136 * 6818 + 11351 +
          (x.length / 136 + 1) * (blockStepPrice + 2) + 77 := rfl
      have hjc : jobCalls x = x.length / 136 + 1 := rfl
      have e : callPrice * (jobCalls x + (xs.map jobCalls).sum) =
          callPrice * (x.length / 136 + 1) + callPrice * (xs.map jobCalls).sum := by
        rw [hjc]; ring
      simp only [List.map_cons, List.sum_cons]
      rw [e]
      omega

end Runs

end

end Recursion.Prepare
