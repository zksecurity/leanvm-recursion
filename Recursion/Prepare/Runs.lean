/-
  Recursion.Prepare.Runs

  The preparation's run in a program that holds it, its calls answered by a permutation.
-/

module

public import Recursion.Prepare.Program

/-!
# The preparation's run

In a program `P` that holds the preparation's program shifted by `o` (`HoldsShifted`), the start
(function `o`) on a continuation `k`, the seed and a raw output continues as `k` on the
prepared output under the permutation (`preparedWith`), a call at `callPrice` steps, within the
preparation's price (`preparationPrice`), `callPrice` steps for each of its calls
(`preparationCalls`) and `k`'s captured values (**`start_continues`**). The bodies are the ones of
`preparationBodies` with their indices raised by `o`; the compiled parts run in `P` as in the
preparation's program, their arguments and values holding no closure.
-/

namespace Recursion.Prepare

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Node
open Recursion.TreeProgram Recursion.ErasureTree Recursion.Salted Common

public section

/-! ## Values the shift leaves as they are -/

theorem enc_fixed {α : Type} [MachineEncoding α] [MachineDecoding α] [LawfulMachineDecoding α]
    [DecodeFixed α] (k : ℕ) (a : α) : MachineValue.shift k (encodeValue a) = encodeValue a :=
  DecodeFixed.fixed k (decodeValue_encodeValue a)

instance : ShiftFixed NodeStatement := ⟨enc_fixed⟩

attribute [simp] ShiftFixed.fixed

theorem length_hashAcc (f : KeccakState → KeccakState) (st : KeccakState) :
    ∀ (xs : List Bytes) (acc : List (Bytes × Digest)),
      (hashAcc f st xs acc).length = xs.length + acc.length
  | [], acc => by simp [hashAcc]
  | x :: xs, acc => by
    rw [hashAcc, length_hashAcc f st xs, List.length_cons, List.length_cons]
    omega

theorem keyBlocks_length (seed : Digest) : ∀ b ∈ keyBlocks seed, b.length ≤ 136 := by
  intro b hb
  simp only [keyBlocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · simp [length_digestBytes']
  · simp

theorem length_rootBlocksOf (seed : Digest) (n : NormOutput)
    (acc : List (Bytes × Digest)) :
    (rootBlocksOf seed n acc).length ≤ (24 * n.1.deferredClaim.cells.length + 168) / 136 + 1 := by
  rw [rootBlocksOf, rootBlocks, length_toBlocks]
  have := rootBytes_length' seed n.1 n.2.2.2 acc
  have := Nat.div_le_div_right (c := 136) this
  omega

section Run

variable {P : MachineProgram} {o : ℕ} (hP : HoldsShifted o preparationProgram P)
  (callPrice : ℕ) (f : Permutation)

include hP

theorem holds_body {p : ℕ × Term} (h : p ∈ preparationBodies) :
    P[p.1 + o]? = some (Term.shift o p.2) :=
  hP p.1 p.2 (preparation_includes p h)

theorem holds_runs {i : ℕ} {args : List MachineValue} {v : MachineValue} {c : ℕ}
    (h : RunsBody preparationProgram i args v c) (ha : args.map (MachineValue.shift o) = args)
    (hv : MachineValue.shift o v = v) : RunsBody P (i + o) args v c := by
  have := runsBody_shift hP h
  rwa [ha, hv] at this

theorem holds_loop :
    P[loopIdx + o]? = some (blocksLoopBody (xorBlockArrC.costIdx + o) (blocksResumeIdx + o)) := by
  rw [holds_body hP (p := (loopIdx, blocksLoopBody (xorBlockArrC.costIdx + 0) (blocksResumeIdx + 0))) (List.mem_append_right _ (by simp))]
  simp [blocksLoopBody, Term.shift, Term.shiftList]

theorem holds_blocksResume :
    P[blocksResumeIdx + o]? = some (blocksResumeBody (loopIdx + o)) := by
  rw [holds_body hP (p := (blocksResumeIdx, blocksResumeBody (loopIdx + 0))) (List.mem_append_right _ (by simp))]
  simp [blocksResumeBody, Term.shift, Term.shiftList]

theorem holds_hash :
    P[hashIdx + o]? = some (hashAllBody (loopIdx + o) (toBlocksC.costIdx + o) (hashResumeIdx + o)) := by
  rw [holds_body hP (p := (hashIdx, hashAllBody (loopIdx + 0) (toBlocksC.costIdx + 0) (hashResumeIdx + 0))) (List.mem_append_right _ (by simp))]
  simp [hashAllBody, Term.shift, Term.shiftList]

theorem holds_hashResume :
    P[hashResumeIdx + o]? = some (hashResumeBody (hashIdx + o) (stateDigestC.costIdx + o)) := by
  rw [holds_body hP (p := (hashResumeIdx, hashResumeBody (hashIdx + 0) (stateDigestC.costIdx + 0))) (List.mem_append_right _ (by simp))]
  simp [hashResumeBody, Term.shift, Term.shiftList]

theorem holds_start : P[o]? = some (startBody o) := by
  have := holds_body hP (p := (0, startBody 0)) (List.mem_append_left _ (List.mem_append_left _
    (by simp)))
  rw [Nat.zero_add] at this
  rw [this]
  simp [startBody, Term.shift, Term.shiftList, zeroStateEnc]

theorem holds_afterKey : P[afterKeyIdx + o]? = some (afterKeyBody o) := by
  rw [holds_body hP (p := (afterKeyIdx, afterKeyBody 0)) (List.mem_append_right _ (by simp))]
  simp [afterKeyBody, Term.shift, Term.shiftList, nilAccEnc, MachineValue.shift, MachineValue.shiftList]

theorem holds_afterHash : P[afterHashIdx + o]? = some (afterHashBody o) := by
  rw [holds_body hP (p := (afterHashIdx, afterHashBody 0)) (List.mem_append_right _ (by simp))]
  simp [afterHashBody, Term.shift, Term.shiftList, zeroStateEnc]

theorem holds_afterRoot : P[afterRootIdx + o]? = some (afterRootBody o) := by
  rw [holds_body hP (p := (afterRootIdx, afterRootBody 0)) (List.mem_append_right _ (by simp))]
  simp [afterRootBody, Term.shift, Term.shiftList]

theorem holds_xor (st : KeccakState) (b : List UInt8) (_hb : b.length ≤ 136) :
    ∃ c, RunsBody P (xorBlockArrC.costIdx + o) [encodeValue st, encodeValue b]
      (encodeValue (xorBlockArr st b)) c ∧ c ≤ b.length + 4867 := by
  have hE := preparation_includesParts
  exact ⟨_, holds_runs hP (xorBlockArrC.costSpec _ (by includes) st b) (by simp) (by simp),
    xorBlockArr_cost _ (by includes) st b⟩

theorem holds_toBlocks (x : Bytes) :
    ∃ c, RunsBody P (toBlocksC.costIdx + o) [encodeValue x] (encodeValue (toBlocks x)) c ∧
      c ≤ x.length / 136 * 6818 + 11351 := by
  have hE := preparation_includesParts
  exact ⟨_, holds_runs hP (toBlocksC.costSpec _ (by includes) x) (by simp) (by simp),
    toBlocks_cost _ (by includes) x⟩

theorem holds_digest (st : KeccakState) :
    RunsBody P (stateDigestC.costIdx + o) [encodeValue st] (encodeValue (stateDigest st)) 34 := by
  have hE := preparation_includesParts
  have h := holds_runs hP (stateDigestC.costSpec _ (by includes) st) (by simp) (by simp)
  have e := stateDigestC.costEq _ (by includes) st
  unfold stateDigestC.costIdx at e
  rw [e] at h
  exact h

/-- **The preparation continues as its continuation on the prepared output**: in a program that
holds the preparation shifted by `o`, a call at `callPrice` steps, the start on a continuation, the
seed and a raw output whose encoding the shift leaves as it is continues as the continuation on
`preparedWith f seed r`, within the preparation's price, `callPrice` steps for each of its calls
and the continuation's captured values. -/
theorem start_continues (seed : Digest) (r : RawOutput)
    (hr : MachineValue.shift o (encodeValue r) = encodeValue r) {j : ℕ} {us : List MachineValue}
    {out : MachineValue} {c : ℕ}
    (hk : BodyContinues P callPrice f j (us ++ [encodeValue (preparedWith f seed r)]) out c) :
    ∃ c', BodyContinues P callPrice f o [.closure j us, encodeValue seed, encodeValue r] out c' ∧
      c' ≤ c + us.length + preparationPrice r + callPrice * preparationCalls r := by
  have hE := preparation_includesParts
  set n := normOf r
  set st := spongeWith f (Vector.replicate 25 0) (keyBlocks seed)
  set acc := hashAcc f st (jobsOf n) []
  set rs := spongeWith f (Vector.replicate 25 0) (rootBlocksOf seed n acc)
  set k : MachineValue := .closure j us
  have hX := holds_xor hP
  have hL := holds_loop hP
  have hR := holds_blocksResume hP
  -- after the root statement's digest
  obtain ⟨pc, hpr, hpc⟩ : ∃ pc, RunsBody P (preparedOfC.costIdx + o)
      [encodeValue n, encodeValue st, encodeValue acc, encodeValue rs]
      (encodeValue (preparedOf n st acc rs)) pc ∧ pc ≤ 11 * acc.length + 80 :=
    ⟨_, holds_runs hP (preparedOfC.costSpec _ (by includes) n st acc rs) (by simp) (by simp),
      preparedOf_cost _ (by includes) n st acc rs⟩
  have hA : BodyContinues P callPrice f (afterRootIdx + o)
      ([k, encodeValue n, encodeValue st, encodeValue acc] ++ [encodeValue rs]) out
      (c + us.length + pc + 7) := by
    obtain ⟨v, p, hv, hc⟩ := hk
    refine ⟨v, p + us.length + pc + 7, ?_, ?_⟩
    · obtain ⟨m, hm⟩ := hv
      refine RunsBody.intro (holds_afterRoot hP) ((Runs.applyClosure (Runs.var rfl)
        (RunsList.cons (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl)
          (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl) RunsList.nil)))) hpr)
          RunsList.nil) ⟨m, hm⟩).cost_eq ?_)
      omega
    · have := hc.shift (us.length + pc + 7)
      simpa only [Nat.add_assoc] using this
  -- the root statement's sponge
  obtain ⟨cL, hLc, hLle⟩ := blocksLoop_continues callPrice f hL hR hX (rootBlocksOf seed n acc)
    (Vector.replicate 25 0) (fun b hb ↦ length_of_mem_toBlocks _ b hb) hA
  obtain ⟨rb, hrb, hrbc⟩ : ∃ rb, RunsBody P (rootBlocksOfC.costIdx + o)
      [encodeValue seed, encodeValue n, encodeValue acc] (encodeValue (rootBlocksOf seed n acc)) rb ∧
      rb ≤ 2120 * n.1.deferredClaim.cells.length +
        (24 * n.1.deferredClaim.cells.length + 168) / 136 * 6818 + limbCount n.2.2.2 + 33500 :=
    ⟨_, holds_runs hP (rootBlocksOfC.costSpec _ (by includes) seed n acc) (by simp) (by simp),
      rootBlocksOf_cost _ (by includes) seed n acc⟩
  have hB : BodyContinues P callPrice f (afterHashIdx + o)
      ([k, encodeValue seed, encodeValue n, encodeValue st] ++ [encodeValue acc]) out
      (cL + rb + 15) := by
    obtain ⟨v, p, hv, hc⟩ := hLc
    refine ⟨v, p + rb + 15, ?_, ?_⟩
    · obtain ⟨m, hm⟩ := hv
      refine RunsBody.intro (holds_afterHash hP) ((Runs.call (RunsList.cons (Runs.closure
        (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl)
          (RunsList.cons (Runs.var rfl) RunsList.nil))))) (RunsList.cons (Runs.val _)
            (RunsList.cons (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl)
              (RunsList.cons (Runs.var rfl) RunsList.nil))) hrb) RunsList.nil))) ⟨m, hm⟩).cost_eq ?_)
      simp only [List.length_cons, List.length_nil]
      omega
    · have := hc.shift (rb + 15)
      simpa only [Nat.add_assoc] using this
  -- the hashing of the listed inputs and the claim lists
  obtain ⟨cH, hHc, hHle⟩ := hashAll_continues callPrice f hL hR (holds_hash hP) (holds_hashResume hP) hX
    (holds_toBlocks hP) (holds_digest hP) st (jobsOf n) [] hB
  obtain ⟨jc, hjb, hjc⟩ : ∃ jc, RunsBody P (jobsOfC.costIdx + o) [encodeValue n]
      (encodeValue (jobsOf n)) jc ∧
      jc ≤ 41 * sz n.2.2.1 + 3201 * (n.1.claims.xmss.length + n.1.claims.sphincs.length) + 50 :=
    ⟨_, holds_runs hP (jobsOfC.costSpec _ (by includes) n) (by simp) (by simp),
      jobsOf_cost _ (by includes) n⟩
  have hC : BodyContinues P callPrice f (afterKeyIdx + o)
      ([k, encodeValue seed, encodeValue n] ++ [encodeValue st]) out (cH + jc + 14) := by
    obtain ⟨v, p, hv, hc⟩ := hHc
    refine ⟨v, p + jc + 14, ?_, ?_⟩
    · obtain ⟨m, hm⟩ := hv
      refine RunsBody.intro (holds_afterKey hP) ((Runs.call (RunsList.cons (Runs.closure
        (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl)
          (RunsList.cons (Runs.var rfl) RunsList.nil))))) (RunsList.cons (Runs.var rfl)
            (RunsList.cons (Runs.call (RunsList.cons (Runs.var rfl) RunsList.nil) hjb)
              (RunsList.cons (Runs.val _) RunsList.nil)))) ⟨m, hm⟩).cost_eq ?_)
      simp only [List.length_cons, List.length_nil]
      omega
    · have := hc.shift (jc + 14)
      simpa only [Nat.add_assoc] using this
  -- the key's sponge
  obtain ⟨cK, hKc, hKle⟩ := blocksLoop_continues callPrice f hL hR hX (keyBlocks seed) (Vector.replicate 25 0)
    (keyBlocks_length seed) hC
  obtain ⟨nc, hnb, hnc⟩ : ∃ nc, RunsBody P (normOfC.costIdx + o) [encodeValue r]
      (encodeValue n) nc ∧ nc ≤ 250 * sz r :=
    ⟨_, holds_runs hP (normOfC.costSpec _ (by includes) r) (by simp [hr]) (by simp),
      normOf_cost _ (by includes) r⟩
  obtain ⟨kc, hkb, hkc⟩ : ∃ kc, RunsBody P (keyBlocksC.costIdx + o) [encodeValue seed]
      (encodeValue (keyBlocks seed)) kc ∧ kc ≤ 6000 :=
    ⟨_, holds_runs hP (keyBlocksC.costSpec _ (by includes) seed) (by simp) (by simp),
      keyBlocks_cost _ (by includes) seed⟩
  refine ⟨cK + nc + kc + 14, ?_, ?_⟩
  · obtain ⟨v, p, hv, hc⟩ := hKc
    refine ⟨v, p + nc + kc + 14, ?_, ?_⟩
    · obtain ⟨m, hm⟩ := hv
      refine RunsBody.intro (holds_start hP) ((Runs.letIn (Runs.call (RunsList.cons (Runs.var rfl)
        RunsList.nil) hnb) (Runs.call (RunsList.cons (Runs.closure (RunsList.cons (Runs.var rfl)
          (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl) RunsList.nil))))
            (RunsList.cons (Runs.val _) (RunsList.cons (Runs.call (RunsList.cons (Runs.var rfl)
              RunsList.nil) hkb) RunsList.nil))) ⟨m, hm⟩)).cost_eq ?_)
      simp only [List.length_cons, List.length_nil]
      omega
    · have := hc.shift (nc + kc + 14)
      simpa only [Nat.add_assoc] using this
  · have hrl := length_rootBlocksOf seed n acc
    have hal : acc.length = (jobsOf n).length := by
      rw [length_hashAcc]; simp
    have hkl : (keyBlocks seed).length = 2 := rfl
    have h1 : (rootBlocksOf seed n acc).length * (blockStepPrice + 2) ≤
        ((24 * n.1.deferredClaim.cells.length + 168) / 136 + 1) * (blockStepPrice + 2) :=
      Nat.mul_le_mul_right _ hrl
    have h2 : callPrice * (rootBlocksOf seed n acc).length ≤
        callPrice * ((24 * n.1.deferredClaim.cells.length + 168) / 136 + 1) :=
      Nat.mul_le_mul_left _ hrl
    simp only [List.length_cons, List.length_nil] at hLle hHle hKle
    rw [hkl] at hKle
    rw [hal] at hpc
    have hpp : preparationPrice r = 250 * sz r + 6000 + 2 * (blockStepPrice + 2) +
        (41 * sz n.2.2.1 + 3201 * (n.1.claims.xmss.length + n.1.claims.sphincs.length) + 50) +
        ((jobsOf n).map jobStepPrice).sum +
        (2120 * n.1.deferredClaim.cells.length +
          (24 * n.1.deferredClaim.cells.length + 168) / 136 * 6818 + limbCount n.2.2.2 + 33500) +
        ((24 * n.1.deferredClaim.cells.length + 168) / 136 + 1) * (blockStepPrice + 2) +
        (11 * (jobsOf n).length + 80) + 200 := rfl
    have hcalls : callPrice * preparationCalls r = callPrice * 2 +
        callPrice * ((jobsOf n).map jobCalls).sum +
        callPrice * ((24 * n.1.deferredClaim.cells.length + 168) / 136 + 1) := by
      show callPrice * (2 + ((jobsOf n).map jobCalls).sum +
        ((24 * n.1.deferredClaim.cells.length + 168) / 136 + 1)) = _
      ring
    rw [hpp, hcalls]
    omega

end Run

end

end Recursion.Prepare
