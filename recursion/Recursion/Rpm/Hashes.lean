/-
  Recursion.Rpm.Hashes

  Hashing a list of inputs and keeping the digests: the answers the experiment reads, their
  discipline, their cost, and their agreement with the log.
-/

import Recursion.Rpm.Bridge

/-!
# Hashing inputs, keeping the answers

`hashEach xs` hashes every input of `xs` with Keccak-256 and returns the digests; `answersOf xs
ds` is the answer table they make. It makes no permutation call, so it keeps the duplex
discipline; a hash of `x` costs `x.length / 136 + 1` permutation calls (`hashBlocks`). With the
digests read from a log, every answer of the table is the log's (`lookH_of_answersOf`).
-/

namespace Recursion.Rpm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom
open LeanVM.Rpm
open OracleComp OracleSpec

/-- **Hash every input**, keeping the digests. -/
def hashEach : List Bytes → OracleComp KeccakCalls (List Digest)
  | [] => pure []
  | x :: xs => callKeccak256 x >>= fun d ↦ (fun ds ↦ d :: ds) <$> hashEach xs

/-- The answer table of inputs and their digests. -/
def answersOf (xs : List Bytes) (ds : List Digest) : Bytes → Option Digest :=
  fun x ↦ ((xs.zip ds).find? (·.1 = x)).map (·.2)

theorem mem_of_answersOf {xs : List Bytes} {ds : List Digest} {x : Bytes} {d : Digest}
    (h : answersOf xs ds x = some d) : (x, d) ∈ xs.zip ds := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have h1 := List.find?_some hp
  simp only [decide_eq_true_eq] at h1
  rw [← h1]
  exact List.mem_of_find?_eq_some hp

theorem lookH_of_hashEach (ℓ : Log) :
    ∀ (xs : List Bytes) (ds : List Digest), simulateQ (lookImpl ℓ) (hashEach xs) = some ds →
      ∀ p ∈ xs.zip ds, lookH ℓ p.1 = some p.2
  | [], ds, _, p, hp => by simp at hp
  | x :: xs, ds, h, p, hp => by
    rw [hashEach, simulateQ_bind] at h
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    rw [simulateQ_map] at h
    obtain ⟨ds', hds', rfl⟩ := Option.map_eq_some_iff.mp h
    rw [simulateQ_queryH] at hd
    rcases List.mem_cons.mp (by simpa using hp) with rfl | hp'
    · exact hd
    · exact lookH_of_hashEach ℓ xs ds' hds' p (by simpa using hp')

/-- **The table's answers are the log's.** -/
theorem lookH_of_answersOf {ℓ : Log} {xs : List Bytes} {ds : List Digest}
    (h : simulateQ (lookImpl ℓ) (hashEach xs) = some ds) {x : Bytes} {d : Digest}
    (hx : answersOf xs ds x = some d) : lookH ℓ x = some d :=
  lookH_of_hashEach ℓ xs ds h _ (mem_of_answersOf hx)

theorem isTotalQueryBound_hashEach :
    ∀ xs : List Bytes, IsTotalQueryBound (hashEach xs) xs.length
  | [] => trivial
  | x :: xs => by
    rw [hashEach, List.length_cons, Nat.add_comm]
    exact isTotalQueryBound_bind
      (isTotalQueryBound_query_bind_iff.mpr ⟨by omega, fun _ ↦ trivial⟩) fun _ ↦
        (isQueryBound_map_iff _ _ _ _ _).mpr (isTotalQueryBound_hashEach xs)

theorem duplexVm_hashEach : ∀ xs : List Bytes, DuplexVm (hashEach xs) []
  | [] => trivial
  | x :: xs => by
    rw [hashEach]
    refine (duplexVm_query_bind (.inl x) _ []).mpr fun _ ↦ ?_
    rw [map_eq_bind_pure_comp]
    exact (duplexVm_hashEach xs).bind fun _ ↦ trivial

/-- Hashing inputs of at most `b` bytes costs at most `b / 136 + 1` permutation calls each. -/
theorem cost_hashEach (b : ℕ) :
    ∀ xs : List Bytes, (∀ x ∈ xs, x.length ≤ b) →
      Common.QueryCostAtMost (hashEach xs) hashBlocks (xs.length * (b / 136 + 1))
  | [], _ => trivial
  | x :: xs, h => by
    rw [hashEach, List.length_cons, Nat.succ_mul, Nat.add_comm]
    refine ((Common.isWeightBound_query hashBlocks (.inl x)).mono ?_).bind fun _ ↦
      Common.isWeightBound_map _ (cost_hashEach b xs fun y hy ↦ h y (List.mem_cons_of_mem _ hy))
    have := h x (List.mem_cons_self ..)
    show x.length / 136 + 1 ≤ b / 136 + 1
    have := Nat.div_le_div_right (c := 136) this
    omega

end Recursion.Rpm
