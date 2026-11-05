/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Arithmetization.Channels
public import LeanVmSecurity.Semantics.Execution

/-! Natural-multiplicity bus balance and the counted lookup theorem of specification §6. No field-sum balance is used. -/

@[expose] public section

namespace LeanVmSecurity.Arithmetization

open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- The two sides of a channel, with one list occurrence per emitted message. -/
structure ChannelMessages (Message : Type) where
  /-- Messages pushed, including seeds and the initial-state boundary. -/
  pushes : List Message
  /-- Messages pulled, including finalizations and the final-state boundary. -/
  pulls : List Message

/-- Equality of multisets with natural-number multiplicities, independent of field characteristic. -/
def BalancedPair {Message : Type} (messages : ChannelMessages Message) : Prop :=
  messages.pushes.Perm messages.pulls

/-- The three domain-separated channels of the VM. -/
structure Bus where
  /-- Register transitions and their initial/final boundary. -/
  state : ChannelMessages (Regs K)
  /-- Counted reads of write-once memory. -/
  memory : ChannelMessages (MemMsg K)
  /-- Counted reads of the public bytecode. -/
  bytecode : ChannelMessages (BytecodeMsg K)

/-- All three channels balance as multisets over natural multiplicities. -/
def Bus.Balanced (bus : Bus) : Prop :=
  BalancedPair bus.state ∧ BalancedPair bus.memory ∧ BalancedPair bus.bytecode

/-- A counted lookup tuple, without its domain separator. -/
structure LookupRead (n : ℕ) where
  /-- Address of the requested array entry. -/
  address : K
  /-- Counter before this read. -/
  count : K
  /-- Claimed entry coordinates. -/
  value : Vector K n
  deriving DecidableEq

/-- A read increments its multiplicative counter by `g`. -/
def LookupRead.advance {n : ℕ} (read : LookupRead n) : LookupRead n :=
  { read with count := g * read.count }

/-- Seeds, read increments, and finalizations of one array; every occurrence contributes one natural multiplicity. -/
def lookupMessages {n κ : ℕ} (array : Fin (2 ^ κ) → Vector K n)
    (finalize : Fin (2 ^ κ) → K) (reads : List (LookupRead n)) :
    ChannelMessages (LookupRead n) where
  pushes := (List.ofFn fun i ↦ ⟨gpow i, 1, array i⟩) ++ reads.map LookupRead.advance
  pulls := reads ++ (List.ofFn fun i ↦ ⟨gpow i, finalize i, array i⟩)

/-- The two lookup hypotheses checked separately from balance: nonzero read counters and a strict read cap below the generator order. Finalize counters are unrestricted. -/
def LookupConditions {n : ℕ} (reads : List (LookupRead n)) : Prop :=
  (∀ read ∈ reads, read.count ≠ 0) ∧ reads.length < 2 ^ 64 - 1

/-- A small multiset invariant under multiplication by `g` contains only zero counters. -/
theorem invariant_counts_zero (counts : List K)
    (hbalance : (counts.map (g * ·)).Perm counts)
    (hcap : counts.length < 2 ^ 64 - 1) :
    ∀ c ∈ counts, c = 0 := by
  sorry

/-- Counted lookup correctness, including out-of-range address rejection, with no restriction on finalize counters. -/
theorem lookup_sound {n κ : ℕ} (array : Fin (2 ^ κ) → Vector K n)
    (finalize : Fin (2 ^ κ) → K) (reads : List (LookupRead n))
    (hbalance : BalancedPair (lookupMessages array finalize reads))
    (hcounts : LookupConditions reads) :
    ∀ read ∈ reads, ∃ i : Fin (2 ^ κ), read.address = gpow i ∧ read.value = array i := by
  sorry

/-- One directed edge per instruction-row occurrence. Distinct indices retain multiplicities even when the row contents coincide. -/
structure StateEdge where
  /-- State pulled by this row occurrence. -/
  source : Regs K
  /-- State pushed by this row occurrence. -/
  target : Regs K

/-- State-channel flushes, including the unique public boundary edge. -/
def stateMessages (initial final : Regs K) (edges : List StateEdge) :
    ChannelMessages (Regs K) where
  pushes := initial :: edges.map StateEdge.target
  pulls := final :: edges.map StateEdge.source

/-- A walk uses indexed row occurrences once, has no repeated state, and stops at its first visit to the final state. The empty walk is allowed exactly when the two boundaries coincide. -/
def FirstHitWalk (edges : List StateEdge) (initial final : Regs K)
    (walk : List (Fin edges.length)) : Prop :=
  walk.Nodup ∧ ∃ states : List (Regs K),
    states.length = walk.length + 1 ∧ states.Nodup ∧ states.head? = some initial ∧
    states.getLast? = some final ∧
    ∀ j (hj : j < walk.length),
      states[j]? = some (edges[walk[j]]).source ∧
      states[j + 1]? = some (edges[walk[j]]).target ∧ (edges[walk[j]]).source ≠ final

/-- Balance supplies an initial-to-final walk. Removing its row occurrences leaves a balanced collection of closed walks; these need not be reachable from the initial state. -/
theorem state_walk_decomposition (edges : List StateEdge) (initial final : Regs K)
    (hbalance : BalancedPair (stateMessages initial final edges)) :
    ∃ walk, FirstHitWalk edges initial final walk ∧
      let remaining := (List.finRange edges.length).filter (· ∉ walk)
      (remaining.map fun i ↦ (edges[i]).target).Perm
        (remaining.map fun i ↦ (edges[i]).source) := by
  sorry

end LeanVmSecurity.Arithmetization
