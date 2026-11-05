/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Arithmetization.Channels
public import LeanVmSecurity.Semantics.Execution
public import LeanVmSecurity.Arithmetization.Walk
public import Mathlib.Data.List.Perm.Subperm
public import Mathlib.Data.List.FinRange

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

/-- Counted lookup uses g-power counters and fewer reads than the order of g to bind each read to its seeded array entry. -/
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
  classical
  intro c hc
  by_contra hn
  have closed : ∀ j : ℕ, g ^ j * c ∈ counts := by
    intro j
    induction j with
    | zero => simpa only [pow_zero, one_mul] using hc
    | succ j ih =>
      apply hbalance.mem_iff.mp
      exact List.mem_map.mpr ⟨g ^ j * c, ih, by rw [pow_succ', mul_assoc]⟩
  have distinct : (List.ofFn fun j : Fin (2 ^ 64 - 1) ↦ g ^ j.val * c).Nodup := by
    apply List.nodup_ofFn.mpr
    intro i j hij
    exact Fin.ext (gpow_injOn i.isLt j.isLt (mul_right_cancel₀ hn hij))
  have subset : (List.ofFn fun j : Fin (2 ^ 64 - 1) ↦ g ^ j.val * c) ⊆ counts := by
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact closed j.val
  have hlen := (distinct.subperm subset).length_le
  simp only [List.length_ofFn] at hlen
  omega

/-- Counted lookup correctness, including out-of-range address rejection, with no restriction on finalize counters. -/
theorem lookup_sound {n κ : ℕ} (array : Fin (2 ^ κ) → Vector K n)
    (finalize : Fin (2 ^ κ) → K) (reads : List (LookupRead n))
    (hbalance : BalancedPair (lookupMessages array finalize reads))
    (hcounts : LookupConditions reads) :
    ∀ read ∈ reads, ∃ i : Fin (2 ^ κ), read.address = gpow i ∧ read.value = array i := by
  classical
  let bad : LookupRead n → Bool := fun r ↦ decide (¬ ∃ i : Fin (2 ^ κ),
    r.address = gpow i ∧ r.value = array i)
  have seeds : ((List.ofFn fun i : Fin (2 ^ κ) ↦
      (⟨gpow i, 1, array i⟩ : LookupRead n)).filter bad) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    simp only [bad, decide_eq_true_eq, not_not]
    exact ⟨i, rfl, rfl⟩
  have finals : ((List.ofFn fun i : Fin (2 ^ κ) ↦
      (⟨gpow i, finalize i, array i⟩ : LookupRead n)).filter bad) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    simp only [bad, decide_eq_true_eq, not_not]
    exact ⟨i, rfl, rfl⟩
  have filtered := hbalance.filter bad
  change ((lookupMessages array finalize reads).pushes.filter bad).Perm
    ((lookupMessages array finalize reads).pulls.filter bad) at filtered
  simp only [lookupMessages, List.filter_append, seeds, finals, List.nil_append,
    List.append_nil, List.filter_map] at filtered
  have invariant : (((reads.filter bad).map LookupRead.count).map (g * ·)).Perm
      ((reads.filter bad).map LookupRead.count) := by
    simpa only [List.map_map, Function.comp_def, LookupRead.advance] using
      filtered.map LookupRead.count
  have zeros := invariant_counts_zero _ invariant (by
    simp only [List.length_map]
    exact lt_of_le_of_lt (List.length_filter_le _ _) hcounts.2)
  intro r hr
  by_contra hbad
  have hm : r ∈ reads.filter bad := List.mem_filter.mpr ⟨hr, by simpa only [bad,
    decide_eq_true_eq] using hbad⟩
  exact hcounts.1 r hr (zeros r.count (List.mem_map.mpr ⟨r, hm, rfl⟩))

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
  classical
  have hm (f : StateEdge → Regs K) :
      (List.finRange edges.length).map (fun i ↦ f edges[i]) = edges.map f := by
    rw [← List.ofFn_eq_map]
    change List.ofFn (f ∘ fun i : Fin edges.length ↦ edges[i]) = _
    rw [← List.map_ofFn]
    simp only [Fin.getElem_fin, List.ofFn_getElem]
  obtain ⟨walk, hw, hn, hs, _, hr⟩ := balanced_walk_decomposition
    (fun i : Fin edges.length ↦ (edges[i]).source)
    (fun i : Fin edges.length ↦ (edges[i]).target)
    (List.finRange edges.length) (List.nodup_finRange _) initial final (by
      simpa only [hm, BalancedPair, stateMessages] using hbalance)
  refine ⟨walk, ⟨hn, walk.map (fun i ↦ (edges[i]).source) ++ [final], ?_, hs,
    hw.coordinates.1, hw.coordinates.2.1, ?_⟩, ?_⟩
  · simp only [List.length_append, List.length_map, List.length_singleton]
  · intro j hj
    refine ⟨(hw.coordinates.2.2 j hj).1, (hw.coordinates.2.2 j hj).2, ?_⟩
    have hmem : (edges[walk[j]]).source ∈ walk.map (fun i ↦ (edges[i]).source) :=
      List.mem_map.mpr ⟨walk[j], List.getElem_mem hj, rfl⟩
    exact fun heq ↦ (List.nodup_append.mp hs).2.2 _ hmem _ (by simp) heq
  · simpa using hr

end LeanVmSecurity.Arithmetization
