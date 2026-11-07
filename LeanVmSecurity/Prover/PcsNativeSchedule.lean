/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.PcsNativePhase

/-! The native six-then-four ladder as an indexed mathematical WHIR schedule. -/
set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
@[expose] public section
namespace LeanVmSecurity.Prover.PcsNative
open LeanVmSecurity.Field

/-- A native boundary ladder with its exact coefficient dimension, rate and query counts. -/
inductive BoundarySchedule : Nat → Nat → Type
  /-- At most five remaining variables are transmitted as plaintext. -/
  | last (vars rate count : Nat) (bounds : 2 ≤ vars ∧ vars ≤ 5) (dimension : vars+rate < 64) :
      BoundarySchedule vars rate
  /-- Every nonterminal boundary introduces a successor with four interleaved variables. -/
  | more (vars rate count : Nat) (lower : 2 ≤ vars) (nonterminal : 5 < 4+vars)
      (dimension : 4+vars+rate < 64) (rest : BoundarySchedule vars (rate+3)) :
      BoundarySchedule (4+vars) rate

/-- The ordered production query count at every reached native boundary. -/
def BoundarySchedule.counts : {vars rate : Nat} → BoundarySchedule vars rate → List Nat
  | _, _, .last _ _ count _ _ => [count]
  | _, _, .more _ _ count _ _ _ rest => count :: rest.counts

/-- Prepend a lane block to the exact native ladder in ArkLib's existing WHIR protocol. -/
@[reducible] def BoundarySchedule.full {vars rate : Nat} (schedule : BoundarySchedule vars rate) (lanes : Nat) :
    Whir.Schedule K (lanes+vars) :=
  match schedule with
  | .last vars rate count _ hd => .last lanes vars (LeanVmSecurity.Pcs.encoding vars rate hd.le) count
  | .more vars rate count _ _ hd rest =>
      .more lanes (LeanVmSecurity.Pcs.encoding (4+vars) rate hd.le) count (rest.full 4)

/-- Transporting a native coefficient dimension preserves every tabulated query count. -/
theorem BoundarySchedule.counts_cast {vars other rate : Nat} (eq : vars = other)
    (schedule : BoundarySchedule vars rate) : (eq ▸ schedule).counts = schedule.counts := by
  subst other
  rfl

/-- Construct the native ladder from a complete query-count list of the production length. -/
def BoundarySchedule.create (vars rate : Nat) (lower : 2 ≤ vars) (dimension : vars+rate < 64)
    (counts : List Nat) (length : counts.length = (vars-2)/4+1) : BoundarySchedule vars rate :=
  match counts with
  | [] => by simp only [List.length_nil] at length; omega
  | count :: counts =>
    if terminal : vars ≤ 5 then .last vars rate count ⟨lower, terminal⟩ dimension
    else
      have shift : 4+(vars-4) = vars := by omega
      shift ▸ .more (vars-4) rate count (by omega) (by omega) (by omega)
        (create (vars-4) (rate+3) (by omega) (by omega) counts (by
          simp only [List.length_cons] at length
          omega))
termination_by vars

/-- The indexed ladder retains every supplied production query count in order. -/
theorem BoundarySchedule.create_counts (vars rate : Nat) (lower : 2 ≤ vars)
    (dimension : vars+rate < 64) (counts : List Nat) (length : counts.length = (vars-2)/4+1) :
    (create vars rate lower dimension counts length).counts = counts := by
  cases counts with
  | nil => simp only [List.length_nil] at length; omega
  | cons count counts =>
    rw [create.eq_def]
    dsimp only
    split
    · rename_i terminal
      have empty : counts = [] := by
        have : counts.length = 0 := by
          simp only [List.length_cons] at length
          omega
        exact List.length_eq_zero_iff.mp this
      subst counts
      rfl
    · rw [counts_cast]
      change count :: (create (vars-4) (rate+3) _ _ counts _).counts = count :: counts
      rw [create_counts]
termination_by vars

/-- The native initial boundary uses precisely the checked production query table. -/
def productionBoundarySchedule (logN rate : Nat) (bounds : 15 ≤ logN ∧ logN ≤ 28)
    (rates : 1 ≤ rate ∧ rate ≤ 4) : BoundarySchedule (logN-6) rate :=
  BoundarySchedule.create (logN-6) rate (by omega) (by omega)
    (Instance.productionQueries ⟨rate-1, by omega⟩ ⟨logN-15, by omega⟩) (by
      rw [Instance.productionQueries_length]
      dsimp only
      omega)

/-- The indexed production ladder consumes the exact finite native query table. -/
theorem productionBoundarySchedule_counts (logN rate : Nat) (bounds : 15 ≤ logN ∧ logN ≤ 28)
    (rates : 1 ≤ rate ∧ rate ≤ 4) :
    (productionBoundarySchedule logN rate bounds rates).counts =
      Instance.productionQueries ⟨rate-1, by omega⟩ ⟨logN-15, by omega⟩ :=
  BoundarySchedule.create_counts ..

end LeanVmSecurity.Prover.PcsNative
