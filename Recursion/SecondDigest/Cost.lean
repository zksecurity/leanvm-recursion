/-
  Recursion.SecondDigest.Cost

  The cost of the verifier with a second public digest: leanVM's count of queries, `12674`.
-/

module

public import LeanVM.SecondDigest.Claims
public import LeanVM.Protocol.Verifier.Cost

/-!
# The cost of the verifier with a second public digest

The phase for two digests is the layout check and one challenge, as leanVM's phase is one
challenge, and its claims are on the memory's columns (`costs_publicInputPhase₂`). So
`verify_execution` with a second public digest costs what leanVM's does (`costs_verifyExecution₂`,
by leanVM's composition), and the seeded verifier with a second public digest makes at most
`leanVmQueryBound = 12674` queries on every proof (`isTotalQueryBound_leanVm₂`).
-/

namespace Recursion.SecondDigest

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier OracleComp

@[expose] public section

/-- **The public-input phase for two digests**: the layout check and one challenge; its claims are
on the memory's columns. -/
theorem costs_publicInputPhase₂ {height : ℕ} (layout : Layout) (publicInput second : Digest) :
    VerifierProgram.Costs height (publicInputPhase₂ layout publicInput second) 4
      fun cl ↦ ClaimsShort cl := by
  rw [publicInputPhase₂_eq]
  refine VerifierProgram.Costs.seq (VerifierProgram.Costs.require (n := 0) _) (fun _ _ ↦
    VerifierProgram.Costs.seq VerifierProgram.Costs.sampleE (fun _ _ ↦ ?_) (by omega)) (by omega)
  intro c hc hcol
  exfalso
  have hbase : ∀ x ∈ keccakOutputColumns, 6 ≤ x := by
    intro x hx
    simp only [keccakOutputColumns, List.mem_map] at hx
    obtain ⟨_, -, rfl⟩ := hx
    have : 6 ≤ globalColumnBases.getD opKeccak 0 := by decide
    omega
  have hmem : c.column < 3 := by
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      simp only [EndToEnd.Front.pubClaims, List.getElem_zipWith]
      have hi' : i < 3 := by simp [EndToEnd.Front.pubClaims] at hi; omega
      interval_cases i <;> simp [memory0, memory1, memory2]
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      simp only [secondClaims, List.getElem_zipWith]
      have hi' : i < 3 := by simp [secondClaims] at hi; omega
      interval_cases i <;> simp [memory0, memory1, memory2]
  have := hbase _ hcol
  omega

/-- **The cost of `verify_execution` with a second public digest**: leanVM's. -/
theorem costs_verifyExecution₂ (bytecode : List K) (publicInput second : Digest) :
    VerifierProgram.Costs costHeight (verifyExecutionClaims₂ computedBytecodeValue bytecode
        publicInput second) leanVmCost
      fun _ ↦ True := by
  unfold leanVmCost
  refine VerifierProgram.Costs.seq (costs_readSizes bytecode) (fun p hp ↦ ?_) (by omega)
  obtain ⟨layout, logInverseRate⟩ := p
  obtain ⟨hl, -, -, -, -⟩ := hp
  refine VerifierProgram.Costs.seq (costs_commitStack _ _ fun levels h ↦ (ladder_cost _ _ levels
      h).2.1)
    (fun _ _ ↦ VerifierProgram.Costs.seq (costs_verifyBusBalance_le hl) (fun bus hbus ↦
        VerifierProgram.Costs.seq
      (costs_tablePhase hl bus hbus) (fun claims hcl ↦ VerifierProgram.Costs.seq
        (costs_publicInputPhase₂ layout publicInput second) (fun publicClaims hpc ↦
          VerifierProgram.Costs.seq (costs_keccakPhase layout _ ?_) (fun r _ ↦ ?_) ?_) ?_)
              ?_) ?_) ?_
  · intro c hc hcol
    rcases List.mem_append.mp hc with hc | hc
    · exact hcl c hc hcol
    · exact hpc c hc hcol
  · obtain ⟨claims', keccakPoint, keccakSlices⟩ := r
    refine VerifierProgram.Costs.seq (costs_ringSwitch keccakPoint keccakSlices) (fun r _ ↦ ?_) ?_
    · obtain ⟨ringTarget, ringWeight⟩ := r
      exact costs_verifyStackedOpening _ _ _ whirBound fun levels h ↦
        ⟨(ladder_cost _ _ levels h).1, (ladder_cost _ _ levels h).2.2.1,
          (ladder_cost _ _ levels h).2.2.2⟩
    · omega
  all_goals omega

/-- **The cost of the verifier program with a second public digest**: leanVM's `leanVmCost`. -/
theorem costLE_leanVmProgram₂ (bytecode : List K) (publicInput second : Digest) :
    (leanVmVerifierProgram₂ bytecode publicInput second).CostLE costHeight leanVmCost := by
  rw [leanVmProgram₂_eq]
  exact VerifierProgram.Costs.seq (costs_verifyExecution₂ bytecode publicInput second) (fun _ _ ↦
      trivial) le_rfl

/-- **The seeded verifier with a second public digest makes at most `leanVmQueryBound = 12674`
queries** to the random oracles on every proof. -/
theorem isTotalQueryBound_leanVm₂ (bytecode : List K) (publicInput second : Digest) (π : Proof) :
    IsTotalQueryBound
      (Rom.verifierComp (leanVmSeed₂ bytecode publicInput second)
        (leanVmVerifierProgram₂ bytecode publicInput second) π)
      leanVmQueryBound :=
  isTotalQueryBound_verifierComp (costLE_leanVmProgram₂ bytecode publicInput second) _ π

end
end Recursion.SecondDigest
