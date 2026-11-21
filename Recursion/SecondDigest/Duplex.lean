/-
  Recursion.SecondDigest.Duplex

  The seeded verifier with a second public digest follows leanVM's duplex discipline.
-/

import Recursion.SecondDigest.Cost
import LeanVM.Protocol.Rpm.Duplex

/-!
# The duplex discipline of the verifier with a second public digest

The seed call's input for two digests is zero from lane `12` on (`admissibleVm_seedInput₂`), so
the seeded verifier with a second public digest follows leanVM's duplex discipline: its IV query
hashes only, its seed call keeps the zero state's capacity, and the program's run is leanVM's
(`duplexP_runProof`) (`duplexVm_verifierComp₂`).
-/

namespace Recursion.SecondDigest

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier OracleComp

/-- The seed call's input for two digests is zero from lane `12` on. -/
theorem admissibleVm_seedInput₂ (h : List KeccakState) (iv publicInput second : Digest) :
    Rpm.AdmissibleVm h (seedInput₂ iv publicInput second) := by
  refine Or.inl fun i hi ↦ ?_
  have h4 : ¬ (i.val < 4) := by omega
  have h8 : ¬ (i.val < 8) := by omega
  have h12 : ¬ (i.val < 12) := by omega
  simp [seedInput₂, h4, h8, h12]

/-- **The seeded verifier with a second public digest follows the duplex discipline.** -/
theorem duplexVm_verifierComp₂ (bytecode : List K) (publicInput second : Digest) (π : Proof) :
    Rpm.DuplexVm (Rom.verifierComp (leanVmSeed₂ bytecode publicInput second)
      (leanVmVerifierProgram₂ bytecode publicInput second) π) [] := by
  rw [Rpm.duplexVm_iff_duplexP]
  simp only [Rom.verifierComp, Rom.verify, Rom.Seed.run, Rom.Seed.hsRun, leanVmSeed₂, bind_assoc,
    pure_bind]
  refine ((Rpm.hOnly_queryH _).duplexP []).bind fun iv h' hh ↦ ?_
  subst hh
  refine (Rpm.duplexP_queryF_bind _ _ _ _).mpr
    ⟨admissibleVm_seedInput₂ _ _ _ _, fun y ↦ ?_⟩
  exact Rpm.duplexP_runProof _ List.mem_cons_self _

end Recursion.SecondDigest
