/-
  Recursion.Total

  The compiled verifier with total answers: run in `Option` with every hash and permutation call
  answered, it is the run in `Id`.
-/

module

public import RecursionStatement.Events
public import LeanVM.Protocol.WithHashBridge

/-!
# Total answers

The random-oracle reading of the verifier (`Rom.verify` in `Option`) answers its calls from
partial tables. With tables that answer every call it is `Verifier.verify`, run in `Id`
(`verify_total`), and at Keccak-256 and Keccak-f[1600] it is the Lean model of leanVM's verifier
(`verify_keccak`).
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

section Total

variable (H : Bytes → Digest) (F : KeccakState → KeccakState)

theorem duplex_total (sp : Sponge) :
    duplex (m := Option) (fun s ↦ some (F s)) sp = some (duplex (m := Id) F sp) := rfl

theorem absorb_total (sp : Sponge) (x : E) (tag : ℕ) :
    Compile.absorb (m := Option) (fun s ↦ some (F s)) sp x tag =
      some (Compile.absorb (m := Id) F sp x tag) := by
  unfold Compile.absorb
  split <;> rfl

theorem squeeze_total (sp : Sponge) :
    squeeze (m := Option) (fun s ↦ some (F s)) sp = some (squeeze (m := Id) F sp) := rfl

theorem climb_total :
    ∀ (node : Digest) (q : ℕ) (path : List Digest),
      climbWithHash (m := Option) (fun x ↦ some (H x)) node q path =
        some (climbWithHash (m := Id) H node q path)
  | _, _, [] => rfl
  | node, q, s :: ss => by
    simp only [climbWithHash]
    split <;> exact climb_total _ _ ss

theorem openOne_total (root : Digest) (ht w q : ℕ) (o : Opening) :
    openOneWithHash (m := Option) (fun x ↦ some (H x)) root ht w q o =
      some (openOneWithHash (m := Id) H root ht w q o) := by
  unfold openOneWithHash
  split
  · simp only [bind, Option.bind_some, climb_total]
    rfl
  · rfl

theorem openAll_total (root : Digest) (ht w : ℕ) :
    ∀ (ps : List ℕ) (os : List Opening),
      openAllWithHash (m := Option) (fun x ↦ some (H x)) root ht w ps os =
        some (openAllWithHash (m := Id) H root ht w ps os)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | q :: qs, o :: os => by
    simp only [openAllWithHash, bind, Option.bind_some, openOne_total]
    split
    · simp only [Option.bind_some, openAll_total root ht w qs os]
      rfl
    · rfl

theorem openPhase_total (root : Digest) (ht w : ℕ) (ps : List ℕ) (phase : List Opening) :
    openPhaseWithHash (m := Option) (fun x ↦ some (H x)) root ht w ps phase =
      some (openPhaseWithHash (m := Id) H root ht w ps phase) := by
  unfold openPhaseWithHash
  split
  · simp only [bind, Option.bind_some, openAll_total]
    split <;> rfl
  · rfl

theorem run_total {α : Type} :
    ∀ (p : VerifierProgram α) (s : VerifierProgramState),
      runWithHash (m := Option) (fun x ↦ some (H x)) (fun s ↦ some (F s)) p s =
        some (runWithHash (m := Id) H F p s)
  | .ret _, _ => rfl
  | .fail, _ => rfl
  | .read k, s => by
    simp only [runWithHash]
    split
    · rfl
    · simp only [bind, Option.bind_some, absorb_total]
      exact run_total _ _
  | .sample k, s => by
    simp only [runWithHash, bind, Option.bind_some, squeeze_total]
    exact run_total _ _
  | .grind bits k, s => by
    simp only [runWithHash]
    split
    · rfl
    · simp only [bind, Option.bind_some, absorb_total, squeeze_total]
      split
      · exact run_total _ _
      · rfl
  | .commit ht w k, s => by
    simp only [runWithHash]
    split
    · simp only [bind, Option.bind_some, absorb_total]
      split
      · exact run_total _ _
      · rfl
    · rfl
  | .query i ps k, s => by
    simp only [runWithHash]
    split
    · simp only [bind, Option.bind_some, openPhase_total]
      split
      · exact run_total _ _
      · rfl
    · rfl

theorem runProof_total (P : VerifierProgram Bool) (seed : KeccakState) (π : Proof) :
    runProofWithHash (m := Option) (fun x ↦ some (H x)) (fun s ↦ some (F s)) P seed π =
      some (runProofWithHash (m := Id) H F P seed π) := by
  simp only [runProofWithHash, bind, Option.bind_some, run_total]
  split <;> rfl

theorem hsRun_total :
    ∀ (fs : List (List Digest → Bytes)) (ds : List Digest),
      Seed.hsRun (m := Option) (fun x ↦ some (H x)) fs ds = some (Seed.hsRun (m := Id) H fs ds)
  | [], _ => rfl
  | f :: fs, ds => by
    simp only [Seed.hsRun, bind, Option.bind_some]
    exact hsRun_total fs _

theorem seedRun_total (σ : Seed) :
    σ.run (m := Option) (fun x ↦ some (H x)) (fun s ↦ some (F s)) =
      some (σ.run (m := Id) H F) := by
  simp only [Seed.run, bind, Option.bind_some, hsRun_total]

/-- **The verifier with total answers is the run in `Id`.** -/
theorem verify_total (σ : Seed) (P : VerifierProgram Bool) (π : Proof) :
    Rom.verify (m := Option) (fun x ↦ some (H x)) (fun s ↦ some (F s)) σ P π =
      some (Rom.verify (m := Id) H F σ P π) := by
  simp only [Rom.verify, bind, Option.bind_some, seedRun_total, runProof_total]

end Total

/-- **leanVM's verifier at the deployed Keccak** is the random-oracle reading with Keccak-256's
and Keccak-f[1600]'s answers. -/
theorem verify_keccak {prog : LeanIsaProgram} {input : PublicInput} {π : Proof}
    (h : Id.run (LeanVM.leanVmVerifier keccakF1600 prog input π) = true) :
    Rom.verify keccakAnswers keccakPermAnswers (seedOf prog input) (programOf prog input) π =
      some true := by
  rw [show keccakAnswers = fun x ↦ some (keccak256 x) from rfl,
    show keccakPermAnswers = fun s ↦ some (keccakF1600 s) from rfl, verify_total]
  rw [LeanVM.verifier_eq_withHash, keccak256With_keccakF1600] at h
  simp only [LeanVM.verifierWithHash, verifyWithHash] at h
  rw [← h, seedOf, programOf, Rom.verify, seedRun_leanVmSeed]
  rfl

end
end Recursion
