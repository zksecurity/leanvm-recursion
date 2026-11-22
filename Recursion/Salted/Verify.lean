/-
  Recursion.Salted.Verify

  leanVM's verifier with the IV a seed and the keyed hash, as the run with the hash answers under
  the seed; the deferring verifier's acceptance lifts to it.
-/

module

public import RecursionStatement.Salted.Statement
public import Recursion.Tree
public import LeanVM.Protocol.Verifier.DeferredShape
public import LeanVM.SecondDigest.Claims
public import RecursionStatement.SecondDigest.Seeded

/-!
# The verifier under a seed

* `runWithHash_congr`: leanVM's compiled reading with two hashes that agree on every input whose
  length is a multiple of `8` is one run: it hashes only leaves (`8` bytes a word) and Merkle nodes
  (`64` bytes).
* `accepted_of_verifyDeferred`: a proof that the deferring verifier with a second public digest,
  with the IV `seed` and the keyed hash, accepts, with a true claim on the bytecode, is accepted by
  the verifier with a second public digest with the answers under `seed` (`keyedAnswers`), for the
  digest and `seed`: those answer the IV input with `seed`, and differ from the keyed hash only
  there, at `9 + 8n` bytes.
* `verifyDeferredWithHash_shaped`: its claim on the bytecode is at a point of the bytecode's
  log-length, at any hash.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node

@[expose] public section

section Congr

variable {H H' : Bytes → Digest} (hH : ∀ x : Bytes, x.length % 8 = 0 → H x = H' x)
  (F : KeccakState → KeccakState)
include hH

theorem climbWithHash_congr :
    ∀ (node : Digest) (q : ℕ) (path : List Digest),
      climbWithHash (m := Id) H node q path = climbWithHash (m := Id) H' node q path
  | _, _, [] => rfl
  | node, q, s :: ss => by
    have h64 : ∀ a b : Digest, (digestBytes a ++ digestBytes b).length % 8 = 0 := fun a b ↦ by
      simp [digestBytes_length]
    have ih := fun n q ↦ climbWithHash_congr n q ss
    simp only [climbWithHash]
    split <;> simp only [hH _ (h64 _ _), ih]

theorem openOneWithHash_congr (root : Digest) (height width q : ℕ) (o : Opening) :
    openOneWithHash (m := Id) H root height width q o =
      openOneWithHash (m := Id) H' root height width q o := by
  unfold openOneWithHash
  split
  · have hl : (o.leaf.flatMap K.toBytes).length % 8 = 0 := by
      rw [Extraction.MerkleProofs.length_flatMap_kBytes]; omega
    simp only [hH _ hl, climbWithHash_congr hH]
  · rfl

theorem openAllWithHash_congr (root : Digest) (height width : ℕ) :
    ∀ (qs : List ℕ) (os : List Opening),
      openAllWithHash (m := Id) H root height width qs os =
        openAllWithHash (m := Id) H' root height width qs os
  | [], _ => rfl
  | _ :: _, [] => rfl
  | q :: qs, o :: os => by
    simp only [openAllWithHash, openOneWithHash_congr hH, openAllWithHash_congr root height width qs os]

theorem openPhaseWithHash_congr (root : Digest) (height width : ℕ) (positions : List ℕ)
    (phase : List Opening) :
    openPhaseWithHash (m := Id) H root height width positions phase =
      openPhaseWithHash (m := Id) H' root height width positions phase := by
  unfold openPhaseWithHash
  simp only [openAllWithHash_congr hH]

/-- **The compiled reading reads the hash only at inputs of `8n` bytes.** -/
theorem runWithHash_congr {α : Type} (P : VerifierProgram α) :
    ∀ s, runWithHash (m := Id) H F P s = runWithHash (m := Id) H' F P s := by
  induction P with
  | ret a => intro s; rfl
  | fail => intro s; rfl
  | read k ih =>
    intro s
    simp only [runWithHash]
    split
    · rfl
    · simp only [ih]
  | sample k ih => intro s; simp only [runWithHash, ih]
  | grind bits k ih =>
    intro s
    simp only [runWithHash]
    split
    · rfl
    · simp only [ih]
  | commit height width k ih =>
    intro s
    simp only [runWithHash]
    split
    · simp only [ih]
    · rfl
  | query i ps k ih =>
    intro s
    simp only [runWithHash]
    split
    · simp only [openPhaseWithHash_congr hH, ih]
    · rfl

theorem runProofWithHash_congr (P : VerifierProgram Bool) (seed : KeccakState) (π : Proof) :
    runProofWithHash (m := Id) H F P seed π = runProofWithHash (m := Id) H' F P seed π := by
  unfold runProofWithHash
  rw [runWithHash_congr hH F]

end Congr

/-- The total answers under `seed`: the seed at the IV input, the keyed hash elsewhere. -/
def keyedTotal (guest : LeanIsaProgram) (seed : Digest) (x : Bytes) : Digest :=
  if x = ivInput guest then seed else keyedHash seed x

theorem keyedAnswers_eq (guest : LeanIsaProgram) (seed : Digest) :
    keyedAnswers guest seed = fun x ↦ some (keyedTotal guest seed x) := rfl

theorem keyedTotal_eq_of_mod (guest : LeanIsaProgram) (seed : Digest) (x : Bytes)
    (hx : x.length % 8 = 0) : keyedTotal guest seed x = keyedHash seed x := by
  unfold keyedTotal
  split_ifs with h
  · subst h
    have := Recursion.ivInput_length_mod guest
    omega
  · rfl

/-- **The verifier with a second public digest refines with its evaluations.** -/
theorem verifyExecution₂_le {ev ev' : (List K → List E → VerifierProgram E)} {bytecode : List K}
    (hev : Evaluations.Le bytecode ev ev') (publicInput second : Digest) :
    VerifierProgram.Le (SecondDigest.verifyExecutionClaims₂ ev bytecode publicInput second)
      (SecondDigest.verifyExecutionClaims₂ ev' bytecode publicInput second) := by
  unfold SecondDigest.verifyExecutionClaims₂
  refine (VerifierProgram.Le.refl _).bind_of fun x hx ↦ ?_
  obtain ⟨layout, r⟩ := x
  have hb : layout.bytecode = bytecode := readSizes_bytecode hx
  exact .bind (.refl _) fun _ ↦ .bind (verifyBusBalance_le (hb ▸ hev)) fun _ ↦ .refl _

/-- **The verifier with a second public digest with the answers under `seed`** is its compiled
program with the keyed hash, from the transcript's seed call under `seed`. -/
theorem accepted_iff (guest : LeanIsaProgram) (seed : Digest) (pub : Digest) (π : Proof) :
    Accepted (SecondDigest.seededSecondDigest guest
        ⟨PublicInput.ofDigest pub, PublicInput.ofDigest seed⟩) (keyedAnswers guest seed)
        keccakPermAnswers π ↔
      Id.run (runProofWithHash (m := Id) (keyedHash seed) keccakF1600
        (SecondDigest.leanVmVerifierProgram₂ (bytecodeWords guest) pub seed)
        (transcriptSeed seed pub) π) = true := by
  rw [Accepted, keyedAnswers_eq, show keccakPermAnswers = fun s ↦ some (keccakF1600 s) from rfl,
    verify_total, Option.some.injEq]
  dsimp only [SecondDigest.seededSecondDigest, SecondDigest.seedOf₂, SecondDigest.programOf₂]
  rw [Recursion.publicInputDigest_ofDigest, Recursion.publicInputDigest_ofDigest]
  simp only [Rom.verify, Rom.Seed.run, Rom.Seed.hsRun, SecondDigest.leanVmSeed₂]
  have hiv : keyedTotal guest seed (versionTag ++ (bytecodeWords guest).flatMap K.toBytes) = seed :=
    by simp [keyedTotal, ivInput]
  simp only [Id.run, bind, pure, hiv, List.nil_append, List.getD_cons_zero]
  rw [runProofWithHash_congr (H' := keyedHash seed) (fun x hx ↦ keyedTotal_eq_of_mod guest seed x hx)]
  rfl

/-- **The deferring verifier with a second public digest under `seed`, its claim true, is the
verifier under `seed`**: a proof the deferring verifier with the IV `seed` and the keyed hash
accepts, for a claim on the bytecode that holds, is accepted with the answers under `seed`. -/
theorem accepted_of_verifyDeferred {guest : LeanIsaProgram} {seed pub : Digest} {c : BytecodeClaim}
    {π : Proof} (hc : c.Holds (bytecodeWords guest))
    (h : Id.run (SecondDigest.verifyDeferredWithHash₂ (m := Id) keccakF1600 (keyedHash seed)
      (bytecodeWords guest) seed pub seed c π) = true) :
    Accepted (SecondDigest.seededSecondDigest guest
        ⟨PublicInput.ofDigest pub, PublicInput.ofDigest seed⟩) (keyedAnswers guest seed)
      keccakPermAnswers π := by
  rw [accepted_iff]
  have hle : VerifierProgram.Le (SecondDigest.deferringVerifierProgram₂ c (bytecodeWords guest) pub seed)
      (SecondDigest.leanVmVerifierProgram₂ (bytecodeWords guest) pub seed) := by
    rw [SecondDigest.deferredProgram₂_eq, SecondDigest.leanVmProgram₂_eq]
    exact .bind (verifyExecution₂_le (claimed_le_computed hc) pub seed) fun _ ↦ .refl _
  exact runProof_of_le (keyedHash seed) keccakF1600 hle h

/-- **The claims of the verifier with a second public digest are of its shapes.** -/
theorem verifyExecution₂_shaped {c : BytecodeClaim} {bytecode : List K} {publicInput second : Digest}
    {u : Unit} (h : VerifierProgram.Returns (SecondDigest.verifyExecutionClaims₂
      (claimedBytecodeValue c) bytecode publicInput second) u) :
    c.bytecodePoint.length = Nat.log2 bytecode.length := by
  unfold SecondDigest.verifyExecutionClaims₂ at h
  obtain ⟨⟨layout, r⟩, hl, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨_, hb, -⟩ := VerifierProgram.returns_bind h
  rw [verifyBusBalance_bytecodePoint hb]
  exact readSizes_logBytecode hl

/-- **The deferring verifier's claim is of the bytecode's shape**, at any hash. -/
theorem verifyDeferredWithHash_shaped {H : Bytes → Digest} {bytecode : List K}
    {iv pub second : Digest} {c : BytecodeClaim} {π : Proof}
    (h : Id.run (SecondDigest.verifyDeferredWithHash₂ (m := Id) keccakF1600 H bytecode iv pub second
      c π) = true) :
    c.bytecodePoint.length = Nat.log2 bytecode.length := by
  have hP := VerifierProgram.returns_of_runProof H keccakF1600 h
  rw [SecondDigest.deferredProgram₂_eq] at hP
  obtain ⟨_, hu, -⟩ := VerifierProgram.returns_bind hP
  exact verifyExecution₂_shaped hu

end
end Recursion.Salted
