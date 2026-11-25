/-
  Recursion.RootGuard

  Every commitment's root is absorbed before the challenges that follow it, as a theorem over
  leanVM's compiled verifier at Keccak-f[1600].
-/

module

public import RecursionStatement.RootGuard

/-!
# Roots before challenges

leanVM's compiled verifier (`Compile.run`) keeps one duplex sponge over Keccak-f[1600] for the
whole proof. Every scalar the prover sends is absorbed into it, a commitment's root as two scalars
(its halves), and every challenge is squeezed out of it; nothing is ever removed or reset.
`runTrace` is that run with its steps recorded (`Step`): a scalar read, a challenge drawn, a proof
of work (its nonce and the value squeezed after it), a commitment (its two halves and its root),
an opening of columns. `runTrace_fst` says its outcome is the run's.

**The input of a challenge** (`challengeInput steps j`): the sponge operations (`SpongeOp`, a
scalar absorbed with its tag, or a squeeze) of the steps before step `j`, from the sponge the run
starts with. `challengeAfter sp ops` is the challenge the sponge `sp` gives after `ops`.

* `challenge_eq_challengeAfter`: a challenge drawn at step `j` is `challengeAfter` its input;
* `root_absorbed_before_challenge`: for every commitment at step `i` and every challenge at step
  `j > i`, the root's two halves are absorbed, one after the other, in the challenge's input, and
  the challenge is the sponge's output on that input. `verifier_root_absorbed_before_challenge`
  states it for leanVM's 1-public-digest verifier on a statement and a proof, from its seeded
  sponge.
* `runTraceWithHash_fst`, `root_absorbed_before_challenge_withHash`: the same for the
  hash-parameterized run `runTraceWithHash` matching `Compile.runWithHash` in `Option` over
  arbitrary hash answers `H` and permutation `f`. `romVerify_secondDigest_eq_trace` and
  `secondDigestVerifier_root_absorbed_before_challenge` instantiate it for the verifier with a
  second public digest (`SecondDigest.programOf₂`, `SecondDigest.seedOf₂`, `Rom.verify`) under any
  hash answers answering the program's IV input; `saltedVerifier_eq_saltedVerifierTrace`,
  `accepted_saltedVerifier_iff_saltedVerifierTrace`, and
  `saltedVerifier_root_absorbed_before_challenge` specialize it to the salted verifier under
  `Salted.keyedAnswers`.

**The proof of work and the openings.** A proof of work absorbs its nonce (tagged `dsPowNonce`)
and squeezes the value it checks (`powWork_eq_challengeAfter`); both are in the input of every
later challenge. An opening of columns is no sponge operation: the rows it reads are authenticated
against a root already absorbed, at positions computed from earlier challenges, and enter no
challenge's input.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

/-! ## The run's steps -/

section Trace

variable (f : KeccakState → KeccakState)

/-- **The traced run's outcome is the compiled run's.** -/
theorem runTrace_fst {α : Type} :
    ∀ (P : VerifierProgram α) (s : VerifierProgramState),
      (runTrace f P s).1 = Id.run (Compile.run f P s)
  | .ret a, s => rfl
  | .fail, s => rfl
  | .read k, s => by
    unfold runTrace Compile.run
    rcases hs : s.stream with _ | ⟨x, xs⟩
    · rfl
    · exact runTrace_fst _ _
  | .sample k, s => by
    unfold runTrace Compile.run
    exact runTrace_fst _ _
  | .grind bits k, s => by
    unfold runTrace Compile.run
    rcases hs : s.stream with _ | ⟨n, xs⟩
    · rfl
    · dsimp only [Id.run, bind, pure]
      split
      · exact runTrace_fst _ _
      · rfl
  | .commit height width k, s => by
    unfold runTrace Compile.run
    rcases hs : s.stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
    · rfl
    · rfl
    · dsimp only [Id.run, bind, pure]
      rcases hd : digestFromHalves (x0, x1) with _ | root
      · rfl
      · exact runTrace_fst _ _
  | .query i ps k, s => by
    unfold runTrace Compile.run
    rcases hr : s.roots[i]? with _ | ⟨root, height, width⟩ <;>
      rcases ho : s.openings with _ | ⟨phase, rest⟩
    · rfl
    · rfl
    · rfl
    · dsimp only [Id.run, bind, pure]
      rcases hp : openPhase (m := Id) f root height width ps phase with _ | rows
      · rfl
      · exact runTrace_fst _ _

/-! ## What each step says about the sponge -/

/-- What a step says about the sponge it starts from: a challenge is the next squeeze, a proof of
work's value the squeeze after its nonce, a commitment's root the one its halves encode. -/
def StepHolds (sp : Sponge) : Step → Prop
  | .sample c => c = (Id.run (Compile.squeeze f sp)).1
  | .grind nonce work =>
    work = (Id.run (Compile.squeeze f (SpongeOp.apply f sp (.absorb nonce dsPowNonce)))).1
  | .commit x0 x1 root => digestFromHalves (x0, x1) = some root
  | _ => True

/-- Every step holds at the sponge its predecessors leave. -/
def StepsHold : Sponge → List Step → Prop
  | _, [] => True
  | sp, st :: rest => StepHolds f sp st ∧ StepsHold (spongeAfter f sp st.ops) rest

theorem stepsHold_runTrace {α : Type} :
    ∀ (P : VerifierProgram α) (s : VerifierProgramState) (sp : Sponge), sp = s.sponge →
      StepsHold f sp (runTrace f P s).2
  | .ret a, s, _, _ => trivial
  | .fail, s, _, _ => trivial
  | .read k, s, _, rfl => by
    unfold runTrace
    split
    · trivial
    · exact ⟨trivial, stepsHold_runTrace _ _ _ rfl⟩
  | .sample k, s, _, rfl => ⟨rfl, stepsHold_runTrace _ _ _ rfl⟩
  | .grind bits k, s, _, rfl => by
    unfold runTrace
    split
    · trivial
    · dsimp only
      split
      · exact ⟨rfl, stepsHold_runTrace _ _ _ rfl⟩
      · exact ⟨rfl, trivial⟩
  | .commit height width k, s, _, rfl => by
    unfold runTrace
    split
    · dsimp only
      split
      · rename_i root h
        exact ⟨h, stepsHold_runTrace _ _ _ rfl⟩
      · trivial
    · trivial
  | .query i ps k, s, _, rfl => by
    unfold runTrace
    split
    · dsimp only
      split
      · exact ⟨trivial, stepsHold_runTrace _ _ _ rfl⟩
      · exact ⟨trivial, trivial⟩
    · trivial

theorem spongeAfter_append (sp : Sponge) (a b : List SpongeOp) :
    spongeAfter f sp (a ++ b) = spongeAfter f (spongeAfter f sp a) b :=
  List.foldl_append

/-- The step at `j` holds at the sponge after its challenge input. -/
theorem stepHolds_getElem :
    ∀ {sp : Sponge} {steps : List Step}, StepsHold f sp steps →
      ∀ {j : ℕ} {st : Step}, steps[j]? = some st →
        StepHolds f (spongeAfter f sp (challengeInput steps j)) st
  | _, [], _, _, _, h => by simp at h
  | sp, s0 :: rest, h, 0, st, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    exact h.1
  | sp, s0 :: rest, h, j + 1, st, hj => by
    simp only [List.getElem?_cons_succ] at hj
    have := stepHolds_getElem h.2 hj
    simpa only [challengeInput, List.take_succ_cons, List.flatMap_cons, spongeAfter_append f]
      using this

/-- **A challenge is the sponge's output on its input.** -/
theorem challenge_eq_challengeAfter {α : Type} (P : VerifierProgram α) (s : VerifierProgramState)
    {j : ℕ} {c : E} (h : (runTrace f P s).2[j]? = some (.sample c)) :
    c = challengeAfter f s.sponge (challengeInput (runTrace f P s).2 j) :=
  stepHolds_getElem f (stepsHold_runTrace f P s _ rfl) h

/-- **A proof of work's value is the sponge's output on its input and its nonce.** -/
theorem powWork_eq_challengeAfter {α : Type} (P : VerifierProgram α) (s : VerifierProgramState)
    {j : ℕ} {nonce work : E} (h : (runTrace f P s).2[j]? = some (.grind nonce work)) :
    work = challengeAfter f s.sponge
      (challengeInput (runTrace f P s).2 j ++ [.absorb nonce dsPowNonce]) := by
  rw [challengeAfter, spongeAfter_append]
  exact stepHolds_getElem f (stepsHold_runTrace f P s _ rfl) h

/-- A step before `j` has its operations in the input of step `j`. -/
theorem ops_infix_challengeInput {steps : List Step} {i j : ℕ} (hij : i < j) {st : Step}
    (hi : steps[i]? = some st) : st.ops <:+: challengeInput steps j := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hi
  refine List.infix_of_mem_flatten (List.mem_map_of_mem ?_)
  exact List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩

/-- **Every commitment's root is absorbed before the challenges that follow it**: for a
commitment at step `i` and a challenge at a later step `j`, the challenge is the sponge's output
on its input, and the root's two halves are absorbed in that input, one after the other. -/
theorem root_absorbed_before_challenge {α : Type} (P : VerifierProgram α)
    (s : VerifierProgramState) {i j : ℕ} (hij : i < j) {x0 x1 : E} {root : Digest} {c : E}
    (hi : (runTrace f P s).2[i]? = some (.commit x0 x1 root))
    (hj : (runTrace f P s).2[j]? = some (.sample c)) :
    c = challengeAfter f s.sponge (challengeInput (runTrace f P s).2 j) ∧
      digestFromHalves (x0, x1) = some root ∧
      [.absorb x0 dsObserve, .absorb x1 dsObserve] <:+: challengeInput (runTrace f P s).2 j := by
  have hroot : StepHolds f _ (.commit x0 x1 root) :=
    stepHolds_getElem f (stepsHold_runTrace f P s _ rfl) hi
  exact ⟨challenge_eq_challengeAfter f P s hj, hroot, ops_infix_challengeInput hij hi⟩

/-! ## The hash-parameterized traced run -/

private theorem absorb_option (sp : Sponge) (x : E) (tag : ℕ) :
    Compile.absorb (m := Option) (fun st ↦ some (f st)) sp x tag =
      some (Id.run (Compile.absorb f sp x tag)) := by
  unfold Compile.absorb
  split <;> rfl

private theorem squeeze_option (sp : Sponge) :
    Compile.squeeze (m := Option) (fun st ↦ some (f st)) sp =
      some (Id.run (Compile.squeeze f sp)) := rfl

/-- **The hash-parameterized traced run's outcome is `runWithHash` in `Option`.** -/
theorem runTraceWithHash_fst (H : Bytes → Option Digest) {α : Type} :
    ∀ (P : VerifierProgram α) (s : VerifierProgramState),
      (runTraceWithHash f H P s).1 = runWithHash (m := Option) H (fun st ↦ some (f st)) P s
  | .ret a, s => rfl
  | .fail, s => rfl
  | .read k, s => by
    unfold runTraceWithHash runWithHash
    rcases hs : s.stream with _ | ⟨x, xs⟩
    · rfl
    · simp only [bind, absorb_option f, Option.bind_some]
      exact runTraceWithHash_fst H _ _
  | .sample k, s => by
    unfold runTraceWithHash runWithHash
    simp only [bind, squeeze_option f, Option.bind_some]
    exact runTraceWithHash_fst H _ _
  | .grind bits k, s => by
    unfold runTraceWithHash runWithHash
    rcases hs : s.stream with _ | ⟨n, xs⟩
    · rfl
    · simp only [bind, absorb_option f, squeeze_option f, Option.bind_some]
      split
      · exact runTraceWithHash_fst H _ _
      · rfl
  | .commit height width k, s => by
    unfold runTraceWithHash runWithHash
    rcases hs : s.stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
    · rfl
    · rfl
    · simp only [bind, absorb_option f, Option.bind_some]
      rcases hd : digestFromHalves (x0, x1) with _ | root
      · rfl
      · exact runTraceWithHash_fst H _ _
  | .query i ps k, s => by
    unfold runTraceWithHash runWithHash
    rcases hr : s.roots[i]? with _ | ⟨root, height, width⟩ <;>
      rcases ho : s.openings with _ | ⟨phase, rest⟩
    · rfl
    · rfl
    · rfl
    · simp only [bind]
      rcases hp : openPhaseWithHash (m := Option) H root height width ps phase with
        _ | (_ | rows)
      · rfl
      · rfl
      · exact runTraceWithHash_fst H _ _

theorem stepsHold_runTraceWithHash (H : Bytes → Option Digest) {α : Type} :
    ∀ (P : VerifierProgram α) (s : VerifierProgramState) (sp : Sponge), sp = s.sponge →
      StepsHold f sp (runTraceWithHash f H P s).2
  | .ret a, s, _, _ => trivial
  | .fail, s, _, _ => trivial
  | .read k, s, _, rfl => by
    unfold runTraceWithHash
    split
    · trivial
    · exact ⟨trivial, stepsHold_runTraceWithHash H _ _ _ rfl⟩
  | .sample k, s, _, rfl => ⟨rfl, stepsHold_runTraceWithHash H _ _ _ rfl⟩
  | .grind bits k, s, _, rfl => by
    unfold runTraceWithHash
    split
    · trivial
    · dsimp only
      split
      · exact ⟨rfl, stepsHold_runTraceWithHash H _ _ _ rfl⟩
      · exact ⟨rfl, trivial⟩
  | .commit height width k, s, _, rfl => by
    unfold runTraceWithHash
    split
    · dsimp only
      split
      · rename_i root h
        exact ⟨h, stepsHold_runTraceWithHash H _ _ _ rfl⟩
      · trivial
    · trivial
  | .query i ps k, s, _, rfl => by
    unfold runTraceWithHash
    split
    · dsimp only
      split
      · exact ⟨trivial, stepsHold_runTraceWithHash H _ _ _ rfl⟩
      · exact ⟨trivial, trivial⟩
      · exact ⟨trivial, trivial⟩
    · trivial

/-- **A challenge is the sponge's output on its input**, in the hash-parameterized traced run. -/
theorem challenge_eq_challengeAfter_withHash (H : Bytes → Option Digest) {α : Type}
    (P : VerifierProgram α) (s : VerifierProgramState) {j : ℕ} {c : E}
    (h : (runTraceWithHash f H P s).2[j]? = some (.sample c)) :
    c = challengeAfter f s.sponge (challengeInput (runTraceWithHash f H P s).2 j) :=
  stepHolds_getElem f (stepsHold_runTraceWithHash f H P s _ rfl) h

/-- **A proof of work's value is the sponge's output on its input and its nonce**, in the
hash-parameterized traced run. -/
theorem powWork_eq_challengeAfter_withHash (H : Bytes → Option Digest) {α : Type}
    (P : VerifierProgram α) (s : VerifierProgramState) {j : ℕ} {nonce work : E}
    (h : (runTraceWithHash f H P s).2[j]? = some (.grind nonce work)) :
    work = challengeAfter f s.sponge
      (challengeInput (runTraceWithHash f H P s).2 j ++ [.absorb nonce dsPowNonce]) := by
  rw [challengeAfter, spongeAfter_append]
  exact stepHolds_getElem f (stepsHold_runTraceWithHash f H P s _ rfl) h

/-- **Every commitment's root is absorbed before the challenges that follow it**, in the
hash-parameterized traced run: for a commitment at step `i` and a challenge at a later step `j`,
the challenge is the sponge's output on its input, and the root's two halves are absorbed in that
input, one after the other. -/
theorem root_absorbed_before_challenge_withHash (H : Bytes → Option Digest) {α : Type}
    (P : VerifierProgram α) (s : VerifierProgramState) {i j : ℕ} (hij : i < j) {x0 x1 : E}
    {root : Digest} {c : E} (hi : (runTraceWithHash f H P s).2[i]? = some (.commit x0 x1 root))
    (hj : (runTraceWithHash f H P s).2[j]? = some (.sample c)) :
    c = challengeAfter f s.sponge (challengeInput (runTraceWithHash f H P s).2 j) ∧
      digestFromHalves (x0, x1) = some root ∧
      [.absorb x0 dsObserve, .absorb x1 dsObserve] <:+:
        challengeInput (runTraceWithHash f H P s).2 j := by
  have hroot : StepHolds f _ (.commit x0 x1 root) :=
    stepHolds_getElem f (stepsHold_runTraceWithHash f H P s _ rfl) hi
  exact ⟨challenge_eq_challengeAfter_withHash f H P s hj, hroot, ops_infix_challengeInput hij hi⟩

end Trace

/-! ## leanVM's verifier on a statement and a proof -/

variable (prog : LeanIsaProgram) (input : PublicInput)

/-- The traced run is leanVM's verifier: it accepts exactly when the trace's outcome is `true`
with the proof's scalars and openings consumed. -/
theorem leanVmVerifier_eq_verifierTrace (π : Proof) :
    Id.run (leanVmVerifier keccakF1600 prog input π) =
      match (verifierTrace prog input π).1 with
      | some (true, s) => s.stream.isEmpty && s.openings.isEmpty
      | _ => false := by
  rw [verifierTrace, runTrace_fst]
  simp only [leanVmVerifier, verifyWith, runProof, verifierSponge]
  rfl

/-- **Every commitment's root is absorbed before the challenges that follow it**, in leanVM's
verifier on a statement and a proof. -/
theorem verifier_root_absorbed_before_challenge (π : Proof) {i j : ℕ} (hij : i < j) {x0 x1 : E}
    {root : Digest} {c : E}
    (hi : (verifierTrace prog input π).2[i]? = some (.commit x0 x1 root))
    (hj : (verifierTrace prog input π).2[j]? = some (.sample c)) :
    c = challengeAfter keccakF1600 (verifierSponge prog input)
        (challengeInput (verifierTrace prog input π).2 j) ∧
      digestFromHalves (x0, x1) = some root ∧
      [.absorb x0 dsObserve, .absorb x1 dsObserve] <:+:
        challengeInput (verifierTrace prog input π).2 j :=
  root_absorbed_before_challenge keccakF1600 (programOf prog input)
    ⟨verifierSponge prog input, π.stream, π.openings, []⟩ hij hi hj

/-! ## The salted verifier with a second public digest -/

/-- The traced run with hash answers `H` and IV `iv` is the verifier with a second public digest
(`Rom.verify` at `SecondDigest.seedOf₂` and `SecondDigest.programOf₂` over Keccak-f[1600]):
whenever `H` answers the program's IV input with `iv`, its verdict matches the trace's outcome. -/
theorem romVerify_secondDigest_eq_trace (H : Bytes → Option Digest) (prog : LeanIsaProgram)
    {iv : Digest} (hiv : H (ivInput prog) = some iv) (input : SecondDigest.PublicInput₂)
    (π : Proof) :
    Rom.verify H keccakPermAnswers (SecondDigest.seedOf₂ prog input)
        (SecondDigest.programOf₂ prog input) π =
      (secondDigestVerifierTrace H prog iv input π).1.map fun
        | some (true, s) => s.stream.isEmpty && s.openings.isEmpty
        | _ => false := by
  have hseed : (SecondDigest.seedOf₂ prog input).run H keccakPermAnswers =
      some (saltedVerifierSponge iv input).state := by
    simp only [SecondDigest.seedOf₂, SecondDigest.leanVmSeed₂, Rom.Seed.run, Rom.Seed.hsRun,
      bind, pure, List.nil_append]
    rw [show versionTag ++ (bytecodeWords prog).flatMap K.toBytes = ivInput prog from rfl, hiv]
    rfl
  rw [secondDigestVerifierTrace, runTraceWithHash_fst]
  simp only [Rom.verify, hseed, bind, Option.bind_some, runProofWithHash]
  change (runWithHash (m := Option) H (fun st ↦ some (keccakF1600 st))
      (SecondDigest.programOf₂ prog input)
      ⟨saltedVerifierSponge iv input, π.stream, π.openings, []⟩).bind _ = _
  cases runWithHash (m := Option) H (fun st ↦ some (keccakF1600 st))
      (SecondDigest.programOf₂ prog input)
      ⟨saltedVerifierSponge iv input, π.stream, π.openings, []⟩ with
  | none => rfl
  | some r => cases r with
    | none => rfl
    | some p => cases p with
      | mk b s => cases b <;> rfl

/-- **Acceptance of the verifier with a second public digest via its trace**: whenever `H` answers
the program's IV input with `iv`, `Accepted (SecondDigest.seededSecondDigest prog input) H
keccakPermAnswers π` holds iff the traced run finishes with `true` and consumes the proof's stream
and openings. -/
theorem accepted_secondDigest_iff_trace (H : Bytes → Option Digest) (prog : LeanIsaProgram)
    {iv : Digest} (hiv : H (ivInput prog) = some iv) (input : SecondDigest.PublicInput₂)
    (π : Proof) :
    Accepted (SecondDigest.seededSecondDigest prog input) H keccakPermAnswers π ↔
      ∃ s, (secondDigestVerifierTrace H prog iv input π).1 = some (some (true, s)) ∧
        s.stream.isEmpty = true ∧ s.openings.isEmpty = true := by
  rw [Accepted]
  change Rom.verify H keccakPermAnswers (SecondDigest.seedOf₂ prog input)
      (SecondDigest.programOf₂ prog input) π = some true ↔ _
  rw [romVerify_secondDigest_eq_trace H prog hiv input π]
  cases (secondDigestVerifierTrace H prog iv input π).1 with
  | none => simp
  | some r => cases r with
    | none => simp
    | some p => cases p with
      | mk b s => cases b <;> simp

/-- **Every commitment's root is absorbed before the challenges that follow it**, in the verifier
with a second public digest under arbitrary hash answers `H` and IV `iv`. -/
theorem secondDigestVerifier_root_absorbed_before_challenge (H : Bytes → Option Digest)
    (prog : LeanIsaProgram) (iv : Digest) (input : SecondDigest.PublicInput₂) (π : Proof)
    {i j : ℕ} (hij : i < j) {x0 x1 : E} {root : Digest} {c : E}
    (hi : (secondDigestVerifierTrace H prog iv input π).2[i]? = some (.commit x0 x1 root))
    (hj : (secondDigestVerifierTrace H prog iv input π).2[j]? = some (.sample c)) :
    c = challengeAfter keccakF1600 (saltedVerifierSponge iv input)
        (challengeInput (secondDigestVerifierTrace H prog iv input π).2 j) ∧
      digestFromHalves (x0, x1) = some root ∧
      [.absorb x0 dsObserve, .absorb x1 dsObserve] <:+:
        challengeInput (secondDigestVerifierTrace H prog iv input π).2 j :=
  root_absorbed_before_challenge_withHash keccakF1600 H (SecondDigest.programOf₂ prog input)
    ⟨saltedVerifierSponge iv input, π.stream, π.openings, []⟩ hij hi hj

/-- **The salted traced run is the salted verifier with a second public digest**: `Rom.verify` at
`Salted.keyedAnswers prog seed` and `keccakPermAnswers` matches `saltedVerifierTrace`. -/
theorem saltedVerifier_eq_saltedVerifierTrace (prog : LeanIsaProgram) (seed : Digest)
    (input : SecondDigest.PublicInput₂) (π : Proof) :
    Rom.verify (Salted.keyedAnswers prog seed) keccakPermAnswers
        (SecondDigest.seedOf₂ prog input) (SecondDigest.programOf₂ prog input) π =
      (saltedVerifierTrace prog seed input π).1.map fun
        | some (true, s) => s.stream.isEmpty && s.openings.isEmpty
        | _ => false :=
  romVerify_secondDigest_eq_trace (Salted.keyedAnswers prog seed) prog
    (by simp [Salted.keyedAnswers]) input π

/-- **Acceptance of the salted verifier with a second public digest via its trace**:
`Accepted (SecondDigest.seededSecondDigest prog input) (Salted.keyedAnswers prog seed)
keccakPermAnswers π` holds iff `saltedVerifierTrace` finishes with `true` and consumes the proof's
stream and openings. -/
theorem accepted_saltedVerifier_iff_saltedVerifierTrace (prog : LeanIsaProgram) (seed : Digest)
    (input : SecondDigest.PublicInput₂) (π : Proof) :
    Accepted (SecondDigest.seededSecondDigest prog input) (Salted.keyedAnswers prog seed)
        keccakPermAnswers π ↔
      ∃ s, (saltedVerifierTrace prog seed input π).1 = some (some (true, s)) ∧
        s.stream.isEmpty = true ∧ s.openings.isEmpty = true :=
  accepted_secondDigest_iff_trace (Salted.keyedAnswers prog seed) prog
    (by simp [Salted.keyedAnswers]) input π

/-- **Every commitment's root is absorbed before the challenges that follow it**, in the salted
verifier with a second public digest (`SecondDigest.programOf₂`, `Salted.keyedAnswers`,
Keccak-f[1600]) on a statement, a seed and a proof. -/
theorem saltedVerifier_root_absorbed_before_challenge (prog : LeanIsaProgram) (seed : Digest)
    (input : SecondDigest.PublicInput₂) (π : Proof) {i j : ℕ} (hij : i < j) {x0 x1 : E}
    {root : Digest} {c : E}
    (hi : (saltedVerifierTrace prog seed input π).2[i]? = some (.commit x0 x1 root))
    (hj : (saltedVerifierTrace prog seed input π).2[j]? = some (.sample c)) :
    c = challengeAfter keccakF1600 (saltedVerifierSponge seed input)
        (challengeInput (saltedVerifierTrace prog seed input π).2 j) ∧
      digestFromHalves (x0, x1) = some root ∧
      [.absorb x0 dsObserve, .absorb x1 dsObserve] <:+:
        challengeInput (saltedVerifierTrace prog seed input π).2 j :=
  secondDigestVerifier_root_absorbed_before_challenge (Salted.keyedAnswers prog seed) prog seed
    input π hij hi hj

end
end Recursion
