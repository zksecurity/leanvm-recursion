/-
  Recursion.RootGuard

  Every commitment's root is absorbed before the challenges that follow it, as a theorem over
  leanVM's compiled verifier at Keccak-f[1600].
-/

module

public import RecursionStatement.Events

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
  states it for leanVM's verifier on a statement and a proof, from its seeded sponge.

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

/-! ## The sponge's operations -/

section Trace

variable (f : KeccakState → KeccakState)

/-- An operation of the duplex sponge: a scalar absorbed with its tag, or a squeeze. -/
inductive SpongeOp where
  /-- The scalar `x` absorbed with the tag `tag`. -/
  | absorb (x : E) (tag : ℕ)
  /-- A challenge squeezed. -/
  | squeeze

/-- The sponge after one operation, over the permutation `f`. -/
def SpongeOp.apply (sp : Sponge) : SpongeOp → Sponge
  | .absorb x tag => Id.run (Compile.absorb f sp x tag)
  | .squeeze => (Id.run (Compile.squeeze f sp)).2

/-- The sponge after a sequence of operations. -/
def spongeAfter (sp : Sponge) (ops : List SpongeOp) : Sponge := ops.foldl (SpongeOp.apply f) sp

/-- **The challenge the sponge `sp` gives after the operations `ops`**: the next squeeze. -/
def challengeAfter (sp : Sponge) (ops : List SpongeOp) : E :=
  (Id.run (Compile.squeeze f (spongeAfter f sp ops))).1

/-! ## The run with its steps -/

/-- A step of the verifier's run. -/
inductive Step where
  /-- A scalar read. -/
  | read (x : E)
  /-- A challenge drawn. -/
  | sample (c : E)
  /-- A proof of work: the nonce, and the value squeezed after it. -/
  | grind (nonce work : E)
  /-- A commitment: the two halves read, and the root they encode. -/
  | commit (x0 x1 : E) (root : Digest)
  /-- An opening of the `i`-th commitment's rows at `positions`. -/
  | query (i : ℕ) (positions : List ℕ)

/-- The sponge operations of a step. -/
def Step.ops : Step → List SpongeOp
  | .read x => [.absorb x dsObserve]
  | .sample _ => [.squeeze]
  | .grind nonce _ => [.absorb nonce dsPowNonce, .squeeze]
  | .commit x0 x1 _ => [.absorb x0 dsObserve, .absorb x1 dsObserve]
  | .query _ _ => []

/-- **The input of the challenge at step `j`**: the sponge operations of the steps before it. -/
def challengeInput (steps : List Step) (j : ℕ) : List SpongeOp := (steps.take j).flatMap Step.ops

/-- leanVM's compiled run (`Compile.run`) over the permutation `f`, with its steps. -/
def runTrace {α : Type} : VerifierProgram α → VerifierProgramState →
    Option (α × VerifierProgramState) × List Step
  | .ret a, s => (some (a, s), [])
  | .fail, _ => (none, [])
  | .read k, s => match s.stream with
    | [] => (none, [])
    | x :: xs =>
      let r := runTrace (k x)
        { s with sponge := Id.run (Compile.absorb f s.sponge x dsObserve), stream := xs }
      (r.1, .read x :: r.2)
  | .sample k, s =>
    let q := Id.run (Compile.squeeze f s.sponge)
    let r := runTrace (k q.1) { s with sponge := q.2 }
    (r.1, .sample q.1 :: r.2)
  | .grind bits k, s => match s.stream with
    | [] => (none, [])
    | n :: xs =>
      let q := Id.run (Compile.squeeze f
        (Id.run (Compile.absorb f s.sponge n dsPowNonce)))
      if powOk bits q.1 then
        let r := runTrace k { s with sponge := q.2, stream := xs }
        (r.1, .grind n q.1 :: r.2)
      else (none, [.grind n q.1])
  | .commit height width k, s => match s.stream with
    | x0 :: x1 :: xs =>
      let sp := Id.run (Compile.absorb f
        (Id.run (Compile.absorb f s.sponge x0 dsObserve)) x1 dsObserve)
      match digestFromHalves (x0, x1) with
      | some root =>
        let r := runTrace k
          { s with sponge := sp, stream := xs, roots := s.roots ++ [(root, height, width)] }
        (r.1, .commit x0 x1 root :: r.2)
      | none => (none, [])
    | _ => (none, [])
  | .query i ps k, s => match s.roots[i]?, s.openings with
    | some (root, height, width), phase :: rest =>
      match Id.run (openPhase f root height width ps phase) with
      | some rows =>
        let r := runTrace (k rows) { s with openings := rest }
        (r.1, .query i ps :: r.2)
      | none => (none, [.query i ps])
    | _, _ => (none, [])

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

end Trace

/-! ## leanVM's verifier on a statement and a proof -/

variable (prog : LeanIsaProgram) (input : PublicInput)

/-- The verifier's sponge at the start: its seed, nothing waiting. -/
def verifierSponge : Sponge :=
  ⟨Id.run (spongeSeedWith keccakF1600 (bytecodeWords prog) (publicInputDigest input)), []⟩

/-- **The verifier's run on a proof, with its steps**: leanVM's verifier program on the statement,
from its seeded sponge, the proof's scalars and openings. -/
def verifierTrace (π : Proof) : Option (Bool × VerifierProgramState) × List Step :=
  runTrace keccakF1600 (programOf prog input) ⟨verifierSponge prog input, π.stream, π.openings, []⟩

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

end
end Recursion
