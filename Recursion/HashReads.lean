/-
  Recursion.HashReads

  The games read the hash and the permutation only where the verifier's runs evaluate them.
-/

module

public import RecursionStatement.Generic
public import RecursionStatement.Events
public import LeanVM.Protocol.Compile.Rom.Bridge

/-!
# The games read the hash only where the verifier does

Each event takes the hash's answers `hash` and the permutation's answers `perm` as parameters. The
predicates that say which challenges are bad take neither: leanVM's doom (`leanVmCert`'s `D`) is a
predicate on interactive histories, and the batching's (`LambdaBad`, the sumcheck rounds of
`BadRoundWith`) are predicates on challenges and the children's claims. The answers enter only
through the runs that compute the challenges and authenticate the openings.

The verifier's run is an oracle computation over leanVM's two oracles, Keccak-256 and
Keccak-f[1600] (`verifierComp`); answered by `hash` and `perm` it is `Rom.verify`
(`simulateQ_verify`). **`runInputs`** is the list of the queries that computation makes under the
answers, up to the first one left unanswered: the inputs the run evaluates.

* `simulateQ_congr`: an oracle computation answered by two implementations that agree on the queries
  it makes under the first gives the same result.
* `unlisted_congr`, `incompleteQueryEscape_congr`, `witnessEscape_congr`: the events of one proof
  are unchanged when `hash` and `perm` are replaced by answers that agree with them on the inputs the
  verifier's run evaluates under the full answers and under the answers the list explains, and, for
  the hash, at the listed inputs and the IV input (`AgreeOnRuns`). The run under the full answers is
  part of it because `Unlisted` is about that run: it accepts by hashing an unlisted input.
* `batchBadWith_congr`: the batching's bad challenge is unchanged when the answers agree on the
  inputs the batching transcript evaluates (`batchInputs`).

The extracted history the escape events read is leanVM's `extractedHistory`, a run with the
history recorded (`Rom.xrun`). `xrunM` is the same run in any monad, so that it too is an oracle
computation; `xrun_eq_join` and `runWithHash_eq_map` tie it to `Rom.xrun` and to the verifier's run.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Node LeanVM.Guest.Batch OracleComp OracleSpec

@[expose] public section

/-! ## Oracle computations answered in `Option` -/

/-- The answers `hash` and `perm` as an implementation of the two oracles. -/
def answersImpl (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState) :
    QueryImpl KeccakCalls Option
  | .inl x => hash x
  | .inr s => perm s

/-- **The queries an oracle computation makes** answered by `impl`, in order, up to the first one
left unanswered. -/
def queriesUnder (impl : QueryImpl KeccakCalls Option) {α : Type} :
    OracleComp KeccakCalls α → List (Bytes ⊕ KeccakState)
  | PFunctor.FreeM.pure _ => []
  | PFunctor.FreeM.liftBind t k => t ::
      match impl t with
      | some u => queriesUnder impl (k u)
      | none => []

/-- **An oracle computation reads its implementation only at its queries.** -/
theorem simulateQ_congr {impl impl' : QueryImpl KeccakCalls Option} {α : Type} :
    ∀ (oa : OracleComp KeccakCalls α), (∀ t ∈ queriesUnder impl oa, impl' t = impl t) →
      simulateQ impl' oa = simulateQ impl oa
  | PFunctor.FreeM.pure a, _ => rfl
  | PFunctor.FreeM.liftBind t k, h => by
    have ht := h t (by rw [queriesUnder]; exact List.mem_cons_self)
    change (impl' t >>= fun u ↦ simulateQ impl' (k u)) = (impl t >>= fun u ↦ simulateQ impl (k u))
    rw [ht]
    cases hu : impl t with
    | none => rfl
    | some u =>
      change simulateQ impl' (k u) = simulateQ impl (k u)
      refine simulateQ_congr (k u) fun t' h' ↦ h t' ?_
      simp only [queriesUnder, hu, List.mem_cons]
      exact Or.inr h'

/-- A computation followed by a pure step makes the computation's queries. -/
theorem queriesUnder_map (impl : QueryImpl KeccakCalls Option) {α β : Type} (g : α → β) :
    ∀ (oa : OracleComp KeccakCalls α), queriesUnder impl (g <$> oa) = queriesUnder impl oa
  | PFunctor.FreeM.pure a => rfl
  | PFunctor.FreeM.liftBind t k => by
    change queriesUnder impl (PFunctor.FreeM.liftBind t fun u ↦ g <$> k u) = _
    simp only [queriesUnder]
    cases impl t with
    | none => rfl
    | some u => exact congrArg (t :: ·) (queriesUnder_map impl g (k u))

/-! ## The run with its history, in any monad -/

section XRunM

variable {m : Type → Type} [Monad m] (Hx : Bytes → Option Digest) (H : Bytes → m Digest)
  (F : KeccakState → m KeccakState)

/-- leanVM's run with its extracted history (`Rom.xrun`) in any monad: the hash `H` and the
permutation `F` answer the run, and `Hx` the extraction of the committed words. -/
noncomputable def xrunM {α : Type} : VerifierProgram α → VerifierProgramState → List Ev →
    m (Option (α × VerifierProgramState × List Ev))
  | .ret a, s, h => pure (some (a, s, h))
  | .fail, _, _ => pure none
  | .read k, s, h => match s.stream with
    | [] => pure none
    | x :: xs => do
      let sp ← absorb F s.sponge x dsObserve
      xrunM (k x) { s with sponge := sp, stream := xs } (h ++ [Ev.read x])
  | .sample k, s, h => do
    let r ← squeeze F s.sponge
    xrunM (k r.1) { s with sponge := r.2 } (h ++ [Ev.sample r.1])
  | .grind bits k, s, h => match s.stream with
    | [] => pure none
    | n :: xs => do
      let sp ← absorb F s.sponge n dsPowNonce
      let r ← squeeze F sp
      if powOk bits r.1 then xrunM k { s with sponge := r.2, stream := xs } (h ++ [Ev.grind bits])
      else pure none
  | .commit height width k, s, h => match s.stream with
    | x0 :: x1 :: xs => do
      let sp0 ← absorb F s.sponge x0 dsObserve
      let sp1 ← absorb F sp0 x1 dsObserve
      match digestFromHalves (x0, x1) with
      | some root =>
        xrunM k { s with sponge := sp1, stream := xs, roots := s.roots ++ [(root, height, width)] }
          (h ++ [Ev.commit height width (extract Hx root height width)])
      | none => pure none
    | _ => pure none
  | .query i ps k, s, h => match s.roots[i]?, s.openings with
    | some (root, height, width), phase :: rest => do
      match ← openPhaseWithHash H root height width ps phase with
      | some rows => xrunM (k rows) { s with openings := rest } (h ++ [Ev.query rows])
      | none => pure none
    | _, _ => pure none

/-- The run's outcome without its history. -/
def dropHistory {α : Type} : Option (α × VerifierProgramState × List Ev) →
    Option (α × VerifierProgramState) :=
  Option.map fun r ↦ (r.1, r.2.1)

/-- **The run with its history is the verifier's run**, its history dropped. -/
theorem runWithHash_eq_map [LawfulMonad m] {α : Type} :
    ∀ (P : VerifierProgram α) (s : VerifierProgramState) (h : List Ev),
      runWithHash H F P s = dropHistory <$> xrunM Hx H F P s h
  | .ret a, s, h => by simp [runWithHash, xrunM, dropHistory]
  | .fail, s, h => by simp [runWithHash, xrunM, dropHistory]
  | .read k, s, h => by
    simp only [runWithHash, xrunM]
    rcases hs : s.stream with _ | ⟨x, xs⟩
    · simp [dropHistory]
    · simp only [map_bind]
      congr 1; funext sp; exact runWithHash_eq_map _ _ _
  | .sample k, s, h => by
    simp only [runWithHash, xrunM, map_bind]
    congr 1; funext r; exact runWithHash_eq_map _ _ _
  | .grind bits k, s, h => by
    simp only [runWithHash, xrunM]
    rcases hs : s.stream with _ | ⟨n, xs⟩
    · simp [dropHistory]
    · simp only [map_bind]
      congr 1; funext sp; congr 1; funext r
      split
      · exact runWithHash_eq_map _ _ _
      · simp [dropHistory]
  | .commit height width k, s, h => by
    simp only [runWithHash, xrunM]
    rcases hs : s.stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
    · simp [dropHistory]
    · simp [dropHistory]
    · simp only [map_bind]
      congr 1; funext sp0; congr 1; funext sp1
      rcases digestFromHalves (x0, x1) with _ | root
      · simp [dropHistory]
      · exact runWithHash_eq_map _ _ _
  | .query i ps k, s, h => by
    simp only [runWithHash, xrunM]
    rcases hr : s.roots[i]? with _ | ⟨root, height, width⟩ <;>
      rcases ho : s.openings with _ | ⟨phase, rest⟩
    · simp [dropHistory]
    · simp [dropHistory]
    · simp [dropHistory]
    · simp only [map_bind]
      congr 1; funext o
      rcases o with _ | rows
      · simp [dropHistory]
      · exact runWithHash_eq_map _ _ _

end XRunM

/-- **leanVM's run with its history is `xrunM` in `Option`**, a missing answer and a rejection
both `none`. -/
theorem xrun_eq_join (H : Bytes → Option Digest) (F : KeccakState → Option KeccakState)
    {α : Type} :
    ∀ (P : VerifierProgram α) (s : VerifierProgramState) (h : List Ev),
      xrun H F P s h = (xrunM (m := Option) H H F P s h).join
  | .ret a, s, h => rfl
  | .fail, s, h => rfl
  | .read k, s, h => by
    simp only [xrun, xrunM]
    rcases hs : s.stream with _ | ⟨x, xs⟩
    · rfl
    · dsimp only
      rcases Compile.absorb (m := Option) F s.sponge x dsObserve with _ | sp
      · rfl
      · exact xrun_eq_join H F _ _ _
  | .sample k, s, h => by
    simp only [xrun, xrunM]
    rcases squeeze (m := Option) F s.sponge with _ | r
    · rfl
    · exact xrun_eq_join H F _ _ _
  | .grind bits k, s, h => by
    simp only [xrun, xrunM]
    rcases hs : s.stream with _ | ⟨n, xs⟩
    · rfl
    · dsimp only
      rcases Compile.absorb (m := Option) F s.sponge n dsPowNonce with _ | sp
      · rfl
      · simp only [Option.bind_eq_bind, Option.bind_some]
        rcases squeeze (m := Option) F sp with _ | r
        · rfl
        · simp only [Option.bind_some]
          by_cases hp : powOk bits r.1
          · simp only [hp, ↓reduceIte]
            exact xrun_eq_join H F _ _ _
          · simp only [hp, Bool.false_eq_true, ↓reduceIte]
            rfl
  | .commit height width k, s, h => by
    simp only [xrun, xrunM]
    rcases hs : s.stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
    · rfl
    · rfl
    · dsimp only
      rcases Compile.absorb (m := Option) F s.sponge x0 dsObserve with _ | sp0
      · rfl
      · simp only [Option.bind_eq_bind, Option.bind_some]
        rcases Compile.absorb (m := Option) F sp0 x1 dsObserve with _ | sp1
        · rfl
        · simp only [Option.bind_some]
          rcases digestFromHalves (x0, x1) with _ | root
          · rfl
          · exact xrun_eq_join H F _ _ _
  | .query i ps k, s, h => by
    simp only [xrun, xrunM]
    rcases hr : s.roots[i]? with _ | ⟨root, height, width⟩ <;>
      rcases ho : s.openings with _ | ⟨phase, rest⟩
    · rfl
    · rfl
    · rfl
    · dsimp only
      rcases openPhaseWithHash (m := Option) H root height width ps phase with _ | _ | rows
      · rfl
      · rfl
      · exact xrun_eq_join H F _ _ _

/-- **The run with its history commutes with simulation**, as leanVM's run does
(`simulateQ_run`). -/
theorem simulateQ_xrunM (impl : QueryImpl KeccakCalls Option) (Hx : Bytes → Option Digest)
    {α : Type} :
    ∀ (P : VerifierProgram α) (s : VerifierProgramState) (h : List Ev),
      simulateQ impl (xrunM Hx callKeccak256 callKeccakF1600 P s h) =
        xrunM Hx (implH impl) (implF impl) P s h
  | .ret a, s, h => by simp [xrunM]
  | .fail, s, h => by simp [xrunM]
  | .read k, s, h => by
    simp only [xrunM]
    rcases hs : s.stream with _ | ⟨x, xs⟩
    · simp
    · simp only [simulateQ_bind, simulateQ_absorb]
      congr 1; funext sp; exact simulateQ_xrunM impl Hx _ _ _
  | .sample k, s, h => by
    simp only [xrunM, simulateQ_bind, simulateQ_squeeze]
    congr 1; funext r; exact simulateQ_xrunM impl Hx _ _ _
  | .grind bits k, s, h => by
    simp only [xrunM]
    rcases hs : s.stream with _ | ⟨n, xs⟩
    · simp
    · simp only [simulateQ_bind, simulateQ_absorb, simulateQ_squeeze]
      congr 1; funext sp; congr 1; funext r
      split
      · exact simulateQ_xrunM impl Hx _ _ _
      · simp
  | .commit height width k, s, h => by
    simp only [xrunM]
    rcases hs : s.stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
    · simp
    · simp
    · simp only [simulateQ_bind, simulateQ_absorb]
      congr 1; funext sp0; congr 1; funext sp1
      rcases digestFromHalves (x0, x1) with _ | root
      · simp
      · exact simulateQ_xrunM impl Hx _ _ _
  | .query i ps k, s, h => by
    simp only [xrunM]
    rcases hr : s.roots[i]? with _ | ⟨root, height, width⟩ <;>
      rcases ho : s.openings with _ | ⟨phase, rest⟩
    · simp
    · simp
    · simp
    · simp only [simulateQ_bind, simulateQ_openPhase]
      congr 1; funext o
      rcases o with _ | rows
      · simp
      · exact simulateQ_xrunM impl Hx _ _ _

/-! ## The seeded run -/

section Seeded

variable {m : Type → Type} [Monad m] (Hx : Bytes → Option Digest) (H : Bytes → m Digest)
  (F : KeccakState → m KeccakState)

/-- The seeded verifier's run with its extracted history, in any monad. -/
noncomputable def xverifyM (σ : Seed) (P : VerifierProgram Bool) (π : Proof) :
    m (Option (Bool × VerifierProgramState × List Ev)) := do
  let seed ← σ.run H F
  xrunM Hx H F P ⟨⟨seed, []⟩, π.stream, π.openings, []⟩ []

/-- The verdict of a run with its history: `true` with the scalars and the openings consumed. -/
def acceptOf : Option (Bool × VerifierProgramState × List Ev) → Bool
  | some (true, s, _) => s.stream.isEmpty && s.openings.isEmpty
  | _ => false

/-- **The seeded verifier is the seeded run with its history**, its verdict read off. -/
theorem verify_eq_map [LawfulMonad m] (σ : Seed) (P : VerifierProgram Bool) (π : Proof) :
    Rom.verify H F σ P π = acceptOf <$> xverifyM Hx H F σ P π := by
  simp only [Rom.verify, runProofWithHash, xverifyM, map_bind]
  congr 1; funext seed
  rw [runWithHash_eq_map Hx H F _ _ [], map_eq_bind_pure_comp, map_eq_bind_pure_comp, bind_assoc]
  congr 1; funext o
  rcases o with _ | ⟨_ | _, s, _⟩ <;> simp [dropHistory, acceptOf]

end Seeded

/-- The roots of a run with its history. -/
def rootsOf : Option (Option (Bool × VerifierProgramState × List Ev)) → List (Digest × ℕ × ℕ)
  | some (some (_, s, _)) => s.roots
  | _ => []

/-- The history of a run with its history. -/
def historyOf : Option (Option (Bool × VerifierProgramState × List Ev)) → List Ev
  | some (some (_, _, h)) => h
  | _ => []

/-- leanVM's extracted history is the seeded run's. -/
theorem extractedHistory_eq (H : Bytes → Option Digest) (F : KeccakState → Option KeccakState)
    (σ : Seed) (P : VerifierProgram Bool) (π : Proof) :
    extractedHistory H F σ P π = historyOf (xverifyM (m := Option) H H F σ P π) := by
  unfold extractedHistory extractedFrom xverifyM
  rcases σ.run H F with _ | seed
  · rfl
  · simp only [Option.bind_eq_bind, Option.bind_some]
    rw [xrun_eq_join]
    rcases xrunM (m := Option) H H F P ⟨⟨seed, []⟩, π.stream, π.openings, []⟩ [] with
      _ | _ | ⟨_, _, _⟩ <;> rfl

/-- The seeded run in `Option` is the oracle computation answered by the answers. -/
theorem xverifyM_eq_simulateQ (Hx : Bytes → Option Digest) (hash : Bytes → Option Digest)
    (perm : KeccakState → Option KeccakState) (σ : Seed) (P : VerifierProgram Bool) (π : Proof) :
    xverifyM (m := Option) Hx hash perm σ P π =
      simulateQ (answersImpl hash perm) (xverifyM Hx callKeccak256 callKeccakF1600 σ P π) := by
  simp only [xverifyM, simulateQ_bind, simulateQ_seedRun, simulateQ_xrunM]
  rfl

/-! ## The events of one proof -/

variable (prog : LeanIsaProgram) (input : PublicInput)

/-- **The inputs the verifier's run evaluates** under the answers `hash` and `perm`: the queries of
the seeded verifier as an oracle computation, up to the first one left unanswered. -/
def runInputs (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState)
    (π : Proof) : List (Bytes ⊕ KeccakState) :=
  queriesUnder (answersImpl hash perm) (verifierComp (seedOf prog input) (programOf prog input) π)

/-- **The answers agree where the events read them**: `hash'` and `perm'` answer as `hash` and
`perm` at the inputs the verifier's run evaluates under the full answers and under the answers the
list explains, and `hash'` as `hash` at the listed inputs and the IV input. -/
def AgreeOnRuns (hash hash' : Bytes → Option Digest) (perm perm' : KeccakState → Option KeccakState)
    (L : List Bytes) (π : Proof) : Prop :=
  (∀ x ∈ ivInput prog :: L, hash' x = hash x) ∧
    (∀ t ∈ runInputs prog input hash perm π, answersImpl hash' perm' t = answersImpl hash perm t) ∧
    ∀ t ∈ runInputs prog input (listedTable prog hash L) perm π,
      answersImpl (listedTable prog hash L) perm' t = answersImpl (listedTable prog hash L) perm t

variable {prog input}

/-- The seeded run reads the answers only at the run's inputs. -/
theorem xverifyM_congr (Hx : Bytes → Option Digest) {hash hash' : Bytes → Option Digest}
    {perm perm' : KeccakState → Option KeccakState} {π : Proof}
    (h : ∀ t ∈ runInputs prog input hash perm π,
      answersImpl hash' perm' t = answersImpl hash perm t) :
    xverifyM (m := Option) Hx hash' perm' (seedOf prog input) (programOf prog input) π =
      xverifyM (m := Option) Hx hash perm (seedOf prog input) (programOf prog input) π := by
  rw [xverifyM_eq_simulateQ, xverifyM_eq_simulateQ]
  refine simulateQ_congr _ fun t ht ↦ h t ?_
  rw [runInputs, verifierComp, verify_eq_map Hx, queriesUnder_map]
  exact ht

theorem accepted_congr {hash hash' : Bytes → Option Digest}
    {perm perm' : KeccakState → Option KeccakState} {π : Proof}
    (h : ∀ t ∈ runInputs prog input hash perm π,
      answersImpl hash' perm' t = answersImpl hash perm t) :
    Accepted (seededLeanVm prog input) hash' perm' π ↔ Accepted (seededLeanVm prog input) hash perm π := by
  simp only [Accepted, verify_eq_map (fun _ ↦ none), xverifyM_congr _ h]

theorem listedTable_congr {hash hash' : Bytes → Option Digest} {L : List Bytes}
    (h : ∀ x ∈ ivInput prog :: L, hash' x = hash x) :
    listedTable prog hash' L = listedTable prog hash L := by
  funext x
  unfold listedTable listedAnswers
  split_ifs with hx
  · exact h x hx
  · rfl

variable {hash hash' : Bytes → Option Digest} {perm perm' : KeccakState → Option KeccakState}
  {L : List Bytes} {π : Proof}

theorem listedHistory_congr (h : AgreeOnRuns prog input hash hash' perm perm' L π) :
    listedHistory (seededLeanVm prog input) hash' perm' L π = listedHistory (seededLeanVm prog input) hash perm L π := by
  simp only [listedHistory, listedTable_congr h.1, extractedHistory_eq, xverifyM_congr _ h.2.2]

theorem listedRoots_congr (h : AgreeOnRuns prog input hash hash' perm perm' L π) :
    listedRoots (seededLeanVm prog input) hash' perm' L π = listedRoots (seededLeanVm prog input) hash perm L π := by
  have key : ∀ perm₀ : KeccakState → Option KeccakState,
      listedRoots (seededLeanVm prog input) hash perm₀ L π = rootsOf (xverifyM (m := Option)
        (fun _ ↦ none) (listedTable prog hash L) perm₀ (seedOf prog input) (programOf prog input)
        π) := by
    intro perm₀
    unfold listedRoots xverifyM
    rcases (seedOf prog input).run (listedTable prog hash L) perm₀ with _ | seed
    · rfl
    · simp only [Option.bind_eq_bind, Option.bind_some]
      rw [runWithHash_eq_map (fun _ ↦ none) _ _ _ _ []]
      rcases xrunM (m := Option) (fun _ ↦ none) (listedTable prog hash L) perm₀
          (programOf prog input)
        ⟨⟨seed, []⟩, π.stream, π.openings, []⟩ [] with _ | _ | ⟨_, _, _⟩ <;> rfl
  have hL : listedRoots (seededLeanVm prog input) hash' perm' L π = listedRoots (seededLeanVm prog input) hash perm' L π := by
    simp only [listedRoots, listedTable_congr h.1]
  rw [hL, key, key, xverifyM_congr _ h.2.2]

theorem accepted_listed_congr (h : AgreeOnRuns prog input hash hash' perm perm' L π) :
    Accepted (seededLeanVm prog input) (listedTable prog hash' L) perm' π ↔
      Accepted (seededLeanVm prog input) (listedTable prog hash L) perm π := by
  rw [listedTable_congr h.1]
  exact accepted_congr h.2.2

/-- **An unlisted input reads the answers only where the runs do.** -/
theorem unlisted_congr (h : AgreeOnRuns prog input hash hash' perm perm' L π) :
    Unlisted (seededLeanVm prog input) hash' perm' L π ↔ Unlisted (seededLeanVm prog input) hash perm L π := by
  simp only [Unlisted, accepted_congr h.2.1, accepted_listed_congr h]

theorem leavesDoom_congr (h : AgreeOnRuns prog input hash hash' perm perm' L π) (h0 h_e : List Ev) :
    LeavesDoom (seededLeanVm prog input) hash' perm' L π h0 h_e ↔ LeavesDoom (seededLeanVm prog input) hash perm L π h0 h_e := by
  simp only [LeavesDoom, listedHistory_congr h]

theorem completeAt_congr (h : AgreeOnRuns prog input hash hash' perm perm' L π) (h0 : List Ev) :
    CompleteAt (seededLeanVm prog input) hash' perm' L π h0 ↔ CompleteAt (seededLeanVm prog input) hash perm L π h0 := by
  simp only [CompleteAt, listedRoots_congr h, listedTable_congr h.1]

/-- **An escape at a column query over an incomplete word reads the answers only where the runs
do.** -/
theorem incompleteQueryEscape_congr (h : AgreeOnRuns prog input hash hash' perm perm' L π) :
    IncompleteQueryEscape (seededLeanVm prog input) hash' perm' L π ↔
      IncompleteQueryEscape (seededLeanVm prog input) hash perm L π := by
  simp only [IncompleteQueryEscape, accepted_congr h.2.1, leavesDoom_congr h, completeAt_congr h]

/-- **Any other escape reads the answers only where the runs do.** -/
theorem witnessEscape_congr (h : AgreeOnRuns prog input hash hash' perm perm' L π) :
    WitnessEscape (seededLeanVm prog input) hash' perm' L π ↔ WitnessEscape (seededLeanVm prog input) hash perm L π := by
  simp only [WitnessEscape, accepted_congr h.2.1, leavesDoom_congr h, completeAt_congr h]

/-! ## The batching's bad challenge -/

section Batching

/-- `obsAllWith` as an oracle computation. -/
def obsAllC (sp : Sponge) (xs : List E) : OracleComp KeccakCalls Sponge :=
  xs.foldlM (fun sp x ↦ Compile.absorb callKeccakF1600 sp x dsObserve) sp

/-- `roundStepWith` as an oracle computation. -/
def roundStepC (st : E × Sponge) (g : E × E) : OracleComp KeccakCalls (E × Sponge) := do
  let sp ← obsAllC st.2 [g.1, g.2]
  let r ← Compile.squeeze callKeccakF1600 sp
  pure (sumcheckRoundPolynomial st.1 g r.1, r.2)

/-- `roundsWith` as an oracle computation. -/
def roundsC : List (E × E) → E → Sponge → OracleComp KeccakCalls ((List E × E) × Sponge)
  | [], claim, sp => pure (([], claim), sp)
  | round :: rest, claim, sp => do
    let st ← roundStepC (claim, sp) round
    let res ← roundsC rest st.1 st.2
    pure ((challengeOf st.2.state :: res.1.1, res.1.2), res.2)

/-- `roundStateWith` as an oracle computation. -/
def roundStateC (rounds : List (E × E)) (claim : E) (sp : Sponge) :
    ℕ → OracleComp KeccakCalls (E × Sponge)
  | 0 => pure (claim, sp)
  | j + 1 => do
    let st ← roundStateC rounds claim sp j
    roundStepC st (rounds.getD j (0, 0))

/-- `batchSpongeWith` as an oracle computation. -/
def batchSpongeC (cs : List ChildClaims) : OracleComp KeccakCalls Sponge := do
  let d ← callKeccak256 batchingLabel
  let s ← callKeccakF1600 (seedInput d (Vector.replicate 4 0))
  obsAllC ⟨s, []⟩ (cellsBeforeChallenge cs)

/-- `lambdasWith` as an oracle computation. -/
def lambdasC (cs : List ChildClaims) : OracleComp KeccakCalls (List (E × E) × Sponge) := do
  let sp ← batchSpongeC cs
  let r ← Compile.squeeze callKeccakF1600 sp
  pure (lambdaPowers r.1 cs.length, r.2)

variable (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState)

theorem simulateQ_obsAllC :
    ∀ (sp : Sponge) (xs : List E),
      simulateQ (answersImpl hash perm) (obsAllC sp xs) = obsAllWith perm sp xs
  | sp, [] => rfl
  | sp, x :: xs => by
    simp only [obsAllC, obsAllWith, List.foldlM_cons, simulateQ_bind, simulateQ_absorb]
    congr 1; funext sp'; exact simulateQ_obsAllC sp' xs

theorem simulateQ_roundStepC (st : E × Sponge) (g : E × E) :
    simulateQ (answersImpl hash perm) (roundStepC st g) = roundStepWith perm st g := by
  simp only [roundStepC, roundStepWith, simulateQ_bind, simulateQ_obsAllC, simulateQ_squeeze,
    simulateQ_pure]
  rfl

theorem simulateQ_roundsC :
    ∀ (rounds : List (E × E)) (claim : E) (sp : Sponge),
      simulateQ (answersImpl hash perm) (roundsC rounds claim sp) = roundsWith perm rounds claim sp
  | [], claim, sp => rfl
  | round :: rest, claim, sp => by
    simp only [roundsC, roundsWith, simulateQ_bind, simulateQ_roundStepC, simulateQ_pure]
    congr 1; funext st; rw [simulateQ_roundsC rest]

theorem simulateQ_roundStateC (rounds : List (E × E)) (claim : E) (sp : Sponge) :
    ∀ j, simulateQ (answersImpl hash perm) (roundStateC rounds claim sp j) =
      roundStateWith perm rounds claim sp j
  | 0 => rfl
  | j + 1 => by
    simp only [roundStateC, roundStateWith, simulateQ_bind, simulateQ_roundStepC,
      simulateQ_roundStateC rounds claim sp j]
    rfl

theorem simulateQ_lambdasC (cs : List ChildClaims) :
    simulateQ (answersImpl hash perm) (lambdasC cs) = lambdasWith hash perm cs := by
  simp only [lambdasC, batchSpongeC, lambdasWith, batchSpongeWith, simulateQ_bind,
    simulateQ_queryH, simulateQ_queryF, simulateQ_obsAllC, simulateQ_squeeze, simulateQ_pure]
  rfl

/-- **The inputs the batching transcript evaluates** under the answers: the queries of its seed,
absorptions and `λ`'s squeeze, then of its sumcheck rounds. -/
def batchInputs (cs : List ChildClaims) (h : BatchingHints) : List (Bytes ⊕ KeccakState) :=
  queriesUnder (answersImpl hash perm) (lambdasC cs) ++
    match lambdasWith hash perm cs with
    | some (lambdas, sp) =>
      queriesUnder (answersImpl hash perm)
          (roundsC h.sumcheckMessages (batchedClaim cs lambdas) sp) ++
        (List.range h.sumcheckMessages.length).flatMap fun j ↦
          queriesUnder (answersImpl hash perm)
            (roundStateC h.sumcheckMessages (batchedClaim cs lambdas) sp j)
    | none => []

variable {hash perm}

/-- **The batching's bad challenge reads the answers only where its transcript does.** -/
theorem batchBadWith_congr {hash' : Bytes → Option Digest}
    {perm' : KeccakState → Option KeccakState}
    {bytecode : List K} {cs : List ChildClaims} {h : BatchingHints}
    (hA : ∀ t ∈ batchInputs hash perm cs h, answersImpl hash' perm' t = answersImpl hash perm t) :
    BatchBadWith hash' perm' bytecode cs h ↔ BatchBadWith hash perm bytecode cs h := by
  have hl : lambdasWith hash' perm' cs = lambdasWith hash perm cs := by
    rw [← simulateQ_lambdasC, ← simulateQ_lambdasC]
    exact simulateQ_congr _ fun t ht ↦ hA t (List.mem_append_left _ ht)
  unfold BatchBadWith
  rw [hl]
  refine exists_congr fun lambdas ↦ exists_congr fun sp ↦ and_congr_right fun he ↦
    or_congr_right (exists_congr fun j ↦ and_congr_right fun hj ↦ ?_)
  have hin : ∀ t, t ∈ queriesUnder (answersImpl hash perm)
        (roundsC h.sumcheckMessages (batchedClaim cs lambdas) sp) ++
      (List.range h.sumcheckMessages.length).flatMap (fun j ↦
        queriesUnder (answersImpl hash perm)
          (roundStateC h.sumcheckMessages (batchedClaim cs lambdas) sp j)) →
      answersImpl hash' perm' t = answersImpl hash perm t := fun t ht ↦
    hA t (by rw [batchInputs, he]; exact List.mem_append_right _ ht)
  have hr : roundsWith perm' h.sumcheckMessages (batchedClaim cs lambdas) sp =
      roundsWith perm h.sumcheckMessages (batchedClaim cs lambdas) sp := by
    rw [← simulateQ_roundsC hash' perm', ← simulateQ_roundsC hash perm]
    exact simulateQ_congr _ fun t ht ↦ hin t (List.mem_append_left _ ht)
  have hs : roundStateWith perm' h.sumcheckMessages (batchedClaim cs lambdas) sp j =
      roundStateWith perm h.sumcheckMessages (batchedClaim cs lambdas) sp j := by
    rw [← simulateQ_roundStateC hash' perm', ← simulateQ_roundStateC hash perm]
    exact simulateQ_congr _ fun t ht ↦ hin t (List.mem_append_right _
      (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, ht⟩))
  simp only [BadRoundWith, hr, hs]

end Batching


/-! ## Any seeded verifier -/

section Verifier

variable (V : SeededVerifier)

/-- **The inputs the verifier `V` evaluates** under the answers. -/
def runInputsOf (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState)
    (π : Proof) : List (Bytes ⊕ KeccakState) :=
  queriesUnder (answersImpl hash perm) (verifierComp V.seed V.program π)

/-- **The answers agree where the listed run reads them**: at the listed inputs and the IV input,
and at the inputs the verifier's run evaluates under the answers the list explains. -/
def AgreeListed (hash hash' : Bytes → Option Digest) (perm perm' : KeccakState → Option KeccakState)
    (L : List Bytes) (π : Proof) : Prop :=
  (∀ x ∈ ivInput V.prog :: L, hash' x = hash x) ∧
    ∀ t ∈ runInputsOf V (listedTable V.prog hash L) perm π,
      answersImpl (listedTable V.prog hash L) perm' t =
        answersImpl (listedTable V.prog hash L) perm t

variable {V}

/-- The seeded run reads the answers only at the inputs it evaluates. -/
theorem xverifyM_congr' (Hx : Bytes → Option Digest) {σ : Seed} {P : VerifierProgram Bool}
    {hash hash' : Bytes → Option Digest} {perm perm' : KeccakState → Option KeccakState}
    {π : Proof} (h : ∀ t ∈ queriesUnder (answersImpl hash perm) (verifierComp σ P π),
      answersImpl hash' perm' t = answersImpl hash perm t) :
    xverifyM (m := Option) Hx hash' perm' σ P π = xverifyM (m := Option) Hx hash perm σ P π := by
  rw [xverifyM_eq_simulateQ, xverifyM_eq_simulateQ]
  refine simulateQ_congr _ fun t ht ↦ h t ?_
  rw [verifierComp, verify_eq_map Hx, queriesUnder_map]
  exact ht

theorem accepted_congrOf {hash hash' : Bytes → Option Digest}
    {perm perm' : KeccakState → Option KeccakState} {π : Proof}
    (h : ∀ t ∈ runInputsOf V hash perm π, answersImpl hash' perm' t = answersImpl hash perm t) :
    Accepted V hash' perm' π ↔ Accepted V hash perm π := by
  simp only [Accepted, verify_eq_map (fun _ ↦ none), xverifyM_congr' _ h]

variable {hash hash' : Bytes → Option Digest} {perm perm' : KeccakState → Option KeccakState}
  {L : List Bytes} {π : Proof}

theorem listedHistory_congrOf (h : AgreeListed V hash hash' perm perm' L π) :
    listedHistory V hash' perm' L π = listedHistory V hash perm L π := by
  simp only [listedHistory, listedTable_congr h.1, extractedHistory_eq, xverifyM_congr' _ h.2]

theorem listedRoots_congrOf (h : AgreeListed V hash hash' perm perm' L π) :
    listedRoots V hash' perm' L π = listedRoots V hash perm L π := by
  have key : ∀ perm₀ : KeccakState → Option KeccakState,
      listedRoots V hash perm₀ L π = rootsOf (xverifyM (m := Option)
        (fun _ ↦ none) (listedTable V.prog hash L) perm₀ V.seed V.program π) := by
    intro perm₀
    unfold listedRoots xverifyM
    rcases V.seed.run (listedTable V.prog hash L) perm₀ with _ | seed
    · rfl
    · simp only [Option.bind_eq_bind, Option.bind_some]
      rw [runWithHash_eq_map (fun _ ↦ none) _ _ _ _ []]
      rcases xrunM (m := Option) (fun _ ↦ none) (listedTable V.prog hash L) perm₀ V.program
        ⟨⟨seed, []⟩, π.stream, π.openings, []⟩ [] with _ | _ | ⟨_, _, _⟩ <;> rfl
  have hL : listedRoots V hash' perm' L π = listedRoots V hash perm' L π := by
    simp only [listedRoots, listedTable_congr h.1]
  rw [hL, key, key, xverifyM_congr' _ h.2]

theorem accepted_listed_congrOf (h : AgreeListed V hash hash' perm perm' L π) :
    Accepted V (listedTable V.prog hash' L) perm' π ↔
      Accepted V (listedTable V.prog hash L) perm π := by
  rw [listedTable_congr h.1]
  exact accepted_congrOf h.2

end Verifier

end
end Recursion
