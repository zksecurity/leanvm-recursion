/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Wire.Proof

/-! Transcript reconstruction and grinding validation share one duplex traversal. -/

set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
set_option maxRecDepth 8192
@[expose] public section
namespace LeanVmSecurity.Wire
open LeanVmSecurity.Compiled Interaction Interaction.Oracle Interaction.Oracle.Security StateRestoration
/-- Replay challenges and check announcements and grinding with one duplex traversal. -/
def replayChecked : {original : Protocol} → (presentation : Presentation original) → Readers presentation →
    Transcript.State → Messages PUnit (StandardBcs.compiledCoin Commit.Digest presentation.coin) →
    (StandardBcs.compile Commit.Digest presentation.coin).tree.ExecutionPath × Bool
  | _, .refine wire _, readers, state, messages => replayChecked wire readers state messages
  | _, .done, _, _, _ => (PUnit.unit, true)
  | _, @Presentation.sender _ _ _ encode next, readers, state, messages =>
    let rest := replayChecked (next messages.1) (readers.2 messages.1)
      (Transcript.replay state (encode messages.1)) messages.2
    (⟨messages.1, rest.1⟩, rest.2)
  | _, @Presentation.reveal _ _ _ _ encode next, readers, state, messages =>
    let rest := replayChecked next readers.2 (Transcript.replay state (encode messages.1)) messages.2
    (⟨messages.1, rest.1⟩, rest.2)
  | _, @Presentation.merkle _ _ _ _ _ next, readers, state, messages =>
    let rest := replayChecked next readers.2 (Transcript.replay state (Transcript.digestEvents messages.1)) messages.2
    (⟨messages.1, rest.1⟩, rest.2)
  | _, @Presentation.announce _ _ _ encode valid next, readers, state, messages =>
    let rest := replayChecked (next messages.1) (readers.2.2 messages.1)
      (Transcript.replay state (encode messages.1)) messages.2
    (⟨messages.1, rest.1⟩, @decide (valid messages.1) (readers.2.1 messages.1) && rest.2)
  | _, .grind bits next, readers, state, messages =>
    let probe := Transcript.grindCheck state bits messages.1
    let rest := replayChecked next readers probe.2 messages.2
    (⟨messages.1, rest.1⟩, probe.1 && rest.2)
  | _, @Presentation.challenge _ _ _ _ _ _ _ draw next, readers, state, messages =>
    let challenge := draw.run state
    let rest := replayChecked next readers challenge.2 messages.2
    (⟨challenge.1, rest.1⟩, rest.2)

/-- Combined replay reconstructs the exact observer execution path. -/
theorem replayChecked_path {original : Protocol} (presentation : Presentation original)
    (readers : Readers presentation) (state : Transcript.State)
    (messages : Messages PUnit (StandardBcs.compiledCoin Commit.Digest presentation.coin)) :
    (replayChecked presentation readers state messages).1 =
      WireObserver.execute _ presentation.observer state messages := by
  induction presentation generalizing state with
  | refine wire projection ih => exact ih readers state messages
  | done => rfl
  | sender encode next ih => exact congrArg (Sigma.mk messages.1) (ih messages.1 (readers.2 messages.1) _ messages.2)
  | reveal encode next ih => exact congrArg (Sigma.mk messages.1) (ih readers.2 _ messages.2)
  | merkle layout next ih => exact congrArg (Sigma.mk messages.1) (ih readers.2 _ messages.2)
  | announce encode valid next ih => exact congrArg (Sigma.mk messages.1) (ih messages.1 (readers.2.2 messages.1) _ messages.2)
  | grind bits next ih => exact congrArg (Sigma.mk messages.1) (ih readers _ messages.2)
  | challenge move shape draw next ih => exact congrArg (Sigma.mk (draw.run state).1) (ih readers _ messages.2)

/-- Combined replay retains the exact announcement and grinding decision on its path. -/
theorem replayChecked_valid {original : Protocol} (presentation : Presentation original)
    (readers : Readers presentation) (state : Transcript.State)
    (messages : Messages PUnit (StandardBcs.compiledCoin Commit.Digest presentation.coin)) :
    (replayChecked presentation readers state messages).2 =
      grindingCheck presentation readers (replayChecked presentation readers state messages).1 state := by
  induction presentation generalizing state with
  | refine wire projection ih => exact ih readers state messages
  | done => rfl
  | sender encode next ih => exact ih messages.1 (readers.2 messages.1) _ messages.2
  | reveal encode next ih => exact ih readers.2 _ messages.2
  | merkle layout next ih => exact ih readers.2 _ messages.2
  | announce encode valid next ih =>
    change (@decide (valid messages.1) (readers.2.1 messages.1) &&
      (replayChecked (next messages.1) (readers.2.2 messages.1)
        (Transcript.replay state (encode messages.1)) messages.2).2) =
      (@decide (valid messages.1) (readers.2.1 messages.1) &&
        grindingCheck (next messages.1) (readers.2.2 messages.1)
          (replayChecked (next messages.1) (readers.2.2 messages.1)
            (Transcript.replay state (encode messages.1)) messages.2).1
          (Transcript.replay state (encode messages.1)))
    rw [ih]
  | grind bits next ih =>
    change ((Transcript.grindCheck state bits messages.1).1 &&
      (replayChecked next readers (Transcript.grindCheck state bits messages.1).2 messages.2).2) =
      ((Transcript.grindCheck state bits messages.1).1 &&
        grindingCheck next readers
          (replayChecked next readers (Transcript.grindCheck state bits messages.1).2 messages.2).1
          (Transcript.grindCheck state bits messages.1).2)
    rw [ih]
  | challenge move shape draw next ih => exact ih readers _ messages.2
/-- Attach WHIR query positions to a path reconstructed with its grinding checks. -/
def compiledChecked {prog : Semantics.Program} {M p : Nat}
    (setup : SetupData prog M p) (bytecode : ByteArray) (input : Semantics.PublicInput)
    (body : ProofBody setup) :
    StandardBcs.FSProof PUnit Commit.Digest Openings (fun _ => setup.presentation.coin) × Bool :=
  let checked := replayChecked setup.presentation (readers setup) (initialState bytecode input) body.messages
  let path := checked.1
  let parts := Compose.splitPath (Compose.outerProtocol prog setup.layout p) (Whir.opening LeanVmSecurity.Field.E setup.schedule)
    (setup.presentation.openedPath path []).2
  let queries := whirQueries setup.schedule parts.2
  (⟨PUnit.unit, path, body.merkle.val.zipIdx.map
    (fun (batch, index) => (⟨queries[index]?.getD [], (if index = 0 then batch.pruned.fullWidth setup.initialRowWords (2 ^ setup.schedule.lanes)
        else batch.pruned)⟩ : OpeningBatch))⟩, checked.2)

/-- Combined compilation attaches exactly the specification path and query positions. -/
theorem compiledChecked_proof {prog : Semantics.Program} {M p : Nat}
    (setup : SetupData prog M p) (bytecode : ByteArray) (input : Semantics.PublicInput)
    (body : ProofBody setup) :
    (compiledChecked setup bytecode input body).1 = compiled setup bytecode input body := by
  simp only [compiledChecked, compiled, executionPath, replayChecked_path]

/-- Combined compilation retains the exact grinding decision on the compiled path. -/
theorem compiledChecked_valid {prog : Semantics.Program} {M p : Nat}
    (setup : SetupData prog M p) (bytecode : ByteArray) (input : Semantics.PublicInput)
    (body : ProofBody setup) :
    (compiledChecked setup bytecode input body).2 =
      grindingCheck setup.presentation (readers setup) (compiled setup bytecode input body).2.1
        (initialState bytecode input) := by
  change (replayChecked setup.presentation (readers setup) (initialState bytecode input) body.messages).2 = _
  rw [replayChecked_valid, replayChecked_path]
  rfl

end LeanVmSecurity.Wire
