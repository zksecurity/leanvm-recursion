/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Wire.Codec
public import LeanVmSecurity.Compiled.Transcript

/-! Decoding prover messages while erasing every verifier-generated challenge. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

@[expose] public section
namespace LeanVmSecurity.Wire
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Compiled
open Interaction Interaction.Oracle Interaction.Oracle.Security StateRestoration


/-- One scalar decoder at each sender; all receiver nodes consume no proof scalars. -/
def Readers : {original : Protocol} → Presentation original → Type
  | _, .refine wire _ => Readers wire
  | _, .done => PUnit
  | _, @Presentation.sender Moves _ _ _ next =>
      Codec Moves E × ((move : Moves) → Readers (next move))
  | _, @Presentation.reveal Messages _ _ _ _ next => Codec Messages E × Readers next
  | _, @Presentation.merkle _ _ _ _ _ next => Codec Commit.Digest E × Readers next
  | _, @Presentation.announce Moves _ _ _ valid next =>
      Codec Moves E × ((move : Moves) → Decidable (valid move)) × ((move : Moves) → Readers (next move))
  | _, .grind _ next => Readers next
  | _, @Presentation.challenge _ _ _ _ _ _ _ _ next => Readers next

/-- Decide every challenge equality along the actual finite compiled path. -/
def consistentDecidable : {original : Protocol} → (presentation : Presentation original) →
    (table : StateRestoration.PrefixTable PUnit
      (StandardBcs.compiledCoin Commit.Digest presentation.coin)) →
    (path : (StandardBcs.compile Commit.Digest presentation.coin).tree.ExecutionPath) →
    Decidable (CorrelationIntractable.Consistent
      (StandardBcs.compiledCoin Commit.Digest presentation.coin) table path)
  | _, .refine wire _, table, path => consistentDecidable wire table path
  | _, .done, _, _ => isTrue trivial
  | _, @Presentation.sender _ _ _ _ next, table, path =>
      consistentDecidable (next path.1) (fun q => table ⟨path.1, q⟩) path.2
  | _, @Presentation.reveal _ _ _ _ _ next, table, path =>
      consistentDecidable next (fun q => table ⟨path.1, q⟩) path.2
  | _, @Presentation.merkle _ _ _ _ _ next, table, path =>
      consistentDecidable next (fun q => table ⟨path.1, q⟩) path.2
  | _, @Presentation.announce _ _ _ _ _ next, table, path =>
      consistentDecidable (next path.1) (fun q => table ⟨path.1, q⟩) path.2
  | _, .grind _ next, table, path =>
      consistentDecidable next (fun q => table ⟨path.1, q⟩) path.2
  | _, @Presentation.challenge _ _ _ _ _ _ _ draw next, table, path =>
      letI := draw.equal
      @instDecidableAnd (path.1 = table (.inl PUnit.unit)) _ inferInstance
        (consistentDecidable next (fun q => table (.inr ⟨PUnit.unit, q⟩)) path.2)

/-- The complete challenge-erased message codec, preserving dependent sender continuations. -/
def messageCodec : {original : Protocol} → (presentation : Presentation original) →
    Readers presentation → Codec (Messages PUnit (StandardBcs.compiledCoin Commit.Digest presentation.coin)) E
  | _, .refine wire _, readers => messageCodec wire readers
  | _, .done, _ => unit
  | _, @Presentation.sender _ _ _ _ next, readers =>
      readers.1.sigma fun move => messageCodec (next move) (readers.2 move)
  | _, @Presentation.reveal _ _ _ _ _ next, readers =>
      (readers.1.prod (messageCodec next readers.2)).map
        { toFun := fun value => ⟨value.1, value.2⟩
          invFun := fun value => (value.1, value.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
  | _, @Presentation.merkle _ _ _ _ _ next, readers =>
      (readers.1.prod (messageCodec next readers.2)).map
        { toFun := fun value => ⟨value.1, value.2⟩
          invFun := fun value => (value.1, value.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
  | _, @Presentation.announce _ _ _ _ _ next, readers =>
      readers.1.sigma fun move => messageCodec (next move) (readers.2.2 move)
  | _, .grind _ next, readers =>
      (atom.prod (messageCodec next readers)).map
        { toFun := fun value => ⟨value.1, value.2⟩
          invFun := fun value => (value.1, value.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
  | _, @Presentation.challenge _ _ _ _ _ _ _ _ next, readers =>
      unit.prod (messageCodec next readers)

/-- Challenge-erased prover messages always round-trip through their protocol reader. -/
theorem messageCodec_read_write {original : Protocol} (presentation : Presentation original)
    (readers : Readers presentation)
    (messages : Messages PUnit (StandardBcs.compiledCoin Commit.Digest presentation.coin))
    (rest : List E) :
    (messageCodec presentation readers).read
      ((messageCodec presentation readers).write messages ++ rest) = some (messages, rest) :=
  (messageCodec presentation readers).read_write messages rest

/-- Run every checked announcement and tagged grinding read at its actual duplex state. -/
def grindingCheck : {original : Protocol} → (presentation : Presentation original) →
    Readers presentation → (StandardBcs.compile Commit.Digest presentation.coin).tree.ExecutionPath →
    Transcript.State → Bool
  | _, .refine wire _, readers, path, state => grindingCheck wire readers path state
  | _, .done, _, _, _ => true
  | _, @Presentation.sender _ _ _ encode next, readers, path, state =>
      grindingCheck (next path.1) (readers.2 path.1) path.2 (Transcript.replay state (encode path.1))
  | _, @Presentation.reveal _ _ _ _ encode next, readers, path, state =>
      grindingCheck next readers.2 path.2 (Transcript.replay state (encode path.1))
  | _, @Presentation.merkle _ _ _ _ _ next, readers, path, state =>
      grindingCheck next readers.2 path.2 (Transcript.replay state (Transcript.digestEvents path.1))
  | _, @Presentation.announce _ _ _ encode valid next, readers, path, state =>
      @decide (valid path.1) (readers.2.1 path.1) &&
        grindingCheck (next path.1) (readers.2.2 path.1) path.2 (Transcript.replay state (encode path.1))
  | _, .grind bits next, readers, path, state =>
      (Transcript.grindCheck state bits path.1).1 &&
        grindingCheck next readers path.2 (Transcript.grindCheck state bits path.1).2
  | _, @Presentation.challenge _ _ _ _ _ _ _ draw next, readers, path, state =>
      grindingCheck next readers path.2 (draw.run state).2

/-- The executable announcement and grinding checks are exactly compiled grinding acceptance. -/
theorem grindingCheck_iff {original : Protocol} (presentation : Presentation original)
    (readers : Readers presentation)
    (path : (StandardBcs.compile Commit.Digest presentation.coin).tree.ExecutionPath)
    (state : Transcript.State) :
    grindingCheck presentation readers path state = true ↔ presentation.grindingChecks path state := by
  induction presentation generalizing state with
  | refine wire projection ih => exact ih readers path state
  | done => exact iff_of_true rfl trivial
  | sender encode next ih => exact ih path.1 (readers.2 path.1) path.2 _
  | reveal encode next ih => exact ih readers.2 path.2 _
  | merkle layout next ih => exact ih readers.2 path.2 _
  | announce encode valid next ih =>
      let := readers.2.1 path.1
      change (@decide (valid path.1) (readers.2.1 path.1) &&
        grindingCheck (next path.1) (readers.2.2 path.1) path.2 _) = true ↔ _ ∧ _
      rw [Bool.and_eq_true, decide_eq_true_eq, ih]
      rfl
  | grind bits next ih =>
      change ((Transcript.grindCheck state bits path.1).1 &&
        grindingCheck next readers path.2 _) = true ↔ _ ∧ _
      rw [Bool.and_eq_true, ih]
      rfl
  | challenge move shape draw next ih => exact ih readers path.2 _

end LeanVmSecurity.Wire
