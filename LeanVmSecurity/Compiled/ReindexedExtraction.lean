/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.Soundness
public import LeanVmSecurity.Pcs.ReindexedExtraction

/-! Exact initial selection with one shared physical-coordinate candidate image. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
@[expose] public section
namespace LeanVmSecurity.Compiled
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp
open LeanVmSecurity.Field

/-- Check physical opening weights after reindexing the candidate once. -/
@[noinline, nospecialize] def extractMessagesReindexedWith {Result : Type}
    {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : Nat}
    (params : Compose.Parameters prog input M p)
    (stack : Compose.StackLayout prog params.layout M p) (perm : Fin M ≃ Fin M)
    (proofPath : (StandardBcs.compile Commit.Digest (coin params)).tree.ExecutionPath)
    (msgs : StandardBcs.ExtractedMessages (coin params) proofPath)
    (finish : Whir.Table K M → Result) : Result :=
  let path := (presentation params).originalPath (StandardBcs.extractedPath (coin params) proofPath msgs)
  let parts := Compose.executionParts params path
  let out := (Compose.outerMaps params.stack input).output parts.1
  Pcs.selectInitialReindexedWith (algebraMap K E) params.schedule params.decoder perm path.1
    (out.claims stack input) finish

/-- A common weight permutation can be moved into the shared candidate without changing extraction. -/
theorem extractMessagesReindexedWith_eq {Result : Type}
    {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : Nat}
    (params : Compose.Parameters prog input M p)
    (stack : Compose.StackLayout prog params.layout M p) (perm : Fin M ≃ Fin M)
    (same : params.stack = stack.permute perm)
    (proofPath : (StandardBcs.compile Commit.Digest (coin params)).tree.ExecutionPath)
    (msgs : StandardBcs.ExtractedMessages (coin params) proofPath)
    (finish : Whir.Table K M → Result) :
    extractMessagesReindexedWith params stack perm proofPath msgs finish =
      extractMessagesWith params proofPath msgs finish := by
  simp only [extractMessagesReindexedWith, extractMessagesWith, extractOriginalWith_code,
    extractOriginalPrepared, Pcs.selectInitialReindexedWith_eq, Pcs.selectInitialPreparedWith_eq]
  rw [← Compose.OuterOutput.claims_permute, ← same]
end LeanVmSecurity.Compiled
