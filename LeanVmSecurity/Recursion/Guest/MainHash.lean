/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.StatementHash
public import LeanVmSecurity.Recursion.Guest.CarriedWords

/-! The actual final source invocation binds the VM input to its complete ordered statement bytes. -/

set_option autoImplicit false
set_option maxRecDepth 8192
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.MainHash
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- A scalar ABI parameter retains the identical actual and formal field value. -/
private theorem scalar_transfer (read : K → Option E) (actual formal : Value)
    (checked : Transfer read .scalar actual formal) :
    ∃ value, actual = .scalar value ∧ formal = .scalar value := by
  cases actual <;> cases formal <;> try contradiction
  rename_i a b
  exact ⟨a, rfl, congrArg Value.scalar checked.symm⟩

/-- The two actual scalar ABI results retain both returned digest cells. -/
private theorem transfer_results (read : K → Option E) (a b : E) (result : List Value)
    (width : result.length = 2)
    (checked : List.Forall₂ (fun shape values => Transfer read shape values.1 values.2)
      [.scalar, .scalar] ([.scalar a, .scalar b].zip result)) :
    result = [.scalar a, .scalar b] := by
  obtain ⟨first, second, rfl⟩ := List.length_eq_two.mp width
  cases checked with
  | cons first tail =>
    cases tail with
    | cons second _ =>
      obtain ⟨x, left, right⟩ := scalar_transfer read _ _ first
      obtain ⟨y, left', right'⟩ := scalar_transfer read _ _ second
      have same : a = x := Value.scalar.inj left
      have same' : b = y := Value.scalar.inj left'
      subst x
      subst y
      dsimp only at right right'
      rw [right, right']

/-- Actual argument transfers supply every header value and deferred pointer without definedness premises. -/
theorem invocation (read : K → Option E) (caller : Env)
    (headerExpr : Fin 8 → Expr) (deferredExpr : Expr) (result : List Value)
    (checked : Invoke Pinned.source read caller "statement_digest"
      (List.ofFn headerExpr ++ [deferredExpr]) result) :
    ∃ header : Fin 8 → E, ∃ deferred base, ∃ pairs : Fin 12 → E × E, ∃ headerBytes : ByteArray,
      (∀ i, Eval Pinned.source read caller (headerExpr i) (.scalar (header i))) ∧
      Eval Pinned.source read caller deferredExpr (.scalar deferred) ∧
      (∀ p, StatementPacking.PairAt read base deferred p.val (pairs p).1 (pairs p).2) ∧
      ((List.ofFn header).foldlM (fun bytes cell => do return bytes ++ (← cellBytes cell))
        ByteArray.empty : Except String ByteArray) = .ok headerBytes ∧
      result = (Commit.digestScalars (Commit.hash (headerBytes ++
        Commit.leafBytes (Commit.extensionLeaf (StatementPacking.inputWords (List.ofFn pairs)))))).map Value.scalar := by
  have expected : Pinned.source.function "statement_digest" = some Pinned.function97 := rfl
  cases checked with
  | fallthrough found returns _ _ _ =>
    cases Option.some.inj (found.symm.trans expected)
    cases returns
  | body found params specialized source transfers _ resultWidth =>
    cases Option.some.inj (found.symm.trans expected)
    change some Pinned.function97.body = some _ at specialized
    rw [← Option.some.inj specialized] at source
    cases params with
    | runtime evaluated0 transfer rest =>
      obtain ⟨x0, rfl, rfl⟩ := scalar_transfer read _ _ transfer
      cases rest with
      | runtime evaluated1 transfer rest =>
        obtain ⟨x1, rfl, rfl⟩ := scalar_transfer read _ _ transfer
        cases rest with
        | runtime evaluated2 transfer rest =>
          obtain ⟨x2, rfl, rfl⟩ := scalar_transfer read _ _ transfer
          cases rest with
          | runtime evaluated3 transfer rest =>
            obtain ⟨x3, rfl, rfl⟩ := scalar_transfer read _ _ transfer
            cases rest with
            | runtime evaluated4 transfer rest =>
              obtain ⟨x4, rfl, rfl⟩ := scalar_transfer read _ _ transfer
              cases rest with
              | runtime evaluated5 transfer rest =>
                obtain ⟨x5, rfl, rfl⟩ := scalar_transfer read _ _ transfer
                cases rest with
                | runtime evaluated6 transfer rest =>
                  obtain ⟨x6, rfl, rfl⟩ := scalar_transfer read _ _ transfer
                  cases rest with
                  | runtime evaluated7 transfer rest =>
                    obtain ⟨x7, rfl, rfl⟩ := scalar_transfer read _ _ transfer
                    cases rest with
                    | runtime evaluated8 transfer rest =>
                      obtain ⟨x8, rfl, rfl⟩ := scalar_transfer read _ _ transfer
                      cases rest
                      let header : Fin 8 → E := ![x0,x1,x2,x3,x4,x5,x6,x7]
                      obtain ⟨base, pairs, headerBytes, actual, encoded, outcome⟩ :=
                        StatementHash.body_hash read _ header x8 _ (by intro i; fin_cases i <;> rfl) (by rfl) source
                      have same := Outcome.returned.inj outcome
                      rw [same] at transfers
                      refine ⟨header, x8, base, pairs, headerBytes, ?_, evaluated8, actual, encoded, ?_⟩
                      · intro i
                        fin_cases i <;> assumption
                      · exact transfer_results read _ _ result resultWidth transfers

/-- Both scalar digest cells determine the complete four-word public input. -/
theorem input_of_digest (input : PublicInput) (digest : Commit.Digest)
    (checked : [.scalar input.word0, .scalar input.word1] =
      (Commit.digestScalars digest).map Value.scalar) : input = digestInput digest := by
  change [Value.scalar input.word0, Value.scalar input.word1] =
    [Value.scalar (digestInput digest).word0, Value.scalar (digestInput digest).word1] at checked
  have first := Value.scalar.inj (List.cons.inj checked).1
  have second := Value.scalar.inj (List.cons.inj (List.cons.inj checked).2).1
  exact PublicInput.words_injective (Prod.ext first second)

/-- Checked main supplies the exact bytes hashed into both actual public-input cells. -/
theorem of_bound (read : K → Option E) (input : PublicInput) (map : FrameMap)
    (bound : ProgramValidation.BoundMain Pinned.source read input map) :
    ∃ final caller, ∃ header : Fin 8 → E, ∃ deferred base, ∃ pairs : Fin 12 → E × E,
    ∃ headerBytes : ByteArray,
      map.Represents final read 1 ∧
      (∀ name, name ≠ "pub_ptr" → name ≠ "own_1" → name ≠ "own_0" →
        lookup caller name = lookup final name) ∧
      (∀ i, Eval Pinned.source read caller (DeferredAdvice.header i) (.scalar (header i))) ∧
      Eval Pinned.source read caller (.var "defer_stmt") (.scalar deferred) ∧
      (∀ p, StatementPacking.PairAt read base deferred p.val (pairs p).1 (pairs p).2) ∧
      ((List.ofFn header).foldlM (fun bytes cell => do return bytes ++ (← cellBytes cell))
        ByteArray.empty : Except String ByteArray) = .ok headerBytes ∧
      input = digestInput (Commit.hash (headerBytes ++
        Commit.leafBytes (Commit.extensionLeaf (StatementPacking.inputWords (List.ofFn pairs))))) := by
  obtain ⟨final, caller, represented, invoked, preserved⟩ := MainOutput.of_bound read input map bound
  have arguments : (.var "seed_0" :: .var "seed_1" :: List.ofFn MainStatement.digestOther) =
      List.ofFn DeferredAdvice.header ++ [.var "defer_stmt"] := rfl
  rw [arguments] at invoked
  obtain ⟨header, deferred, base, pairs, headerBytes, evaluated, pointer, actual, encoded, result⟩ :=
    invocation read caller DeferredAdvice.header (.var "defer_stmt") _ invoked
  exact ⟨final, caller, header, deferred, base, pairs, headerBytes,
    represented, preserved, evaluated, pointer, actual, encoded, input_of_digest input _ result⟩

/-- The same actual packing witness supplies carried decoding and the exact payload hashed by main. -/
theorem carried_hash (setup : Setup) (dimension : setup.variables = 23)
    {κ : Nat} (image : MemImage κ) (small : κ < 64) (input : PublicInput) (map : FrameMap)
    (bound : ProgramValidation.BoundMain Pinned.source image.read input map) :
    ∃ final caller, ∃ header : Fin 8 → E, ∃ deferred, ∃ claim : Claim setup,
    ∃ headerBytes : ByteArray,
      map.Represents final image.read 1 ∧
      (∀ name, name ≠ "pub_ptr" → name ≠ "own_1" → name ≠ "own_0" →
        lookup caller name = lookup final name) ∧
      (∀ i, Eval Pinned.source image.read caller (DeferredAdvice.header i) (.scalar (header i))) ∧
      Eval Pinned.source image.read caller (.var "defer_stmt") (.scalar deferred) ∧
      readClaimAt setup (Memory.mk (imageBytes image) κ) deferred = .ok claim ∧
      ((List.ofFn header).foldlM (fun bytes cell => do return bytes ++ (← cellBytes cell))
        ByteArray.empty : Except String ByteArray) = .ok headerBytes ∧
      input = digestInput (Commit.hash (headerBytes ++ Commit.leafBytes (Commit.extensionLeaf claim.paddedWords))) := by
  obtain ⟨final, caller, header, deferred, base, pairs, headerBytes,
      represented, preserved, evaluated, pointer, actual, encoded, result⟩ :=
    of_bound image.read input map bound
  obtain ⟨claim, parsed, words⟩ := CarriedWords.pairs_claim setup dimension image small base deferred pairs actual
  rw [← words] at result
  exact ⟨final, caller, header, deferred, claim, headerBytes,
    represented, preserved, evaluated, pointer, parsed, encoded, result⟩

/-- The deployed deferred-pointer cell selects the identical carried claim whose bytes main hashes. -/
theorem of_valid_bound (setup : Setup) (dimension : setup.variables = 23) (prog : Program)
    (input : PublicInput) (trace : Trace prog) (valid : ValidExecution prog input trace) (map : FrameMap)
    (located : map.lookup "defer_stmt" = some ⟨none, .scalar GuestLayout.deferredOffset⟩)
    (bound : ProgramValidation.BoundMain Pinned.source trace.image.read input map) :
    ∃ final caller, ∃ header : Fin 8 → E, ∃ deferred, ∃ claim : Claim setup,
    ∃ headerBytes : ByteArray,
      map.Represents final trace.image.read 1 ∧
      (∀ name, name ≠ "pub_ptr" → name ≠ "own_1" → name ≠ "own_0" →
        lookup caller name = lookup final name) ∧
      (∀ i, Eval Pinned.source trace.image.read caller (DeferredAdvice.header i) (.scalar (header i))) ∧
      trace.image.read (gpow GuestLayout.deferredOffset) = some deferred ∧
      (Memory.mk (imageBytes trace.image) trace.κ).cell GuestLayout.deferredOffset = .ok deferred ∧
      readClaimAt setup (Memory.mk (imageBytes trace.image) trace.κ) deferred = .ok claim ∧
      ((List.ofFn header).foldlM (fun bytes cell => do return bytes ++ (← cellBytes cell))
        ByteArray.empty : Except String ByteArray) = .ok headerBytes ∧
      input = digestInput (Commit.hash (headerBytes ++ Commit.leafBytes (Commit.extensionLeaf claim.paddedWords))) := by
  have small : trace.κ < 64 := lt_of_le_of_lt valid.1.2.1 (by decide)
  obtain ⟨deferred, claim, readPointer, cell, decoded⟩ :=
    DeferredAdvice.of_valid_bound setup dimension prog input trace valid map located bound
  obtain ⟨final, caller, header, actualPointer, actualClaim, headerBytes,
      represented, preserved, evaluated, pointer, parsed, encoded, result⟩ :=
    carried_hash setup dimension trace.image small input map bound
  have finalPointer : lookup final "defer_stmt" = some ⟨.scalar deferred, none⟩ := by
    rw [represented "defer_stmt", located]
    simp only [Option.map_some, Compiler.FrameBinding.total, Compiler.Location.eval,
      one_mul, readPointer, Option.map_some, Option.getD_some]
  have callerPointer : lookup caller "defer_stmt" = some ⟨.scalar deferred, none⟩ :=
    (preserved "defer_stmt" (by decide) (by decide) (by decide)).trans finalPointer
  have same := Value.scalar.inj (variable_value Pinned.source trace.image.read caller
    "defer_stmt" _ _ callerPointer pointer)
  subst actualPointer
  have claimSame := Except.ok.inj (parsed.symm.trans decoded)
  subst actualClaim
  exact ⟨final, caller, header, deferred, claim, headerBytes,
    represented, preserved, evaluated, readPointer, cell, decoded, encoded, result⟩

end LeanVmSecurity.Recursion.GuestReader.MainHash
