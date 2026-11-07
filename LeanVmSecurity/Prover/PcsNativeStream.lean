/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.PcsNativeBlocks

/-! Exact scalar transport of the actual native fold blocks. -/
set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
@[expose] public section
namespace LeanVmSecurity.Prover.PcsNative
open LeanVmSecurity.Field BF64 Bus Interaction Interaction.Oracle

/-- Interpret every physical scalar already transmitted by the continuing native writer. -/
def fieldStream (writer : Keccak.Writer) : List E := writer.stream.toList.map WordExt3.toField

/-- The production pair representing a compressed quadratic. -/
def quadraticScalars (message : Whir.Quadratic E) : List E := [message.1, message.2 0]

/-- A continuing native writer is determined by its state, authored stream and complete coin history. -/
theorem writer_ext (a b : Keccak.Writer) (state : a.state = b.state)
    (stream : a.stream = b.stream) (challenges : a.challenges = b.challenges) : a = b := by
  cases a
  cases b
  cases state
  cases stream
  cases challenges
  rfl

/-- Scalar messages authored by a complete typed scalar-round path, excluding its continuation. -/
def pathScalars (rest : Protocol) : (count : Nat) → (Whir.scalarRounds E count rest).tree.ExecutionPath → List E
  | 0, _ => []
  | count+1, path => quadraticScalars path.1 ++ pathScalars rest count path.2.2

/-- Empty round paths author no scalar messages. -/
theorem pathScalars_zero (rest : Protocol) (path : rest.tree.ExecutionPath) :
    pathScalars rest 0 path = [] := rfl

/-- A typed scalar round authors exactly its compressed pair before the suffix. -/
theorem pathScalars_succ (rest : Protocol) (count : Nat)
    (path : (Whir.scalarRounds E (count+1) rest).tree.ExecutionPath) :
    pathScalars rest (count+1) path = quadraticScalars path.1 ++ pathScalars rest count path.2.2 := rfl

/-- Native quadratic buffers are exactly the two scalar fields in their protocol interpretation. -/
theorem round_scalars (table weight : Array Scalar) (width : Nat) :
    (round table weight width).toList.map WordExt3.toField = quadraticScalars (quadratic table weight width) := rfl

/-- Sampling preserves the authored scalar stream. -/
theorem fieldStream_sample (writer : Keccak.Writer) : fieldStream writer.sample.2 = fieldStream writer := rfl

/-- One native write appends exactly the interpreted physical scalar. -/
theorem fieldStream_write (writer : Keccak.Writer) (value : Scalar) :
    fieldStream (writer.write value) = fieldStream writer ++ [value.toField] := by
  simp only [fieldStream, Keccak.Writer.write, Array.toList_push, List.map_append, List.map_singleton]

/-- Complete native buffer writes preserve every scalar and its order. -/
theorem fieldStream_writeAll (writer : Keccak.Writer) (values : Array Scalar) :
    fieldStream (writer.writeAll values) = fieldStream writer ++ values.toList.map WordExt3.toField := by
  have loop (items : List Scalar) (writer : Keccak.Writer) :
      fieldStream (items.foldl Keccak.Writer.write writer) =
        fieldStream writer ++ items.map WordExt3.toField := by
    induction items generalizing writer with
    | nil => simp only [List.foldl_nil, List.map_nil, List.append_nil]
    | cons value items ih =>
      rw [List.foldl_cons, ih, fieldStream_write, List.append_assoc]
      rfl
  rw [Keccak.Writer.writeAll, ← Array.foldl_toList]
  exact loop values.toList writer

/-- Empty native vector draws preserve the complete continuing writer. -/
theorem sampleMany_zero (writer : Keccak.Writer) : writer.sampleMany 0 = (#[], writer) := by
  simp only [Keccak.Writer.sampleMany, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.forIn_pure_yield_eq_foldl,
    pure_bind, Id.run_pure, ← List.range_eq_range', List.range_zero, List.foldl_nil]

/-- A native vector draw appends one independently squeezed scalar after its complete prefix. -/
theorem sampleMany_succ (writer : Keccak.Writer) (count : Nat) :
    writer.sampleMany (count+1) =
      let draws := writer.sampleMany count
      let next := draws.2.sample
      (draws.1.push next.1, next.2) := by
  simp only [Keccak.Writer.sampleMany, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.forIn_pure_yield_eq_foldl,
    pure_bind, Id.run_pure, ← List.range_eq_range', List.range_succ,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The actual vector sampler returns exactly the requested number of independent coins. -/
theorem sampleMany_size (writer : Keccak.Writer) (count : Nat) :
    (writer.sampleMany count).1.size = count := by
  induction count with
  | zero => rw [sampleMany_zero]; rfl
  | succ count ih => simp only [sampleMany_succ, Array.size_push, ih]

/-- Native vector draws preserve every authored scalar in the continuing writer. -/
theorem fieldStream_sampleMany (writer : Keccak.Writer) (count : Nat) :
    fieldStream (writer.sampleMany count).2 = fieldStream writer := by
  induction count with
  | zero => rw [sampleMany_zero]
  | succ count ih => simp only [sampleMany_succ, fieldStream_sample, ih]

/-- Consecutive vector draws preserve the exact scalar order and continuing duplex state. -/
theorem sampleMany_add (writer : Keccak.Writer) (count suffix : Nat) :
    writer.sampleMany (count+suffix) =
      let first := writer.sampleMany count
      let last := first.2.sampleMany suffix
      (first.1 ++ last.1, last.2) := by
  induction suffix with
  | zero => simp only [Nat.add_zero, sampleMany_zero, Array.append_empty]
  | succ suffix ih =>
    rw [Nat.add_succ, sampleMany_succ, ih]
    dsimp only
    rw [sampleMany_succ]
    simp only [Array.append_push]

/-- A nonempty vector draw squeezes its first coin before every coin in the suffix. -/
theorem sampleMany_first (writer : Keccak.Writer) (count : Nat) :
    writer.sampleMany (count+1) =
      let next := writer.sample
      let last := next.2.sampleMany count
      (#[next.1] ++ last.1, last.2) := by
  rw [Nat.add_comm count 1, sampleMany_add, sampleMany_succ, sampleMany_zero]
  rfl

/-- One actual fold appends the complete next message or its final boundary continuation. -/
theorem nextFold_stream (width : Nat) (boundary : Array Scalar → Array Scalar → Array Scalar)
    (remaining : Nat) (state : FoldState) :
    let successor := nextFold width boundary remaining state
    fieldStream successor.writer = fieldStream state.writer ++
      (if remaining = 0 then boundary successor.table successor.weight
        else round successor.table successor.weight width).toList.map WordExt3.toField := by
  simp only [nextFold, fieldStream_writeAll, fieldStream_sample]

/-- Every actual nonempty block authors exactly its typed path and final boundary scalars. -/
theorem advance_serializes (rest : Protocol) (width : Nat)
    (boundary : Array Scalar → Array Scalar → Array Scalar) (count : Nat)
    (first : Whir.Quadratic E) (state : FoldState) (next : FoldState → rest.tree.ExecutionPath)
    (sent : List E) (start : fieldStream state.writer = sent ++ quadraticScalars first) :
    let final := advance width boundary (count+1) state
    fieldStream final.writer =
      sent ++ pathScalars rest (count+1) (advancePath rest width boundary (count+1) first state next) ++
        (boundary final.table final.weight).toList.map WordExt3.toField := by
  dsimp only
  induction count generalizing first state sent with
  | zero =>
    rw [advance_succ, advance_zero, nextFold_stream, start]
    simp only [advancePath_succ, pathScalars_succ, pathScalars_zero,
      List.append_nil, List.append_assoc, ↓reduceIte]
  | succ count ih =>
    let successor := nextFold width boundary (count+1) state
    have written : fieldStream successor.writer = (sent ++ quadraticScalars first) ++
        quadraticScalars (quadratic successor.table successor.weight width) := by
      have step := nextFold_stream width boundary (count+1) state
      simpa only [Nat.add_one_ne_zero, ↓reduceIte, round_scalars, start] using step
    have result := ih (quadratic successor.table successor.weight width) successor
      (sent ++ quadraticScalars first) written
    rw [advance_succ]
    simpa only [advancePath_succ, pathScalars_succ, List.append_assoc] using result

/-- The initial production lane block is exactly the honest six-round strategy at its native coins. -/
theorem lanePath_honest (rest : Protocol) (vars : Nat) (stack : ByteArray)
    (weight : Array Scalar) (writer : Keccak.Writer) (next : FoldState → rest.tree.ExecutionPath) :
    let state := laneState (6+vars) stack weight writer
    advancePath rest (2^vars) (fun t w => round t w 1) 6
        (quadratic state.table state.weight (2^vars)) state next =
      CompStark.Pcs.honestRounds rest 6 (blockedTable 6 vars state.weight)
        (blockedTable 6 vars state.table) (advanceCoins (2^vars) (fun t w => round t w 1) 6 state)
        (fun _ _ => next (advance (2^vars) (fun t w => round t w 1) 6 state)) := by
  dsimp only
  have size : (laneState (6+vars) stack weight writer).table.size = 2^(6+vars) := by
    simp only [laneState, Array.size_ofFn]
  rw [blocked_round 5 vars _ _ size]
  exact advancePath_honest rest vars 6 _ _ size next

/-- Both arrays returned by the production lane entry point are their honest six-coordinate restrictions. -/
theorem laneRounds_tables (vars : Nat) (stack : ByteArray) (weight : Array Scalar)
    (writer : Keccak.Writer) :
    let state := laneState (6+vars) stack weight writer
    let result := laneRounds (6+vars) stack weight writer
    arrayTable vars result.1 =
        Whir.restrict (blockedTable 6 vars state.table) (advanceCoins (2^vars) (fun t w => round t w 1) 6 state) ∧
      arrayTable vars result.2.1 =
        Whir.restrict (blockedTable 6 vars state.weight) (advanceCoins (2^vars) (fun t w => round t w 1) 6 state) := by
  dsimp only
  have size : (laneState (6+vars) stack weight writer).table.size = 2^(6+vars) := by
    simp only [laneState, Array.size_ofFn]
  simpa only [laneRounds, Nat.add_sub_cancel_left, blockedTable_zero] using
    advance_tables vars 6 (fun t w => round t w 1) (laneState (6+vars) stack weight writer) size

/-- The actual lane entry point authors its honest path followed by the exact adjacent residual introduction. -/
theorem laneRounds_serializes (rest : Protocol) (vars : Nat) (stack : ByteArray)
    (weight : Array Scalar) (writer : Keccak.Writer) (next : FoldState → rest.tree.ExecutionPath) :
    let state := laneState (6+vars) stack weight writer
    let result := laneRounds (6+vars) stack weight writer
    fieldStream result.2.2 = fieldStream writer ++
      pathScalars rest 6 (CompStark.Pcs.honestRounds rest 6 (blockedTable 6 vars state.weight)
        (blockedTable 6 vars state.table) (advanceCoins (2^vars) (fun t w => round t w 1) 6 state)
        (fun _ _ => next (advance (2^vars) (fun t w => round t w 1) 6 state))) ++
      quadraticScalars (quadratic result.1 result.2.1 1) := by
  dsimp only
  let state := laneState (6+vars) stack weight writer
  have start : fieldStream state.writer = fieldStream writer ++
      quadraticScalars (quadratic state.table state.weight (2^vars)) := by
    simp only [state, laneState, Nat.add_sub_cancel_left, fieldStream_writeAll, round_scalars]
  have result := advance_serializes rest (2^vars) (fun t w => round t w 1) 5
    (quadratic state.table state.weight (2^vars)) state next (fieldStream writer) start
  rw [lanePath_honest rest vars stack weight writer next] at result
  simpa only [laneRounds, Nat.add_sub_cancel_left, round_scalars] using result

end LeanVmSecurity.Prover.PcsNative
