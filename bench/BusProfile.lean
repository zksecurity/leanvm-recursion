/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurityTests.ProverBus

/-! Counter-marked replay of the production bus kernels, checked against every Rust transcript byte. -/
@[expose] public section
namespace BusProfile
open LeanVmSecurity LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Prover
open LeanVmSecurity.Protocol LeanVmSecurity.Arithmetization
open LeanVmSecurity.Prover.Bus LeanVmSecurityTests.ProverBus

/-- One selected sub-phase and its acknowledged perf control channel. -/
structure Counter where
  /-- Selected kernel label. -/
  phase : String
  /-- Perf control FIFO. -/
  control : String
  /-- Perf acknowledgment FIFO. -/
  acknowledgment : String
  /-- Total selected-call time. -/
  nanos : IO.Ref Nat
  /-- Number of selected calls. -/
  calls : IO.Ref Nat

/-- Synchronize a hardware-counter boundary. -/
def Counter.mark (counter : Counter) (command : String) : IO Unit := do
  let ctl ← IO.FS.Handle.mk counter.control .write
  let ack ← IO.FS.Handle.mk counter.acknowledgment .read
  ctl.putStr (command ++ "\n")
  ctl.flush
  unless (← ack.getLine).trimAscii.toString == "ack" do
    throw (IO.userError "invalid perf acknowledgment")

/-- Call the production kernel within counter boundaries and retain its eager result. -/
@[noinline] def Counter.run (counter : Counter) (label : String) (kernel : Unit → α) : IO α := do
  if counter.phase != label && !(label.startsWith (counter.phase ++ "-")) then return kernel ()
  counter.mark "enable"
  let start ← IO.monoNanosNow
  let retained ← IO.mkRef (kernel ())
  let finish ← IO.monoNanosNow
  counter.mark "disable"
  counter.nanos.modify (· + (finish - start))
  counter.calls.modify (· + 1)
  retained.get

/-- Replay the native tree/GKR schedule with marks around the production kernels. -/
def profileGkr (depth : Nat) (leaves : Vector (Array Scalar) 3) (writer : Writer) (counter : Counter) :
    IO (GkrResult × Writer) := do
  if leaves.toArray.any (fun values => 2 ^ depth < values.size) then
    throw (IO.userError "leaf prefix exceeds the announced tree depth")
  let mut levels : Vector (Array (Array Scalar)) 3 := Vector.replicate 3 #[]
  for side in List.finRange 3 do
    let mut tree := (Array.replicate (depth + 1) #[]).set! 0 leaves[side]
    for j in [:depth / 2] do
      let values ← counter.run s!"tree-{2 * j + 2}" fun _ => products tree[2 * j]!
      tree := tree.set! (2 * j + 2) values
    if depth % 2 == 1 then
      let children := tree[depth - 1]!
      let value ← counter.run "tree-binary" fun _ => mul (children[0]?.getD one) (children[1]?.getD one)
      tree := tree.set! depth #[value]
    levels := levels.set side tree
  let roots : Vector Scalar 3 := Vector.ofFn fun s => (((levels[s])[depth]!)[0]?).getD one
  unless equal roots[0] roots[1] do throw (IO.userError "unbalanced push/pull product")
  let mut writer := writer.writeAll #[roots[0], roots[2]]
  let mut point := #[]
  let mut values : Vector Scalar 3 := roots
  let mut layer := depth
  for _ in [0:(depth + 1) / 2] do
    let (lambda, sampled) := writer.sample
    writer := sampled
    let roundCount := depth - layer
    if layer % 2 == 1 then
      let tails : Vector (Vector Scalar 2) 3 := Vector.ofFn fun s =>
        let below := (levels[s])[layer - 1]!
        #v[below[0]?.getD one, below[1]?.getD one]
      for tail in tails do writer := writer.writeAll tail.toArray
      let (r, sampled) := writer.sample
      writer := sampled
      values := Vector.ofFn fun s => interpolate (tails[s])[0] (tails[s])[1] r
      point := #[r]
      layer := layer - 1
    else
      let childArrays := Vector.ofFn fun s : Fin 3 =>
        let explicit := (levels[s])[layer - 2]!
        explicit ++ Array.replicate (4 * 2 ^ roundCount - explicit.size) one
      let mut children ← IO.ofExcept (← counter.run "gkr-pack" fun _ => childArrays.mapM ScalarBuffer.ofArray)
      let mut roundPoint := #[]
      for round in [0:roundCount] do
        let equality ← counter.run "gkr-equality" fun _ => equalityTable (point.extract (round + 1) point.size)
        let equality ← IO.ofExcept (← counter.run "gkr-pack" fun _ => ScalarBuffer.ofArray equality)
        let messages ← counter.run "gkr-messages" fun _ => children.map fun tree => roundTailPacked tree equality
        let coeffs := Array.ofFn fun c : Fin 4 =>
          add (messages[0])[c] (mul lambda (add (messages[1])[c] (mul lambda (messages[2])[c])))
        writer := writer.writeAll coeffs
        let (r, sampled) := writer.sample
        writer := sampled
        roundPoint := roundPoint.push r
        let shared ← counter.run "gkr-prepare" fun _ => CompStark.Sumcheck.prepare r
        children ← counter.run "gkr-folds" fun _ => children.map fun tree => tree.foldChildren shared
      for tail in children do writer := writer.writeAll tail.toArray
      let (low, sampled) := writer.sample
      let (high, sampled) := sampled.sample
      writer := sampled
      values := Vector.ofFn fun s =>
        let tail := children[s].toArray
        interpolate (interpolate tail[0]! tail[1]! low) (interpolate tail[2]! tail[3]! low) high
      point := #[low, high] ++ roundPoint
      layer := layer - 2
  return (⟨roots, point, values⟩, writer)

/-- Replay the descending native table schedule with separately counted kernels. -/
def profileTables (prog : Semantics.Program) (input : Input prog) (bus : Result) (writer : Writer) (counter : Counter) :
    IO (TableResult × Writer) := do
  let (xi, sampled) := writer.sample
  let mut writer := sampled
  let forms ← counter.run "xi-batching" fun _ => (tableForms bus xi).map Grouped.ofForm
  let pows := powers xi (constraintCountExec + 3)
  let sigmas : Vector Scalar 6 := Vector.ofFn fun t =>
    (List.finRange 3).foldl (fun acc side =>
      add acc (mul pows[constraintCountExec + side.val]! (bus.sigmas[side])[t])) zero
  let mut claim := sum sigmas.toArray
  let mut waitingWeight := one
  let n := (List.ofFn input.layout.height).foldl max 0
  let mut states : Vector (Option PackedColumns) 6 := Vector.replicate 6 none
  let mut weights : Vector Scalar 6 := Vector.replicate 6 one
  let mut point := Array.replicate n zero
  for j in [:n] do
    let m := n - 1 - j
    let equality ← counter.run "table-equality" fun _ => equalityTable (bus.gkr.point.extract 0 m)
    let equality ← IO.ofExcept (← counter.run "table-pack" fun _ => ScalarBuffer.ofArray equality)
    let z := bus.gkr.point[m]!
    let atOne := equal z zero
    let waiting := mul waitingWeight ((List.finRange 6).foldl (fun acc t =>
      if input.layout.height t ≤ m then add acc sigmas[t] else acc) zero)
    let mut p := #v[zero, zero]
    for t in List.finRange 6 do
      if m < input.layout.height t then
        let rows ← match states[t] with
          | some rows => pure rows
          | none => do
            let rows ← counter.run "table-join" fun _ => (forms[t]).join input.rows[t]
            IO.ofExcept (← counter.run "table-pack" fun _ => PackedColumns.ofRows (forms[t]).width rows)
        states := states.set t (some rows)
        let coefficients ← counter.run s!"table-summands-{m}" fun _ => rows.endpointRound (forms[t]).groups.size.toUSize equality atOne
        p := Vector.ofFn fun c => add p[c] (mul weights[t] coefficients[c])
    let coeffs := endpointCubic z claim waiting p[0] p[1]
    writer := writer.writeAll coeffs.toArray
    let (r, sampled) := writer.sample
    writer := sampled
    point := point.set! m r
    claim := evaluateCubic claim coeffs r
    waitingWeight := mul waitingWeight r
    let shared ← counter.run "table-prepare" fun _ => CompStark.Sumcheck.prepare r
    for t in List.finRange 6 do
      if m < input.layout.height t then
        weights := weights.set t (mul weights[t] (add (add one bus.gkr.point[m]!) r))
        let some rows := states[t] | throw (IO.userError "active table is missing its packed columns")
        let folded ← counter.run "table-folds" fun _ => rows.bindHigh shared
        states := states.set t (some folded)
      else weights := weights.set t (mul weights[t] r)
  let preparedPoint ← counter.run "table-opening-prepare" fun _ => point.map CompStark.Sumcheck.prepare
  let values ← IO.ofExcept (← counter.run "table-openings" fun _ =>
    (Vector.ofFn fun t =>
      (Array.ofFn fun c : Fin (tableValueWidth t) =>
        columnOpening input.rows[t] (tableValueColumn t c)
          (preparedPoint.extract 0 (input.layout.height t))).mapM id).mapM id)
  for table in values do writer := writer.writeAll table
  return (⟨point, values, xi⟩, writer)

/-- Profile source compilation, fingerprint row evaluation and leaf assembly separately. -/
def profileLeaves (prog : Program) (input : Input prog) (weights : Array Scalar) (beta : Scalar)
    (side : Fin 3) (counter : Counter) : IO (Array Scalar) := do
  let mut leaves := #[]
  for source in sortedSources input.layout prog side do
    let form ← counter.run "fingerprint-setup" fun _ =>
      let sparse := match source with
        | .table _ _ | .count _ _ => normalize (sourceForm weights beta source)
        | _ => fingerprintForm weights beta (boundaryTuple prog input source 0).size
      sparse.map (prepareBaseTerm (2 ^ source.height input.layout prog))
    let block ← counter.run "fingerprinting" fun _ =>
      Array.ofFn fun i : Fin (2 ^ source.height input.layout prog) =>
        match source with
        | .table t _ | .count t _ =>
          if i.val < input.layout.executed t then evalPreparedBase form (fun c => ((input.rows[t])[i.val]!)[c]!)
          else one
        | _ =>
          let tuple := boundaryTuple prog input source i.val
          evalPreparedBase form (fun c => tuple[c]!)
    leaves ← counter.run "leaf-build" fun _ => leaves ++ block
  return leaves

/-- Execute the same typed bytecode and validate every profiled transcript after counting. -/
def main (args : List String) : IO Unit := do
  let [name, phase, control, acknowledgment] := args
    | throw (IO.userError "expected FIXTURE PHASE CONTROL_FIFO ACK_FIFO")
  let counter : Counter := ⟨phase, control, acknowledgment, ← IO.mkRef 0, ← IO.mkRef 0⟩
  let witness := if name == "fibonacci-50000" then s!".lake/witness-workloads/{name}"
    else s!"tests/fixtures/witness/{name}"
  let directory := if name == "fibonacci-50000" then s!".lake/bus-workloads/{name}"
    else s!"tests/fixtures/bus/{name}"
  let bytecode ← IO.FS.readBinFile s!"{witness}/bytecode.bin"
  let some prog := Commit.decodeProgram bytecode | throw (IO.userError "invalid bytecode")
  let publicInput ← fixtureInput witness
  let code ← fixtureExecutable witness prog
  let machine ← IO.ofExcept ((Fast.Native.execute code publicInput 16 (2 ^ 32)).mapError (fun e => s!"{repr e}"))
  let input := inputOfMachine prog 16 machine
  let initial := Transcript.seed bytecode (Vector.ofFn fun i : Fin 32 =>
    (Commit.wordBytes (publicInput.lanes ⟨i.val / 8, by omega⟩))[i.val % 8]!)
  let prelude ← readScalars s!"{directory}/prefix.bin"
  let writer := (Writer.mk initial #[] #[]).writeAll prelude
  let mut current := writer
  let mut alpha := #[]
  for _ in [:4] do
    let (r, next) := current.sample
    alpha := alpha.push r
    current := next
  let (beta, sampled) := current.sample
  let weights := equalityTable alpha
  let mut leaves : Vector (Array Scalar) 3 := Vector.replicate 3 #[]
  for side in List.finRange 3 do
    let values ← profileLeaves prog input
      (if side.val == 2 then #[one] ++ Array.replicate 15 zero else weights)
      (if side.val == 2 then zero else beta) side counter
    compareScalars s!"{directory}/leaves-{side.val}.bin" values
    leaves := leaves.set side values
  let depth := Nat.clog 2 (leaves.toArray.foldl (fun n row => max n row.size) 1)
  let (gkr, gkrWriter) ← profileGkr depth leaves sampled counter
  compareScalars s!"{directory}/gkr-stream.bin" (gkrWriter.stream.extract prelude.size gkrWriter.stream.size)
  compareScalars s!"{directory}/bus-point.bin" gkr.point
  let (bus, next) ← IO.ofExcept (prove prog input writer)
  let (tables, finalWriter) ← profileTables prog input bus next counter
  compareScalars s!"{directory}/stream.bin" (finalWriter.stream.extract prelude.size finalWriter.stream.size)
  compareScalars s!"{directory}/challenges.bin" finalWriter.challenges
  compareScalars s!"{directory}/table-values.bin" (tables.values.toArray.flatMap id)
  IO.println s!"phase={phase} calls={← counter.calls.get} ns={← counter.nanos.get}"
end BusProfile

/-- Native profiling executable entrypoint. -/
def main := BusProfile.main
