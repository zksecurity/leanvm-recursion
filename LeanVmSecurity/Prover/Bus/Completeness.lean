/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.BusTranscriptRefinement
public import LeanVmSecurity.Prover.Bus.TableTranscriptRefinement
public import LeanVmSecurity.Prover.Bus.Totality
/-! Native execution and complete accepting retained bus and table transcript paths. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Arithmetization
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- Successful capped execution and both native proving calls refine one honest bus/table transcript on the committed logical witness. -/
theorem execute_bus_table_refines (code : Prover.Executable) (publicInput : Semantics.PublicInput)
    (memoryLog fuel : Nat) (fits : 24 * 2 ^ memoryLog < USize.size)
    (machine : Prover.Fast.Native.Machine (2 ^ memoryLog))
    (executed : Prover.Fast.Native.execute code publicInput memoryLog fuel = .ok machine)
    (heights : ∀ op, (((machine.view memoryLog).witness code.program).rows op).length ≤ 2 ^ Semantics.maxLogRows)
    (busWriter busFinalWriter : Writer) (bus : Result)
    (busSuccess : prove code.program (inputOfMachine code.program memoryLog machine) busWriter = .ok (bus, busFinalWriter))
    (finalWriter : Writer) (result : TableResult)
    (success : proveTables code.program (inputOfMachine code.program memoryLog machine) bus busFinalWriter = .ok (result, finalWriter)) :
    let input := inputOfMachine code.program memoryLog machine
    let w := (machine.view memoryLog).witness code.program
    let output := retainedBusOutput code.program input w busWriter bus
    ∃ boundaryWriter collection, ∃ path : (Protocol.TableSumcheck.protocol input.layout).tree.ExecutionPath,
      (bus.gkr, boundaryWriter) = honestProveGkr (input.layout.busDepth code.program)
        (Protocol.Bus.leaves input.layout
          (fun k => (fingerprintAlpha busWriter).1.toArray[k.val]!.toField)
          (fingerprintAlpha busWriter).2.sample.1.toField (Prover.logicalStack w))
        (fingerprintAlpha busWriter).2.sample.2 ∧
      logicalCollectSources code.program input (Prover.logicalStack w) (input.layout.busDepth code.program)
        bus.gkr.point (equalityTable (fingerprintAlpha busWriter).1.toArray)
        (fingerprintAlpha busWriter).2.sample.1 boundaryWriter = .ok collection ∧
      busFinalWriter = collection.writer ∧
      Protocol.Bus.Terminal input.layout output (Prover.logicalStack w) ∧
      path.1 = busFinalWriter.sample.1.toField ∧
      TablePathFollows input.layout.maxHeight busFinalWriter.sample.2 path.2 finalWriter ∧
      Protocol.TableSumcheck.outputClaim code.program input.layout output path = some
        ⟨output, Protocol.TableSumcheck.finalClaims input.layout
          (result.point.toList.map BF64.WordExt3.toField)
          (fun t c => (result.values[t][c.val]!).toField), true⟩ ∧
      Protocol.TableSumcheck.Terminal input.layout
        ⟨output, Protocol.TableSumcheck.finalClaims input.layout
          (result.point.toList.map BF64.WordExt3.toField)
          (fun t c => (result.values[t][c.val]!).toField), true⟩ (Prover.logicalStack w) := by
  dsimp only
  obtain ⟨refines, satisfied, _⟩ := execute_input_complete code publicInput memoryLog fuel fits machine executed heights
  obtain ⟨boundaryWriter, collection, gkr, boundary, writer⟩ := prove_bus_transcript code.program _ _
    refines satisfied.caps.memory_shape busWriter bus busFinalWriter busSuccess
  obtain ⟨path, xi, follows, parsed, terminal⟩ := execute_bus_table_protocol_path code publicInput memoryLog fuel
    fits machine executed heights busWriter busFinalWriter bus busSuccess finalWriter result success
  exact ⟨boundaryWriter, collection, path, gkr, boundary, writer,
    prove_retained_bus_terminal code.program _ _ refines satisfied.caps satisfied.constraints
      busWriter busFinalWriter bus busSuccess, xi, follows, parsed, terminal⟩

/-- Successful capped execution and native bus/table proving produce complete accepting paths of both retained protocols. -/
theorem execute_bus_table_protocol_complete_of_success (code : Prover.Executable) (publicInput : Semantics.PublicInput)
    (memoryLog fuel : Nat) (fits : 24 * 2 ^ memoryLog < USize.size)
    (machine : Prover.Fast.Native.Machine (2 ^ memoryLog))
    (executed : Prover.Fast.Native.execute code publicInput memoryLog fuel = .ok machine)
    (heights : ∀ op, (((machine.view memoryLog).witness code.program).rows op).length ≤ 2 ^ Semantics.maxLogRows)
    (busWriter busFinalWriter : Writer) (bus : Result)
    (busSuccess : prove code.program (inputOfMachine code.program memoryLog machine) busWriter = .ok (bus, busFinalWriter))
    (finalWriter : Writer) (result : TableResult)
    (success : proveTables code.program (inputOfMachine code.program memoryLog machine) bus busFinalWriter = .ok (result, finalWriter)) :
    let input := inputOfMachine code.program memoryLog machine
    let w := (machine.view memoryLog).witness code.program
    let output := retainedBusOutput code.program input w busWriter bus
    ∃ busPath : (Protocol.Bus.protocol code.program input.layout).tree.ExecutionPath,
      ∃ tablePath : (Protocol.TableSumcheck.protocol input.layout).tree.ExecutionPath,
        BusPathFollows code.program input (Prover.logicalStack w) busWriter bus busPath busFinalWriter ∧
        Protocol.Bus.outputClaim code.program input.layout busPath = some output ∧
        Protocol.Bus.Terminal input.layout output (Prover.logicalStack w) ∧
        tablePath.1 = busFinalWriter.sample.1.toField ∧
        TablePathFollows input.layout.maxHeight busFinalWriter.sample.2 tablePath.2 finalWriter ∧
        Protocol.TableSumcheck.outputClaim code.program input.layout output tablePath = some
          ⟨output, Protocol.TableSumcheck.finalClaims input.layout
            (result.point.toList.map BF64.WordExt3.toField)
            (fun t c => (result.values[t][c.val]!).toField), true⟩ ∧
        Protocol.TableSumcheck.Terminal input.layout
          ⟨output, Protocol.TableSumcheck.finalClaims input.layout
            (result.point.toList.map BF64.WordExt3.toField)
            (fun t c => (result.values[t][c.val]!).toField), true⟩ (Prover.logicalStack w) := by
  dsimp only
  obtain ⟨refines, satisfied, _⟩ := execute_input_complete code publicInput memoryLog fuel fits machine executed heights
  obtain ⟨busPath, busFollows, busParsed, busTerminal⟩ := prove_bus_protocol_path code.program _ _
    refines satisfied.caps satisfied.constraints satisfied.counts busWriter busFinalWriter bus busSuccess
  obtain ⟨tablePath, xi, tableFollows, tableParsed, tableTerminal⟩ := execute_bus_table_protocol_path
    code publicInput memoryLog fuel fits machine executed heights busWriter busFinalWriter bus busSuccess
      finalWriter result success
  exact ⟨busPath, tablePath, busFollows, busParsed, busTerminal, xi, tableFollows, tableParsed, tableTerminal⟩

/-- Capped native execution produces accepting bus/table paths without a successful-proving hypothesis. -/
theorem execute_bus_table_protocol_complete (code : Prover.Executable) (publicInput : Semantics.PublicInput)
    (memoryLog fuel : Nat) (fits : 24 * 2 ^ memoryLog < USize.size)
    (machine : Prover.Fast.Native.Machine (2 ^ memoryLog))
    (executed : Prover.Fast.Native.execute code publicInput memoryLog fuel = .ok machine)
    (heights : ∀ op, (((machine.view memoryLog).witness code.program).rows op).length ≤ 2 ^ Semantics.maxLogRows)
    (native : 8 * 2 ^ 40 < USize.size) (writer : Writer) :
    let input := inputOfMachine code.program memoryLog machine
    let w := (machine.view memoryLog).witness code.program
    ∃ bus busWriter result finalWriter,
      prove code.program input writer = .ok (bus, busWriter) ∧
      proveTables code.program input bus busWriter = .ok (result, finalWriter) ∧
      ∃ busPath : (Protocol.Bus.protocol code.program input.layout).tree.ExecutionPath,
        ∃ tablePath : (Protocol.TableSumcheck.protocol input.layout).tree.ExecutionPath,
          let output := retainedBusOutput code.program input w writer bus
          BusPathFollows code.program input (Prover.logicalStack w) writer bus busPath busWriter ∧
          Protocol.Bus.outputClaim code.program input.layout busPath = some output ∧
          Protocol.Bus.Terminal input.layout output (Prover.logicalStack w) ∧
          tablePath.1 = busWriter.sample.1.toField ∧
          TablePathFollows input.layout.maxHeight busWriter.sample.2 tablePath.2 finalWriter ∧
          Protocol.TableSumcheck.outputClaim code.program input.layout output tablePath = some
            ⟨output, Protocol.TableSumcheck.finalClaims input.layout
              (result.point.toList.map BF64.WordExt3.toField)
              (fun t c => (result.values[t][c.val]!).toField), true⟩ ∧
          Protocol.TableSumcheck.Terminal input.layout
            ⟨output, Protocol.TableSumcheck.finalClaims input.layout
              (result.point.toList.map BF64.WordExt3.toField)
              (fun t c => (result.values[t][c.val]!).toField), true⟩ (Prover.logicalStack w) := by
  dsimp only
  obtain ⟨refines, satisfied, _⟩ := execute_input_complete code publicInput memoryLog fuel fits machine executed heights
  obtain ⟨bus, busWriter, result, finalWriter, busSuccess, tableSuccess⟩ :=
    prove_bus_table_total code.program publicInput _ _ refines satisfied native writer
  exact ⟨bus, busWriter, result, finalWriter, busSuccess, tableSuccess,
    execute_bus_table_protocol_complete_of_success code publicInput memoryLog fuel fits machine executed heights
      writer busWriter bus busSuccess finalWriter result tableSuccess⟩

end
end LeanVmSecurity.Prover.Bus
