/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurityTests.ExtractionWorkloads
public import LeanVmSecurity.Prover.Retained
public import LeanVmSecurity.Compiled.TargetExtraction
public import LeanVmSecurity.Instance.Parameters
public import LeanVmSecurity.Instance.EvaluatedClaims
public import LeanVmSecurity.Semantics.AddressLookup
public import LeanVmSecurity.Wire.Soundness
public import LeanVmSecurity.Wire.FastVerifier
public import Std.Data.HashMap

/-! Native proof-to-execution extraction without external proof, tree, or witness artifacts. -/
set_option smartUnfolding false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmExtraction.Native
open LeanVmSecurity LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Prover MixedMerkleTree.Knowledge

/-- Actual preimages of honest cached nodes, keyed by their complete digest. -/
abbrev Dictionary := Std.HashMap (List UInt8) (Op (List K) Commit.Digest)

/-- Fail the process on an explicitly labelled mismatch. -/
def check (label : String) (condition : Bool) : IO Unit := do
  unless condition do throw (IO.userError s!"mismatch: {label}")

/-- Measure a fully evaluated phase on the process's monotonic clock. -/
def timed (label : String) (action : Unit → IO α) : IO α := do
  let start ← IO.monoMsNow
  IO.println s!"{label}: start"
  let result ← action ()
  IO.println s!"{label}: {(← IO.monoMsNow)-start} ms"
  return result

/-- Convert a cached prover digest into the verifier's exact byte-order carrier. -/
def digest (value : CompStark.Keccak.Merkle.Digest) : Commit.Digest :=
  ⟨value.val.data, by simpa only [ByteArray.size] using value.property⟩

/-- Insert an actual hash preimage, rejecting distinct preimages of the same digest. -/
def insert (dict : Dictionary) (value : Commit.Digest) (op : Op (List K) Commit.Digest) : IO Dictionary := do
  if let some prior := dict[value.toList]? then check "honest dictionary collision" (prior == op)
  return dict.insert value.toList op

/-- Recompute every cached hash from retained payloads, checking complete leaf widths. -/
def absorb (width : Nat) : {shape : BinaryTree.Skeleton} →
    BinaryTree.LeafData CompStark.Keccak.Merkle.Row shape →
    BinaryTree.FullData CompStark.Keccak.Merkle.Digest shape →
    Dictionary → IO (Dictionary × Commit.Digest)
  | _, .leaf row, .leaf cached, dict => do
      check "complete retained leaf width" (row.bytes.size == 8*width)
      let payload := (Array.range width).toList.map fun i => wordLane (Commit.readWord row.bytes (8*i))
      let value := Commit.hashLeaf payload
      check "cached leaf hash" (value == digest cached)
      return (← insert dict value (.inl payload), value)
  | _, .internal left right, .internal cached leftNodes rightNodes, dict => do
      let (dict, left) ← absorb width left leftNodes dict
      let (dict, right) ← absorb width right rightNodes dict
      let value := Commit.compress left right
      check "cached internal hash" (value == digest cached)
      return (← insert dict value (.inr (left, right)), value)

/-- Exact same-coins target prediction from actual honest node preimages. -/
def predict (dict : Dictionary) (target : Commit.Digest) : Op (List K) Commit.Digest :=
  (dict[target.toList]?).getD (.inl [])

/-- Canonical lowercase hexadecimal digest. -/
def hex (value : Commit.Digest) : String :=
  String.join (value.toList.map fun byte =>
    let digits := String.ofList (Nat.toDigits 16 byte.toNat)
    if digits.length = 1 then "0" ++ digits else digits)

/-- The production dimension-19 ladder with certified terminal weight evaluators. -/
def schedule : Pcs.EvaluatedSchedule 19 :=
  .more 6 (Pcs.evaluatedEncoding 13 1 (by decide)) 223
    (.more 4 (Pcs.evaluatedEncoding 9 4 (by decide)) 56
      (.last 4 5 (Pcs.evaluatedEncoding 5 7 (by decide)) 32))

/-- Physical column and packed-region evaluators for the checked source layout. -/
def fastSetup (loaded : Commit.LoadedProgram) (layout : LeanVmSecurity.Protocol.Layout)
    (hd : Instance.stackVars loaded.program layout = 19)
    (hp : Instance.packs layout = 5) : Wire.FastSetup loaded.program 19 5 :=
  let prog := loaded.program
  let columns := Instance.columnEvaluatedShared prog layout
  let lift := Instance.pieceLiftEvaluator prog layout .keccak
  let permutation := Compose.initialPermutation schedule.schedule
  { programImage := loaded.bytes
    programImage_eq := loaded.bytes_eq
    layout := layout
    columnClaim := fun claim => Instance.permuteEvaluated permutation
      ((hd ▸ columns) claim)
    packedLift := fun point =>
      let lifted := hd ▸ lift (Vector.cast (by rw [Instance.packed_height, hp]) (Vector.ofFn point))
      Vector.ofFn fun i => lifted[permutation i]
    schedule := schedule
    initialRowWords := ((Instance.blocks prog layout).total + 2^13-1)/2^13 }

/-- Extract the exact theorem witness and compare its complete stack, execution and publication. -/
def extract {prog : Program} {publicInput : PublicInput}
    (params : Compose.Parameters prog publicInput 19 5) (fast : Wire.FastSetup prog 19 5)
    (machine : Fast.Native.Machine (2^16)) (sourceStack : ByteArray) (proof : RetainedProof) : IO Unit := do
  let bytecode := fast.programImage
  let inputBytes := Wire.publicInputBytes publicInput
  let body ← timed "parse" fun _ => do
    let some parsed := Wire.parse (Wire.setupData params) proof.bytes |
      throw (IO.userError "Lean proof parse failed")
    return (Wire.compiled (Wire.setupData params) bytecode publicInput parsed).2
  let adversary := fun _ : PUnit => (inputBytes, body)
  let typed := Compiled.wireProof params (adversary PUnit.unit)
  let dict ← timed "honest dictionary (every retained leaf and cached node)" fun _ => do
    let shapes := Compiled.treeShapes params.schedule params.initialRowWords
    let openings := Compiled.trees params typed
    check "retained commitment count" (proof.trees.size == shapes.length && openings.length == shapes.length)
    let mut dict : Dictionary := {}
    for slot in List.finRange proof.trees.size do
      let tree := proof.trees[slot.val]
      let some shape := shapes[slot.val]? | throw (IO.userError "missing tree shape")
      let some opening := openings[slot.val]? | throw (IO.userError "missing commitment opening")
      check "retained tree height" (tree.1 == shape.1)
      let (next, root) ← absorb shape.2.2 tree.2.rows tree.2.nodes dict
      check "retained root in proof" (root == opening.root)
      dict := next
    IO.println s!"honest dictionary: {dict.size} distinct nodes"
    return dict
  timed "honest fast byte verifier" fun _ =>
    check "Lean-generated proof accepted" (Wire.verifyBytesFast fast
      (Wire.setupBytes fast.setup) inputBytes bytecode proof.bytes)
  let stack ← timed "compiled extractor (Merkle, GS, backward maps)" fun _ => do
    let relation := Compiled.argument params Wire.statementInput bytecode
    let family : Interaction.Oracle.Security.Recursion.ExtractorFamily ByteArray
        (Compiled.ProofBody params) (Whir.Table K 19) :=
      Compiled.targetRecursionExtractorsWith params Wire.statementInput (predict dict) id
    let .node extracted children := Interaction.Oracle.Security.Recursion.treeExtractor relation family
      (inputBytes, body) 1 adversary PUnit.unit
    check "empty-child relation" children.isEmpty
    return Array.ofFn fun i : Fin (2^19) => extracted (Pcs.mask 19 i)
  let table : Whir.Table K 19 := fun u => stack[((Pcs.cubeEquiv 19).symm u).val]!
  timed "complete physical stack comparison" fun _ => do
    let physical := Array.ofFn fun i : Fin (2^19) =>
      table (Pcs.mask 19 i ∘ Compose.initialPermutation params.schedule)
    let live := sourceStack.size/8
    check "live physical stack" (Commit.leafBytes (physical.extract 0 live).toList == sourceStack)
    check "physical zero tail" ((physical.extract live physical.size).all (· == 0))
  timed "retained opening claims" fun _ => do
    let path := (Compiled.presentation params).openedPath typed.2.1 typed.2.2
    let parts := Compose.splitPath (Compose.outerProtocol prog params.layout 5)
      (Whir.opening E params.schedule) path.2
    let out := Wire.outerOutput prog params.layout 5 parts.1
    let claims := Wire.openingClaims (Wire.setupData params) publicInput out
    let image := Vector.ofFn fun i : Fin (2^19) => ofK (table (Pcs.mask 19 i))
    check "every retained opening claim" (Pcs.imageClaimsCheck claims image)
    IO.println s!"retained claims: {claims.length}"
  let assignment ← timed "stack interpretation" fun _ => do
    let assignment := (params.stack.interpret table).execution
    check "executed row count" (assignment.occurrences.length == machine.steps.size)
    check "memory shape" ((memRows assignment.data).size == 2^16)
    return assignment
  let result ← timed "recoverExecution" fun _ => do
    let some result := recoverExecution assignment | throw (IO.userError "execution recovery failed")
    return result
  let output ← timed "source execution and publication comparison" fun _ => do
    let memory := (Array.ofFn fun i : Fin (2^result.trace.κ) => result.trace.image i).flatMap
      (fun value => #[value.limb 0, value.limb 1, value.limb 2])
    check "complete memory" (Commit.leafBytes memory.toList == machine.memory.values.val.bytes)
    let sourceStates := machine.steps.map (fun step => step.view.source) |>.push ⟨machine.pc.toField, machine.fp.toField⟩
    check "ordered register states" (result.states == sourceStates)
    check "step count" (result.trace.steps == machine.steps.size && result.rows.size == machine.steps.size)
    let mut counts := Array.replicate 6 0
    let mut rows := #[]
    for step in machine.steps do
      let t := Fast.Native.table step.instruction
      rows := rows.push (t, counts[t]!)
      counts := counts.set! t (counts[t]!+1)
    check "ordered instruction occurrences" (result.rows.map (fun row =>
      ((Instance.opcodeTable row.1).val, row.2.val)) == rows)
    let step := stepIndexed prog result.trace.image
    for i in [:result.rows.size] do
      check "checked source transition" (step result.states[i]! == some result.states[i+1]!)
    check "initial registers" (result.states[0]! == Regs.initial)
    check "full final registers" (result.states[result.states.size-1]! == Regs.final prog)
    check "first final hit" ((result.states.extract 0 (result.states.size-1)).all (· != Regs.final prog))
    let published := Commit.leafBytes [memory[0]!, memory[1]!, memory[3]!, memory[4]!]
    check "published input" (published == inputBytes)
    IO.println s!"execution: steps={result.trace.steps} states={result.states.size}"
    return Commit.leafBytes stack.toList ++ Commit.leafBytes memory.toList ++
      Commit.leafBytes (result.states.flatMap fun state => #[state.pc, state.fp]).toList ++ published
  IO.println s!"output keccak256: {hex (Commit.hash output)}"

/-- Run one entirely Lean-defined source workload through proving, verification and extraction. -/
def run (fib : Bool) : IO Unit := do
  let start ← IO.monoMsNow
  IO.println s!"workload: {if fib then "fibonacci N=1000" else "SET"}"
  let code := if fib then LeanVmSecurityTests.ExtractionWorkloads.fibonacci else LeanVmSecurityTests.ExtractionWorkloads.set
  let loaded := Commit.LoadedProgram.load code.program
  let publicInput := LeanVmSecurityTests.ExtractionWorkloads.input fib
  let machine ← timed "source execution" fun _ => IO.ofExcept
    ((Fast.Native.execute code publicInput 16 (2^32)).mapError (fun e => s!"{repr e}"))
  check "source instruction count" (machine.steps.size == if fib then 1007 else 1)
  check "source MUL count" ((machine.steps.filter fun step => Fast.Native.table step.instruction == 1).size == if fib then 1000 else 0)
  let stack ← timed "source witness" fun _ => IO.ofExcept
    ((Fast.Native.stack 16 code.program machine).mapError (fun e => s!"{repr e}"))
  let layout := (Bus.inputOfMachine code.program 16 machine).layout
  letI : Decidable layout.Valid := by unfold LeanVmSecurity.Protocol.Layout.Valid; infer_instance
  if valid : layout.Valid then do
    if hd : Instance.stackVars code.program layout = 19 then do
      if hp : Instance.packs layout = 5 then do
        let bounds : 15 ≤ Instance.stackVars code.program layout ∧ Instance.stackVars code.program layout ≤ 28 := by rw [hd]; decide
        let params : Compose.Parameters code.program publicInput 19 5 :=
          hp ▸ hd ▸ Instance.parameters layout code.program publicInput valid 1 (by decide) bounds Instance.standardChoices
        let workers := ((← IO.getEnv "LEAN_NUM_THREADS").bind String.toNat?).getD 1
        let proof ← timed "Lean prover with retained trees" fun _ => IO.ofExcept (proveRetained workers 16 loaded publicInput machine stack)
        IO.println s!"proof: {proof.bytes.size} bytes; private trees: {proof.trees.size}"
        extract params (fastSetup loaded layout hd hp) machine stack proof
      else throw (IO.userError "unexpected packing dimension")
    else throw (IO.userError "unexpected stack dimension")
  else throw (IO.userError "source layout exceeds production caps")
  for line in (← IO.FS.readFile "/proc/self/status").splitOn "\n" do
    if line.startsWith "VmHWM:" then IO.println s!"peak RSS: {line}"
  IO.println s!"total run: {(← IO.monoMsNow)-start} ms"
  IO.println "all comparisons passed"

end LeanVmExtraction.Native

/-- Run SET and Fibonacci; any mismatch exits nonzero. -/
def main (args : List String) : IO Unit := do
  match args with
  | [] => LeanVmExtraction.Native.run false; LeanVmExtraction.Native.run true
  | ["set"] => LeanVmExtraction.Native.run false
  | ["fibonacci"] => LeanVmExtraction.Native.run true
  | _ => throw (IO.userError "expected set or fibonacci")
