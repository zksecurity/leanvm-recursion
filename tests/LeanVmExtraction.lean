/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurityTests.Wire
public import LeanVmSecurityTests.FastVerifier
public import LeanVmSecurity.Wire.Soundness
public import LeanVmSecurity.Compiled.TargetAuthentication
public import LeanVmSecurity.Compiled.WitnessSoundness
public import LeanVmSecurity.Compiled.PreparedWitnessCheck
public import LeanVmSecurity.Semantics.AddressLookup
public import LeanVmSecurity.Instance.Cached
public import Std.Data.HashMap

/-! Compiled byte-to-stack-to-execution extraction on the pinned honest SET fixture. -/

set_option smartUnfolding false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmExtraction
open LeanVmSecurity LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open MixedMerkleTree.Knowledge
open LeanVmSecurityTests.Wire

/-- The honest node dictionary contains only actual leaf images and compression inputs. -/
abbrev Dictionary := Std.HashMap (List UInt8) (Op (List K) Commit.Digest)

/-- Read an already length-checked little-endian 64-bit fixture word. -/
def wordAt (bytes : ByteArray) (offset : Nat) : UInt64 :=
  (List.range 8).foldl (fun n j => n ||| (bytes[offset + j]!.toUInt64 <<< (8 * j).toUInt64)) 0

/-- Exact polynomial-basis fixture words. -/
def words (bytes : ByteArray) : IO (Array K) := do
  unless bytes.size % 8 == 0 do throw (IO.userError "unaligned fixture words")
  return (Array.range (bytes.size / 8)).map fun i => wordLane (wordAt bytes (8 * i))

/-- Serialize a complete materialized word array in numeric order. -/
def wordArrayBytes (values : Array K) : ByteArray := Commit.leafBytes values.toList

/-- Insert one honest hash operation, rejecting an ambiguous fixture dictionary. -/
def insert (dict : Dictionary) (digest : Commit.Digest) (op : Op (List K) Commit.Digest) : IO Dictionary := do
  if let some prior := dict[digest.toList]? then
    unless prior == op do throw (IO.userError "fixture hash collision")
  return dict.insert digest.toList op

/-- Parse and hash a full private commitment image, checking its exported root. -/
def readTree (slot expectedCount expectedWidth : Nat) (dict : Dictionary) : IO (Dictionary × Commit.Digest) := do
  let bytes ← IO.FS.readBinFile s!"tests/fixtures/wire/extraction/tree-{slot}.bin"
  unless bytes.size ≥ 48 do throw (IO.userError "truncated tree header")
  let count := (wordAt bytes 0).toNat
  let width := (wordAt bytes 8).toNat
  unless count == expectedCount && width == expectedWidth && count > 0 &&
      count &&& (count - 1) == 0 && bytes.size == 48 + count * width * 8 do
    throw (IO.userError "invalid tree shape")
  let root : Commit.Digest := Vector.ofFn fun i => bytes[16 + i.val]!
  let image ← words (bytes.extract 48 bytes.size)
  let mut dict := dict
  let mut level := #[]
  for i in [:count] do
    let leaf := (image.extract (i * width) ((i + 1) * width)).toList
    let digest := Commit.hashLeaf leaf
    dict ← insert dict digest (.inl leaf)
    level := level.push digest
  while level.size > 1 do
    let mut next := #[]
    for i in [:level.size / 2] do
      let left := level[2 * i]!
      let right := level[2 * i + 1]!
      let digest := Commit.compress left right
      dict ← insert dict digest (.inr (left, right))
      next := next.push digest
    level := next
  unless level[0]! == root do throw (IO.userError s!"tree {slot}: exported root mismatch")
  IO.println s!"tree {slot}: leaves={count} words={width} dictionary={dict.size}"
  return (dict, root)

/-- The same-coins honest dictionary extractor passed to the compiled theorem. -/
def dictionaryPredict (dict : Dictionary) : Commit.Predict := fun _ target =>
  (dict[target.toList]?).getD (.inl [])

/-- Report one measured phase in milliseconds. -/
def timed (label : String) (action : Unit → IO α) : IO α := do
  let start ← IO.monoMsNow
  IO.println s!"{label}: start"
  (← IO.getStdout).flush
  let result ← action ()
  IO.println s!"{label}: {((← IO.monoMsNow) - start)} ms"
  (← IO.getStdout).flush
  return result

/-- Check equality with an explicit phase label and fail the executable on mismatch. -/
def check (label : String) (condition : Bool) : IO Unit := do
  unless condition do throw (IO.userError s!"mismatch: {label}")

/-- Print a canonical lowercase hexadecimal output digest. -/
def hex (digest : Commit.Digest) : String :=
  String.join (digest.toList.map fun byte =>
    let digits := String.ofList (Nat.toDigits 16 byte.toNat)
    if digits.length = 1 then "0" ++ digits else digits)

/-- Every authenticated Merkle leaf in an honest extracted prefix is revealed. -/
def prefixMasksFull : {original : Interaction.Oracle.Protocol} →
    (presentation : Compiled.Presentation original) →
    (pre : Interaction.Oracle.Security.StateRestoration.Prefix PUnit
      (Interaction.Oracle.Security.StandardBcs.compiledCoin Commit.Digest presentation.coin)) →
    presentation.PrefixAuthentication pre → Bool
  | _, .refine wire _, pre, auth => prefixMasksFull wire pre auth
  | _, .done, pre, _ => nomatch pre
  | _, @Compiled.Presentation.sender _ _ _ _ next, pre, auth => prefixMasksFull (next pre.1) pre.2 auth
  | _, @Compiled.Presentation.reveal _ _ _ _ _ next, pre, auth => prefixMasksFull next pre.2 auth
  | _, @Compiled.Presentation.merkle _ _ _ _ layout next, pre, auth =>
      (List.finRange (2 ^ layout.height)).all (fun i => (auth.1.leaves.word i).isSome) &&
        prefixMasksFull next pre.2 auth.2
  | _, @Compiled.Presentation.announce _ _ _ _ _ next, pre, auth => prefixMasksFull (next pre.1) pre.2 auth
  | _, .grind _ next, pre, auth => prefixMasksFull next pre.2 auth
  | _, @Compiled.Presentation.challenge _ _ _ _ _ _ _ _ next, pre, auth => match pre with
      | .inl _ => true
      | .inr ⟨_, pre⟩ => prefixMasksFull next pre auth

/-- Run the exact theorem extractor and compare every recovered artifact with the source run. -/
def runWith {prog : Program} {input : PublicInput} {M p : Nat}
    (params : Compose.Parameters prog input M p) (fast : Wire.FastSetup prog M p)
    (_setup_eq : fast.setup = Wire.setupData params) : IO Unit := do
  let totalStart ← IO.monoMsNow
  timed "retained outer carrier and backward maps" fun _ => retainedCarrierWith params
  let (proofBytes, inputBytes, bytecode, body) ← timed "parse" fun _ => do
    let proofBytes ← IO.FS.readBinFile "tests/fixtures/wire/proof.bin"
    let inputBytes ← IO.FS.readBinFile "tests/fixtures/wire/public_input.bin"
    let bytecode ← IO.FS.readBinFile "tests/fixtures/wire/bytecode.bin"
    let some proof := Wire.parse (Wire.setupData params) proofBytes |
      throw (IO.userError "honest proof parse failed")
    let body := (Wire.compiled (Wire.setupData params) bytecode (Wire.statementInput inputBytes) proof).2
    return (proofBytes, inputBytes, bytecode, body)
  let (dict, roots) ← timed "honest dictionary" fun _ => do
    let mut dict : Dictionary := {}
    let mut roots := #[]
    let shapes := Compiled.treeShapes params.schedule params.initialRowWords
    for slot in [:shapes.length] do
      let some shape := shapes[slot]? | throw (IO.userError "missing commitment shape")
      let (next, root) ← readTree slot (2 ^ shape.1) shape.2.2 dict
      dict := next
      roots := roots.push root
    return (dict, roots)
  let adversary := fun _ : PUnit => (inputBytes, body)
  let typed := Compiled.wireProof params (adversary PUnit.unit)
  check "commitment roots" ((Compiled.trees params typed).map (·.root) == roots.toList)
  timed "full witness-CI checker at every rank" fun _ => do
    let A := fun _ : PUnit => typed
    let extracted := Compiled.targetMessages params A (dictionaryPredict dict) PUnit.unit
    let operations := Compiled.targetAuthenticationOperations params A (dictionaryPredict dict) PUnit.unit
    let table := Compiled.challengeTable params bytecode
    let prepared ← timed "prepare shared witness-CI checkers" fun _ => pure
      ((Compiled.preparedWitnessChecks params typed.2.1 extracted table
        (fun pre => (Compiled.presentation params).prefixAuthentication Commit.hash pre operations 0)).toArray)
    check "prepared rank count" (prepared.size == Compiled.count params)
    IO.println s!"witness-CI ranks: {Compiled.count params}"
    (← IO.getStdout).flush
    let checkRank (rank : Nat) : IO String := do
      IO.println s!"rank {rank}: start"
      (← IO.getStdout).flush
      let started ← IO.monoMsNow
      let some run := prepared[rank]? |
        throw (IO.userError s!"missing witness-CI rank {rank}")
      let (output, result) := run ()
      let gameMs := (← IO.monoMsNow) - started
      let full := prefixMasksFull (Compiled.presentation params) output.1.2 output.2.2
      let won := result.wins
      check s!"rank {rank} authentication" result.authenticated
      check s!"rank {rank} full mask" full
      check s!"rank {rank} prefix consistency" result.consistent
      check s!"rank {rank} Bad" (!result.bad)
      check s!"rank {rank} witness-CI game" (!won)
      return s!"rank {rank}: auth={result.authenticated} full={full} consistent={result.consistent} Bad={result.bad} win={won} gameMs={gameMs} time={((← IO.monoMsNow) - started)} ms"
    for batch in [:(Compiled.count params + 15) / 16] do
      let mut jobs := #[]
      for offset in [:16] do
        let position := 16 * batch + offset
        if position < Compiled.count params then
          let rank := Compiled.count params - 1 - position
          jobs := jobs.push (← IO.asTask (checkRank rank) .dedicated)
      for job in jobs do
        IO.println (← IO.ofExcept job.get)
        (← IO.getStdout).flush
  let stack ← timed "compiled extractor (Merkle + GS + backward maps)" fun _ => do
    let relation := Compiled.argument params Wire.statementInput bytecode
    let family : Interaction.Oracle.Security.Recursion.ExtractorFamily ByteArray
        (Compiled.ProofBody params) (Whir.Table K M) :=
      Compiled.targetRecursionExtractorsWith params Wire.statementInput (dictionaryPredict dict) id
    let tree := Interaction.Oracle.Security.Recursion.treeExtractor relation family
      (inputBytes, body) 1 adversary PUnit.unit
    let .node extracted children := tree
    check "empty-child relation" children.isEmpty
    return Array.ofFn fun i : Fin (2 ^ M) => extracted (Pcs.mask M i)
  let sourceStack ← IO.FS.readBinFile "tests/fixtures/wire/extraction/stack.bin"
  let physical ← timed "physical stack and source comparison" fun _ => do
    let table : Whir.Table K M := fun u => stack[((Pcs.cubeEquiv M).symm u).val]!
    let rotated : Whir.Table K M := fun u => table (u ∘ Compose.initialPermutation params.schedule)
    let values := Array.ofFn fun i : Fin (2 ^ M) => rotated (Pcs.mask M i)
    let source ← words sourceStack
    check "live physical stack" (values.extract 0 source.size == source)
    check "physical zero tail" ((values.extract source.size values.size).all (· == 0))
    return table
  timed "retained opening claims" fun _ => do
    let path := (Compiled.presentation params).openedPath Commit.hash typed.2.1 typed.2.2
    let parts := Compose.splitPath (Compose.outerProtocol prog params.layout p)
      (Whir.opening E params.schedule) path.2
    let out := Wire.outerOutput prog params.layout p parts.1
    let claims := Wire.openingClaims (Wire.setupData params) input out
    let image := Vector.ofFn fun i : Fin (2 ^ M) => ofK (physical (Pcs.mask M i))
    for (claim, index) in claims.zipIdx do
      check s!"retained opening claim {index}" (Pcs.imageInnerProduct claim.weight image == claim.value)
      IO.println s!"retained claim {index}: {claim.value}"
  timed "honest byte verifier" fun _ => do
    check "honest verifier" (Wire.verifyBytesFast fast
      (Wire.setupBytes (Wire.setupData params)) inputBytes bytecode proofBytes)
  timed "malformed proof rejection" fun _ => do
    check "empty proof rejected" ((Wire.parse (Wire.setupData params) ByteArray.empty).isNone)
    let corrupt ← IO.FS.readBinFile "tests/fixtures/wire/merkle-sibling.bin"
    check "corrupt Merkle root rejected" (!Wire.verifyBytesFast fast
      (Wire.setupBytes (Wire.setupData params)) inputBytes bytecode corrupt)
  let assignment ← timed "stack interpretation" fun _ => do
    let assignment := (params.stack.interpret physical).execution
    -- Force the complete memory and executed row materialization in this phase.
    let rows := assignment.occurrences.length
    check "executed row count" (rows == 1)
    check "memory shape" ((memRows assignment.data).size == 2 ^ 16)
    return assignment
  let result ← timed "recoverExecution" fun _ => do
    let some result := recoverExecution assignment | throw (IO.userError "execution recovery failed")
    return result
  let output ← timed "execution and publication comparison" fun _ => do
    let sourceMemory ← IO.FS.readBinFile "tests/fixtures/wire/extraction/memory.bin"
    let sourceStates ← IO.FS.readBinFile "tests/fixtures/wire/extraction/states.bin"
    let sourceSteps ← IO.FS.readBinFile "tests/fixtures/wire/extraction/steps.bin"
    let memory := (Array.ofFn fun i : Fin (2 ^ result.trace.κ) => result.trace.image i).flatMap
      (fun value => #[value.limb 0, value.limb 1, value.limb 2])
    let states := result.states.flatMap fun state => #[state.pc, state.fp]
    check "memory" (wordArrayBytes memory == sourceMemory)
    check "ordered registers" (wordArrayBytes states == sourceStates)
    check "step count" (result.trace.steps == (wordAt sourceSteps 0).toNat)
    check "occurrence count" (result.rows.size == result.trace.steps)
    check "occurrence map" (result.rows.toList.map (fun row =>
      ((Instance.opcodeTable row.1).val, row.2.val)) == [(2, 0)])
    let step := stepIndexed prog result.trace.image
    for i in [:result.rows.size] do
      check "checked transition" (step (result.states[i]?.getD Regs.initial) == some (result.states[i + 1]?.getD Regs.initial))
    check "initial state" ((result.states[0]?.getD Regs.initial) == Regs.initial)
    check "full final pair" ((result.states[result.states.size - 1]?.getD Regs.initial) == Regs.final prog)
    check "first hit" ((result.states.extract 0 (result.states.size - 1)).all (· != Regs.final prog))
    let published := Commit.leafBytes [memory[0]!, memory[1]!, memory[3]!, memory[4]!]
    check "published input" (published == inputBytes)
    check "SET output" (#[memory[6]!, memory[7]!, memory[8]!] == #[K.ofBits 7, 0, 0])
    IO.println s!"execution: steps={result.trace.steps} states={result.states.size} rows={result.rows.size}"
    IO.println s!"publication: input limbs={[memory[0]!, memory[1]!, memory[3]!, memory[4]!].map (·.toBitVec.toNat)} SET=7"
    IO.println "relation: compiled empty-child; SET one-level extraction; Wire.Recursive is a separate fixture"
    return wordArrayBytes stack ++ wordArrayBytes memory ++ wordArrayBytes states ++ published
  IO.println s!"output keccak256: {hex (Commit.hash output)}"
  let status ← IO.FS.readFile "/proc/self/status"
  for line in status.splitOn "\n" do
    if line.startsWith "VmHWM:" then IO.println s!"peak memory: {line}"
  IO.println s!"total run: {((← IO.monoMsNow) - totalStart)} ms"
  IO.println "all comparisons passed"
/-- Execute the pinned SET fixture with its certified production parameters. -/
def run : IO Unit := runWith params LeanVmSecurityTests.FastVerifier.config
  (LeanVmSecurityTests.FastVerifier.config_setup.trans config_certified.symm)

end LeanVmExtraction

/-- Command-line extraction regression; any parse, hash, extraction or source mismatch fails. -/
def main : IO Unit := LeanVmExtraction.run
