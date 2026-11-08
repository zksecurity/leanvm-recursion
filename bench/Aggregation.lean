/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Retained
public import LeanVmSecurity.Wire.Production
public import LeanVmSecurity.Instance.EvaluatedClaims
public import LeanVmSecurity.Instance.Ring
public import LeanVmSecurity.Signatures.Verify
public import LeanVmSecurityTests.AggregationReader
public import LeanVmSecurity.Recursion.TargetExtraction

/-! Real aggregation proof differentials at each node's announced production parameters. -/
set_option smartUnfolding false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.AggregationBench
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Prover BF64
open LeanVmSecurity.Recursion MixedMerkleTree.Knowledge

/-- Fail the executable at the first labelled mismatch. -/
def check (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"aggregation: {label}")

/-- Time a forced phase, including its success checks. -/
def timed (label : String) (action : Unit → IO α) : IO α := do
  IO.println s!"{label}: start"
  (← IO.getStdout).flush
  let start ← IO.monoMsNow
  let result ← action ()
  IO.println s!"{label}: {(← IO.monoMsNow) - start} ms"
  (← IO.getStdout).flush
  return result

/-- Read compressed fixture bytes without retaining expanded copies on disk. -/
def compressed (path : String) : IO ByteArray := do
  let child ← IO.Process.spawn { cmd := "gzip", args := #["-dc", path], stdout := .piped }
  let bytes ← child.stdout.readBinToEnd
  let code ← child.wait
  check s!"gzip {path}" (code == 0)
  return bytes

/-- Replay the public ISA over a supplied final memory witness, checking every write and transition.
The image is private prover advice; instruction counts and all commitment trees are built in Lean. -/
def replay (prog : Program) (memoryLog fuel : Nat) (input : PublicInput)
    (image : ByteArray) : Except String (Fast.Native.Machine (2 ^ memoryLog)) := do
  let n := 2 ^ memoryLog
  if hs : image.size = 24 * n then
    if hf : 8 * (3 * n) < USize.size then
      let book ← (Fast.WordBook.build n (by omega)).mapError (fun e => s!"{repr e}")
      let code := Fast.WordCode.decode ⟨prog, 2, fun _ => []⟩ book
      let memory : Fast.WordMemory n :=
        ⟨⟨memoryLog, {}⟩, hf, ⟨⟨3 * n, image, by omega⟩, rfl⟩,
          ⟨Array.replicate n 1⟩, by simp only [ByteArray.size, Array.size_replicate],
          Vector.replicate n 0, Vector.replicate n [], 0⟩
      unless (← memory.read 0 |>.mapError (fun e => s!"{repr e}")) == WordExt3.ofField input.word0 &&
          (← memory.read 1 |>.mapError (fun e => s!"{repr e}")) == WordExt3.ofField input.word1 do
        throw "public input differs from memory advice"
      let target : Fast.Native.Registers := ⟨book.power (2 ^ prog.logSize - 1), ⟨1⟩⟩
      (Fast.Native.runTo book code target fuel
        ⟨book, memory, ⟨1⟩, ⟨1⟩, Array.replicate code.instructions.size 0, #[], 2⟩).mapError
          (fun e => s!"source replay: {repr e}")
    else throw "memory exceeds machine index size"
  else throw "memory image length"

/-- Verify every published raw signature with the actual ported leanMultisig function. -/
def signatures (directory : String) (count : Nat) : IO Unit := do
  for i in [:count] do
    let bytes ← IO.FS.readBinFile s!"{directory}/xmss-{i}.bin"
    check "raw XMSS width" (bytes.size == 64 + 2404)
    let pk := Vector.ofFn fun j : Fin 32 => bytes[j.val]!
    let message := Vector.ofFn fun j : Fin 32 => bytes[32 + j.val]!
    check "ported XMSS verification" (Signatures.verifyXmss pk message (bytes.extract 64 bytes.size))

/-- One Lean-generated node, retaining all honest commitments and its memory-derived statement. -/
structure Node (setup : Setup) where
  /-- Concrete statement decoded from this node's replayed memory. -/
  statement : Statement setup
  /-- Lean prover bytes and every retained tree. -/
  retained : RetainedProof

/-- Generate a complete native proof using only the guest and its private memory advice. -/
def node (root : String) (setup : Setup) (bytecode : ByteArray) (verify : ByteArray → ByteArray → Wire.ProofBytes → Bool)
    (name : String) (rawCount : Nat) : IO (Node setup) := do
  let prog := setup.program
  let directory := s!"{root}/{name}"
  IO.println s!"node: {name}"
  timed "raw signatures" fun _ => signatures directory rawCount
  let image ← compressed s!"{directory}/memory.bin.gz"
  let published ← IO.FS.readBinFile s!"{directory}/public_input.bin"
  check "public input width" (published.size == 32)
  let input := Wire.statementInput published
  let announced ← IO.FS.readBinFile s!"{directory}/layout.bin"
  check "layout width" (announced.size == 64)
  let memoryLog := (Commit.readWord announced 0).toNat
  let machine ← timed "Lean source replay" fun _ => IO.ofExcept
    (replay prog memoryLog (2 ^ 32) input image)
  let layout ← timed "Lean layout" fun _ => pure (Bus.inputOfMachine prog memoryLog machine).layout
  for i in [:6] do
    check "executed row count" (layout.executed ⟨i % 6, Nat.mod_lt _ (by decide)⟩ ==
      (Commit.readWord announced (8 * (i + 1))).toNat)
  let stack ← timed "Lean witness" fun _ => IO.ofExcept
    ((Fast.Native.stack memoryLog prog machine).mapError (fun e => s!"{repr e}"))
  IO.println s!"layout: memoryLog={memoryLog} stackLog={Fast.stackLog prog layout} rows={List.ofFn layout.executed}"
  let starts ← IO.mkRef ({} : Std.HashMap String Nat)
  let mark := fun label entering => do
    if entering then
      let now ← IO.monoMsNow
      starts.modify (·.insert label now)
      IO.println s!"Lean {label}: start"
    else
      let elapsed := (← IO.monoMsNow) - ((← starts.get)[label]?).getD 0
      IO.println s!"Lean {label}: {elapsed} ms"
  let proof ← timed "Lean retained prover" fun _ => do
    IO.ofExcept (← (proveRetainedM mark memoryLog prog input machine stack).run)
  let expected ← IO.FS.readBinFile s!"{directory}/proof.bin"
  check "byte-identical Rust/Lean proof" (proof.bytes == expected)
  IO.println s!"proof: {proof.bytes.size} bytes; retained trees: {proof.trees.size}"
  let some announcement := Wire.parseAnnouncement proof.bytes |
    throw (IO.userError "aggregation: invalid proof announcement")
  check "announcement matches replayed layout"
    (announcement.layout.memoryLog == layout.memoryLog &&
      List.ofFn announcement.layout.executed == List.ofFn layout.executed &&
      announcement.rate == (Commit.readWord announced 56).toNat)
  let some params := Compiled.paramsOf prog Instance.standardChoices input announcement |
    throw (IO.userError "aggregation: paramsOf rejected the proof's announcement")
  check "paramsOf physical dimension" (params.1 == Instance.stackVars prog layout)
  IO.println s!"paramsOf: stackLog={params.1} packs={params.2.1} rate={announcement.rate}"
  timed "production verifier (paramsOf)" fun _ => check "Lean-generated proof accepted at its own paramsOf"
    (verify published bytecode proof.bytes)
  let decoded ← timed "source memory reader" fun _ => IO.ofExcept
    (GuestReader.decodeImage setup bytecode memoryLog (2 ^ 32) input image)
  timed "reader differentials" fun _ => AggregationReaderBench.compare setup name decoded announcement
  return ⟨decoded.statement announcement, proof⟩

/-- Compact actual preimages; leaf bytes share the retained prover row allocation. -/
inductive Preimage where
  /-- Exact base-field row bytes. -/
  | leaf (bytes : ByteArray)
  /-- Exact ordered child digests. -/
  | node (children : Commit.Digest × Commit.Digest)
  deriving BEq

/-- Actual retained hash preimages keyed by all 32 digest bytes. -/
abbrev Dictionary := Std.HashMap ByteArray Preimage

/-- Convert the prover's cached digest into the public digest carrier. -/
def digest (value : CompStark.Keccak.Merkle.Digest) : Commit.Digest :=
  ⟨value.val.data, by simpa only [ByteArray.size] using value.property⟩

/-- Insert an honest preimage, rejecting distinct preimages of the same digest. -/
def insert (dict : Dictionary) (value : Commit.Digest) (op : Preimage) : IO Dictionary := do
  let key : ByteArray := ⟨value.toArray⟩
  if let some prior := dict[key]? then check "honest dictionary collision" (prior == op)
  return dict.insert key op

/-- Recompute every retained leaf and internal hash before admitting its preimage to honest X. -/
def absorb (width : Nat) : {shape : BinaryTree.Skeleton} →
    BinaryTree.LeafData CompStark.Keccak.Merkle.Row shape →
    BinaryTree.FullData CompStark.Keccak.Merkle.Digest shape →
    Dictionary → IO (Dictionary × Commit.Digest)
  | _, .leaf row, .leaf cached, dict => do
      check "complete retained leaf width" (row.bytes.size == 8 * width)
      let payload := (Array.range width).toList.map fun i => wordLane (Commit.readWord row.bytes (8 * i))
      let value := Commit.hashLeaf payload
      check "cached leaf hash" (value == digest cached)
      return (← insert dict value (.leaf row.bytes), value)
  | _, .internal left right, .internal cached leftNodes rightNodes, dict => do
      let (dict, left) ← absorb width left leftNodes dict
      let (dict, right) ← absorb width right rightNodes dict
      let value := Commit.compress left right
      check "cached internal hash" (value == digest cached)
      return (← insert dict value (.node (left, right)), value)

/-- Admit every retained tree, checking its dimensions and public proof root. -/
def addNode (setup : Setup) (node : Node setup) (dict : Dictionary) : IO Dictionary := do
  let some parsed := Wire.parseAnnounced setup.program setup.choices node.retained.bytes |
    throw (IO.userError "retained proof parse")
  let params := parsed.announcement.params setup.choices node.statement.publicInput
  let typed := Wire.compiled (Wire.setupData params) setup.bytecode node.statement.publicInput parsed.body
  let shapes := Compiled.treeShapes params.schedule params.initialRowWords
  let openings := Compiled.trees params typed
  check "retained commitment count" (node.retained.trees.size == shapes.length && openings.length == shapes.length)
  let mut dict := dict
  for slot in List.finRange node.retained.trees.size do
    let tree := node.retained.trees[slot.val]
    let some shape := shapes[slot.val]? | throw (IO.userError "retained tree shape")
    let some opening := openings[slot.val]? | throw (IO.userError "retained commitment opening")
    check "retained tree height" (tree.1 == shape.1)
    let (next, root) ← absorb shape.2.2 tree.2.rows tree.2.nodes dict
    check "retained root in proof" (root == opening.root)
    dict := next
  return dict

/-- Exact target-only same-coins prediction from the union of the three honest dictionaries. -/
def predict (dict : Dictionary) (target : Commit.Digest) : Op (List K) Commit.Digest :=
  match dict[(⟨target.toArray⟩ : ByteArray)]? with
  | some (.leaf bytes) => .inl ((List.range (bytes.size / 8)).map fun i =>
      wordLane (Commit.readWord bytes (8 * i)))
  | some (.node children) => .inr children
  | none => .inl []

/-- Full recursive extraction, exact child transports and a directly supported depth-one frontier. -/
def recursive (setup : Setup) (bytecode : ByteArray)
    (verify : ByteArray → ByteArray → Wire.ProofBytes → Bool) (left right parent : Node setup) : IO Unit := do
  let dict ← timed "honest X (all three Lean-retained trees)" fun _ => do
    let dict ← addNode setup left {}
    let dict ← addNode setup right dict
    let dict ← addNode setup parent dict
    IO.println s!"honest dictionary: {dict.size} distinct nodes"
    return dict
  let some parsed := Wire.parseAnnounced setup.program setup.choices parent.retained.bytes |
    throw (IO.userError "root parse")
  let params := parsed.announcement.params setup.choices parent.statement.publicInput
  let typed : Proof setup := ⟨parsed.announcement, ⟨
    (Wire.compiled (Wire.setupData params) bytecode parent.statement.publicInput parsed.body).2, 0⟩⟩
  let root ← timed "native root adversary" fun _ => pure
    (rootAdversary setup (fun _ : PUnit => (parent.statement, typed)) PUnit.unit)
  timed "root native checks and fast verifier" fun _ => do
    check "root native checks" (Wire.Recursive.nativeCheck setup parent.statement)
    check "root fast verifier" (verify
      (Wire.publicInputBytes parent.statement.publicInput) bytecode parent.retained.bytes)
  let guest := GuestReader.interface setup
  let (tree, output) ← timed "Application.extract depth 1" fun _ => pure
    (Application.extractTargetsWithTree setup guest (predict dict) root typed
      (fun _ : PUnit => (parent.statement, parent.retained.bytes)) 1 PUnit.unit)
  timed "extracted tree and closed frontier" fun _ => do
    let .node witness subtrees := tree
    let decoded ← IO.ofExcept (GuestReader.decodeStack setup bytecode witness.interpret)
    AggregationReaderBench.compare setup "parent" decoded parent.statement.announcement
    check "extracted child count" (subtrees.length == 2)
    for ((child, bytes), actual) in (decoded.data.children.zip decoded.childBytes).zip [left, right] do
      check "child equals actual Lean statement" (child.statement.preimage == actual.statement.preimage)
      check "child equals actual Lean proof bytes" (bytes == actual.retained.bytes)
    for ((statement, subtree), (name, actual)) in subtrees.zip [("left", left), ("right", right)] do
      let .node leaf children := subtree
      let decoded ← IO.ofExcept (GuestReader.decodeStack setup bytecode leaf.interpret)
      AggregationReaderBench.compare setup name decoded actual.statement.announcement
      check "leaf statement equals actual child" (statement.public.preimage == actual.statement.preimage)
      check "leaf frontier has no guest children" (decoded.data.children.isEmpty && children.isEmpty)
      check "closed XMSS frontier" (statement.public.xmss.all fun claim =>
        decoded.data.xmss.any (fun signature => signature.claim == claim))
      check "closed SPHINCS frontier" (statement.public.sphincs.all fun claim =>
        decoded.data.sphincs.any (fun signature => signature.claim == claim))
    IO.println "depth-one frontier closed: both extracted leaves have direct raw support"
  timed "application output differentials" fun _ => do
    check "extracted root XMSS claims" (output.xmssClaims == parent.statement.xmss)
    check "extracted root SPHINCS claims" (output.sphincsClaims == parent.statement.sphincs)
    check "five extracted XMSS signatures" (output.xmssSignatures.length == 5)
    check "no extracted SPHINCS signatures" output.sphincsSignatures.isEmpty
    for (signature, (name, index)) in output.xmssSignatures.zip
        [("parent", 0), ("left", 0), ("left", 1), ("right", 0), ("right", 1)] do
      check "extracted signature raw fixture equality"
        (⟨signature.claim.bytes.toArray⟩ ++ signature.bytes ==
          (← IO.FS.readBinFile s!"tests/fixtures/aggregation/{name}/xmss-{index}.bin"))
      check "extracted signature verifies"
        (Signatures.verifyXmss signature.claim.publicKey signature.claim.message signature.bytes)
    IO.println "all five Application.extract signatures are byte-exact and verify"

/-- Generate all three proofs and run the exact application extractor through the closed frontier. -/
def run : IO Unit := do
  let root := "tests/fixtures/aggregation"
  let bytecode ← compressed s!"{root}/bytecode.bin.gz"
  let setup ← timed "guest decode" fun _ => AggregationReaderBench.setup bytecode
  check "fixed-point kbc=19" (setup.program.logSize == 19)
  let verify := Wire.productionVerifier setup.program
  let left ← node root setup bytecode verify "left" 2
  let right ← node root setup bytecode verify "right" 2
  let parent ← node root setup bytecode verify "parent" 1
  check "fixture exercises heterogeneous announcements" (decide
    (left.statement.announcement ≠ right.statement.announcement ∧
      parent.statement.announcement ≠ left.statement.announcement ∧
      parent.statement.announcement ≠ right.statement.announcement))
  recursive setup bytecode verify left right parent
  IO.println "All three Lean-generated nodes verified and recursively extracted at depth 1."

end LeanVmSecurity.AggregationBench

/-- Real aggregation integration checks; every proof, reader or extraction mismatch exits nonzero. -/
def main : IO Unit := LeanVmSecurity.AggregationBench.run
