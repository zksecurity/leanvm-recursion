/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Init.Util

public import LeanVmSecurity.Prover.Retained
public import LeanVmSecurity.Wire.Production
public import LeanVmSecurity.Instance.EvaluatedClaims
public import LeanVmSecurity.Instance.Ring
public import LeanVmSecurity.Signatures.Verify
public import LeanVmSecurityTests.AggregationReader
public import LeanVmSecurity.Recursion.Guest.Extraction

/-! Real aggregation proof differentials at each node's announced production parameters. -/
set_option smartUnfolding false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.AggregationBench
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp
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
def node (root : String) (setup : Setup)
    (image : { bytes : ByteArray // bytes = Commit.programBytes setup.program }) (verify : ByteArray → ByteArray → Wire.ProofBytes → Bool)
    (name : String) (rawCount : Nat) : IO (Node setup) := do
  let prog := setup.program
  let bytecode := image.val
  let loaded : Commit.LoadedProgram := ⟨prog, image.val, image.property⟩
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
    IO.ofExcept (← (proveRetainedM mark (((← IO.getEnv "LEAN_NUM_THREADS").bind String.toNat?).getD 1) memoryLog loaded input machine stack).run)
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

/-- Force a profiled value before printing its completion marker. -/
@[noinline, nospecialize] def profileValue {α : Type} (label : String) (value : α) : α :=
  dbgTrace (label ++ ": done") fun _ => value

/-- Trace a pure benchmark phase while retaining its exact logical result. -/
@[noinline, nospecialize] def profileCall {α : Type} (label : String) (action : Unit → α) : α :=
  dbgTrace (label ++ ": start") fun _ => profileValue label (action ())

/-- Trace decoding, sparse candidate construction and retained checks without changing selection. -/
@[macro_inline] def profileInitial {vars lanes : Nat} {enc : Whir.Encoding K vars}
    (label : String) (decoder : Whir.ListDecoder (E := K) enc lanes) (ι : K →+* E)
    (perm : Fin (lanes+vars) ≃ Fin (lanes+vars))
    (word : Whir.Word K lanes (2^(vars+enc.rate)))
    (claims : List (Whir.Claim E (lanes+vars))) : Whir.Table K (lanes+vars) :=
  let candidates := profileCall (label ++ " codeword / GS decoding") fun _ => decoder.decode word
  Pcs.firstChecked candidates (fun candidate =>
    let entries := profileCall (label ++ " physical candidate entries") fun _ =>
      Pcs.candidateEntries ι perm candidate (List.finRange (2^(lanes+vars)))
    profileCall (label ++ " retained claims") fun _ => Pcs.entriesClaimsCheckParallel claims entries) 0

/-- The instrumented selector returns precisely the original selected candidate. -/
theorem profileInitial_eq {vars lanes : Nat} {enc : Whir.Encoding K vars}
    (label : String) (decoder : Whir.ListDecoder (E := K) enc lanes) (ι : K →+* E)
    (perm : Fin (lanes+vars) ≃ Fin (lanes+vars))
    (word : Whir.Word K lanes (2^(vars+enc.rate)))
    (claims : List (Whir.Claim E (lanes+vars))) :
    profileInitial label decoder ι perm word claims =
      Pcs.initialExtractorReindexed decoder ι perm word claims := by
  simp only [profileInitial, profileCall, profileValue, dbgTrace,
    Pcs.initialExtractorReindexed]

/-- Keep each selected function-valued table opaque before applying the witness consumer. -/
@[noinline, nospecialize] def profileSelection {Result : Type} (label : String) (ι : K →+* E) :
    {n : Nat} → (s : Whir.Schedule K n) → Whir.InitialDecoder s → (Fin n ≃ Fin n) →
    Whir.oracleMessage K s → List (Whir.Claim E n) → (Whir.Table K n → Result) → Result
  | _, .last _ _ _ _, decoder, perm, word, claims, finish =>
    finish (profileInitial label decoder ι perm word claims)
  | _, .more _ _ _ _, decoder, perm, word, claims, finish =>
    finish (profileInitial label decoder ι perm word claims)

/-- Phase traces preserve the complete shared selection and consumer result. -/
theorem profileSelection_eq {Result : Type} (label : String) (ι : K →+* E) {n : Nat}
    (s : Whir.Schedule K n) (decoder : Whir.InitialDecoder s) (perm : Fin n ≃ Fin n)
    (word : Whir.oracleMessage K s) (claims : List (Whir.Claim E n))
    (finish : Whir.Table K n → Result) :
    profileSelection label ι s decoder perm word claims finish =
      Pcs.selectInitialReindexedWith ι s decoder perm word claims finish := by
  cases s <;> simp only [profileSelection, profileInitial_eq, Pcs.selectInitialReindexedWith]

/-- Trace each commitment image before consuming the shared dependent message function. -/
@[noinline, nospecialize] def profileMessagesWith {S Coins Result : Type}
    (family : Compiled.Indexed.Family S) (A : Coins → Compiled.Indexed.Proof family)
    (predict : Commit.Digest → Op (List K) Commit.Digest) (c : Coins) (label : String)
    (finish : StandardBcs.ExtractedMessages (Com := Commit.Digest) (Compiled.coin (family.params (A c).1)) (A c).2.1 → Result) : Result :=
  let count := (Compiled.treeShapes (family.params (A c).1).schedule (family.params (A c).1).initialRowWords).length
  let images := Vector.ofFn fun slot : Fin count =>
    profileCall s!"{label} Merkle image {slot.val}" fun _ =>
      Compiled.Indexed.targetImage family A predict slot.val c
  let read := fun slot => if h : slot < count then Compiled.Indexed.targetRead family A predict slot c images[slot]
    else Compiled.Indexed.leaves family A (Compiled.targetMap predict) c slot
  finish ((Compiled.presentation (family.params (A c).1)).messages (A c).2.1 read 0)

/-- Per-image tracing preserves the complete shared message consumer. -/
theorem profileMessagesWith_eq {S Coins Result : Type}
    (family : Compiled.Indexed.Family S) (A : Coins → Compiled.Indexed.Proof family)
    (predict : Commit.Digest → Op (List K) Commit.Digest) (c : Coins) (label : String)
    (finish : StandardBcs.ExtractedMessages (Com := Commit.Digest) (Compiled.coin (family.params (A c).1)) (A c).2.1 → Result) :
    profileMessagesWith family A predict c label finish =
      Compiled.Indexed.withTargetMessages family A predict c finish := by
  simp only [profileMessagesWith, Compiled.Indexed.withTargetMessages, profileCall, profileValue, dbgTrace]

/-- Profile a node's Merkle images, outer maps, decoding and retained-claim checks. -/
def profileFamily (setup : Setup) (predictor : Commit.Digest → Op (List K) Commit.Digest)
    (label : String) (current : NodeStatement setup × Proof setup) : Witness setup :=
  let body := compiledAdversary setup (fun _ : PUnit => current) PUnit.unit
  let params := (compiledFamily setup).params body.1
  let announcement := current.2.announcement
  let stack := Instance.stackLayout setup.program announcement.val.layout announcement.property.1
  profileMessagesWith (compiledFamily setup) (fun _ : PUnit => body) predictor PUnit.unit label fun messages =>
    let path := profileCall (label ++ " extracted transcript path") fun _ =>
      (Compiled.presentation params).originalPath
        (StandardBcs.extractedPath (Compiled.coin params) body.2.1 messages)
    let parts := Compose.executionParts params path
    let out := profileCall (label ++ " outer backward maps") fun _ =>
      (Compose.outerMaps params.stack current.1.public.publicInput).output parts.1
    let claims := profileCall (label ++ " physical opening weights") fun _ =>
      out.claims stack current.1.public.publicInput
    profileSelection label (algebraMap K E) params.schedule params.decoder
      (Compose.initialPermutation params.schedule) path.1 claims
      (fun physical => ⟨current.2.announcement, physical, decide (¬ current.1.emitted.True)⟩)

/-- Phase instrumentation preserves the exact same-coins node witness. -/
theorem profileFamily_eq (setup : Setup)
    (predictor : Commit.Digest → Op (List K) Commit.Digest) (label : String)
    (current : NodeStatement setup × Proof setup) :
    profileFamily setup predictor label current =
      targetFamily setup predictor (fun _ : PUnit => current) PUnit.unit := by
  rw [targetFamily_reindexed]
  simp only [profileFamily, profileMessagesWith_eq, Compiled.Indexed.withTargetMessages_eq,
    profileSelection_eq, targetFamilyReindexed,
    Compiled.extractMessagesReindexedWith, profileCall, profileValue, dbgTrace]
  rfl

/-- Node-labelled extraction and guest-reader traces preserve the shared traversal order. -/
def profileTree (setup : Setup) (bytecode : ByteArray) (predictor : Commit.Digest → Op (List K) Commit.Digest) :
    Nat → NodeStatement setup × Proof setup →
      Generic.WitnessTree (NodeStatement setup) (Witness setup) ×
        (List RawSignature × List RawSignature)
  | 0, current =>
    let label := s!"leaf SET={current.2.announcement.val.layout.executed 2}"
    let witness := profileCall (label ++ " extraction") fun _ =>
      profileFamily setup predictor label current
    let data := profileCall (label ++ " guest reader") fun _ =>
      GuestReader.readWitness setup bytecode witness
    (.node witness [], (data.xmss, data.sphincs))
  | depth + 1, current =>
    let label := s!"depth={depth + 1} SET={current.2.announcement.val.layout.executed 2}"
    let witness := profileCall (label ++ " extraction") fun _ =>
      profileFamily setup predictor label current
    let data := profileCall (label ++ " guest reader") fun _ =>
      GuestReader.readWitness setup bytecode witness
    let jobs := (if witness.debt then [] else childPairs data).map fun child =>
      (child.1, Task.spawn fun _ => profileTree setup bytecode predictor depth child)
    let children := jobs.map fun job => (job.1, job.2.get)
    let signatures := children.foldl (fun signatures next =>
      (signatures.1 ++ next.2.2.1, signatures.2 ++ next.2.2.2)) ([], [])
    (.node witness (children.map fun child => (child.1, child.2.1)),
      (data.xmss ++ signatures.1, data.sphincs ++ signatures.2))

/-- Profiling leaves the complete extracted tree and ordered signatures unchanged. -/
theorem profileTree_eq (setup : Setup) (bytecode : ByteArray)
    (predictor : Commit.Digest → Op (List K) Commit.Digest) (depth : Nat)
    (current : NodeStatement setup × Proof setup) :
    profileTree setup bytecode predictor depth current =
      targetTreeReadWith setup (GuestReader.readWitness setup bytecode) predictor depth current := by
  induction depth generalizing current with
  | zero =>
    simp only [profileTree.eq_1, targetTreeReadWith.eq_1, profileFamily_eq, profileCall, profileValue, dbgTrace]
  | succ depth ih =>
    simp only [profileTree.eq_2, targetTreeReadWith.eq_2, profileFamily_eq, profileCall, profileValue, dbgTrace, ih]

/-- The exact concrete application extractor with pure node-level benchmark traces. -/
def profileExtract (setup : Setup)
    (predictor : Commit.Digest → Op (List K) Commit.Digest)
    (parseFallback : Proof setup) {Coins : Type}
    (A : Coins → Statement setup × Wire.ProofBytes) (depth : Nat) (c : Coins) :=
  let bytecode := setup.bytecode
  let result := profileTree setup bytecode predictor depth
    (rootAdversary setup (Wire.Recursive.parsedAdversary setup parseFallback A) c)
  (result.1, (⟨(A c).1.xmss, (A c).1.sphincs, result.2.1, result.2.2⟩ : Application.Output))

/-- The instrumented benchmark invokes precisely the certified application extraction result. -/
theorem profileExtract_eq (setup : Setup)
    (predictor : Commit.Digest → Op (List K) Commit.Digest)
    (fallback : NodeStatement setup × Proof setup) (parseFallback : Proof setup) {Coins : Type}
    (A : Coins → Statement setup × Wire.ProofBytes) (depth : Nat) (c : Coins) :
    profileExtract setup predictor parseFallback A depth c =
      Application.extractGuestTargetsWithTree setup predictor fallback parseFallback A depth c := by
  rw [Application.extractGuestTargetsWithTree_code]
  simp only [profileExtract, profileTree_eq, Application.extractGuestTargetsWithTreePrepared]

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
  let _root ← timed "native root adversary" fun _ => pure
    (rootAdversary setup (fun _ : PUnit => (parent.statement, typed)) PUnit.unit)
  timed "root native checks and fast verifier" fun _ => do
    check "root native checks" (Wire.Recursive.nativeCheck setup parent.statement)
    check "root fast verifier" (verify
      (Wire.publicInputBytes parent.statement.publicInput) bytecode parent.retained.bytes)
  let (tree, output) ← timed "Application.extract depth 1" fun _ => pure
    (profileExtract setup (predict dict) typed
      (fun _ : PUnit => (parent.statement, parent.retained.bytes)) 1 PUnit.unit)
  timed "extracted tree and closed frontier" fun _ => do
    let .node witness subtrees := tree
    let decoded ← IO.ofExcept (GuestReader.decodeWitness setup bytecode witness)
    AggregationReaderBench.compare setup "parent" decoded parent.statement.announcement
    check "extracted child count" (subtrees.length == 2)
    for ((child, bytes), actual) in (decoded.data.children.zip decoded.childBytes).zip [left, right] do
      check "child equals actual Lean statement" (child.statement.preimage == actual.statement.preimage)
      check "child equals actual Lean proof bytes" (bytes == actual.retained.bytes)
    for ((statement, subtree), (name, actual)) in subtrees.zip [("left", left), ("right", right)] do
      let .node leaf children := subtree
      let decoded ← IO.ofExcept (GuestReader.decodeWitness setup bytecode leaf)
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
  let loaded := Commit.LoadedProgram.load setup.program
  let image : { bytes : ByteArray // bytes = Commit.programBytes setup.program } :=
    ⟨loaded.bytes, loaded.bytes_eq⟩
  let verify := Wire.productionVerifier loaded
  let left ← node root setup image verify "left" 2
  let right ← node root setup image verify "right" 2
  let parent ← node root setup image verify "parent" 1
  check "fixture exercises heterogeneous announcements" (decide
    (left.statement.announcement ≠ right.statement.announcement ∧
      parent.statement.announcement ≠ left.statement.announcement ∧
      parent.statement.announcement ≠ right.statement.announcement))
  recursive setup bytecode verify left right parent
  IO.println "All three Lean-generated nodes verified and recursively extracted at depth 1."

end LeanVmSecurity.AggregationBench

/-- Real aggregation integration checks; every proof, reader or extraction mismatch exits nonzero. -/
def main : IO Unit := LeanVmSecurity.AggregationBench.run
