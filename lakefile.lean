import Lake

open Lake DSL

package LeanVmSecurity where
  version := v!"0.1.0"
  moreLeancArgs := #["-march=native"]
  testDriver := "testLocal"
  moreLeanArgs := #["-DwarningAsError=true"]

require CompStark from git "https://github.com/zksecurity/CompStark.git" @
  "f0c9d3e81ba9fbb4a406312874270c0377a1a05c"
require Arklib from git "https://github.com/mitschabaude-bot/ArkLib.git" @
  "2bda11035debc87cfd93872f5bf03438105ca6f5"
require VCVio from git "https://github.com/mitschabaude-bot/VCVio.git" @
  "1f70059fc842ea67c59918fd458f4589a1eb85c1"
require CompPoly from git "https://github.com/mitschabaude-bot/CompPoly.git" @
  "14330de845bfeea480f865b5fb71c5e728ccee98"
require Clean from git "https://github.com/Verified-zkEVM/clean.git" @ "2ca265f5c402d71911e4a2c865ea29c8e03fbef2"

-- Mathlib is last so that its shared dependencies take precedence.
require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.35.0"

@[default_target]
lean_lib LeanVmSecurity where
  platformIndependent := true
  requiresModuleSystem := true

lean_lib LeanVmSecurityTests where
  srcDir := "tests"
  requiresModuleSystem := true
  dynlibs := #[{ key := .facet (.module `CompPoly.Data.ByteArray.Pack) `dynlib }]

lean_exe LeanVmExtraction where
  srcDir := "tests"
  root := `LeanVmExtraction

/-- Native execution and witness-construction phase measurements. -/
lean_exe witnessBench where
  root := `bench.Witness

/-- Compiled regressions for the native packed witness path. -/
lean_exe fastWitnessTests where
  root := `bench.FastWitnessTest

/-- Compiled honest PCS and physical packed ring-switch regressions. -/
lean_exe pcsTests where
  root := `bench.PcsTest

/-- Check proofs, compiled prover/verifier regressions, and the prover, verifier, setup and extraction instruction gates. -/
script testLocal do
  let policy ← IO.Process.spawn { cmd := "python3", args := #["tests/perf-gate.py"] }
  let policyStatus ← policy.wait
  if policyStatus != 0 then return policyStatus
  let child ← IO.Process.spawn {
    cmd := "lake"
    args := #["build", "LeanVmSecurityTests", "fastWitnessTests", "pcsTests", "busTests", "keccakGkrTests", "guestReaderTests", "proverStages", "verifierBench"] }
  let status ← child.wait
  if status != 0 then return status
  let native ← IO.Process.spawn { cmd := ".lake/build/bin/fastWitnessTests" }
  let status ← native.wait
  if status != 0 then return status
  let pcs ← IO.Process.spawn { cmd := ".lake/build/bin/pcsTests" }
  let pcsStatus ← pcs.wait
  if pcsStatus != 0 then return pcsStatus
  let bus ← IO.Process.spawn { cmd := ".lake/build/bin/busTests" }
  let busStatus ← bus.wait
  if busStatus != 0 then return busStatus
  let gkr ← IO.Process.spawn { cmd := ".lake/build/bin/keccakGkrTests" }
  let gkrStatus ← gkr.wait
  if gkrStatus != 0 then return gkrStatus
  let reader ← IO.Process.spawn { cmd := ".lake/build/bin/guestReaderTests" }
  let readerStatus ← reader.wait
  if readerStatus != 0 then return readerStatus
  let stages ← IO.Process.spawn { cmd := ".lake/build/bin/proverStages" }
  let stagesStatus ← stages.wait
  if stagesStatus != 0 then return stagesStatus
  let verifier ← IO.Process.spawn { cmd := ".lake/build/bin/verifierBench", args := #["test"] }
  let verifierStatus ← verifier.wait
  if verifierStatus != 0 then return verifierStatus
  let gate ← IO.Process.spawn { cmd := "scripts/perf-gate" }
  gate.wait

/-- Exact compiled bus and table proof-stream regressions. -/
lean_exe busTests where
  root := `bench.BusTest

/-- Native bus, product-tree GKR and six-table sumcheck measurements. -/
lean_exe busBench where
  root := `bench.Bus

/-- Counter-marked native bus and table kernel replay. -/
lean_exe busProfile where
  root := `bench.BusProfile

/-- Keccak GKR conformance checks and synchronized reduction measurements. -/
lean_exe keccakGkrTests where
  root := `bench.KeccakGkr

/-- Native witness, commitment and composed prover-stage byte regressions. -/
lean_exe proverStages where
  root := `bench.ProverStages

/-- Native byte-verifier performance and phase-counter workload. -/
lean_exe verifierBench where
  root := `bench.Verifier

/-- Entirely Lean-generated SET and Fibonacci proof-to-execution extraction. -/
lean_exe nativeExtraction where
  root := `bench.Extraction

/-- Real aggregation proof differentials at each node's announced production parameters. -/
lean_exe aggregationFixture where
  root := `bench.Aggregation

/-- Real-memory signature, child transport and batching reader differentials. -/
lean_exe guestReaderFixture where
  root := `bench.GuestReader

/-- Compiled guest-reader rejection and DA-publication regressions. -/
lean_exe guestReaderTests where
  root := `bench.GuestReaderTest

/-- Pinned-program fixed-image regression for empty reader-visible allocations. -/
lean_exe guestAllocationFixture where
  root := `bench.GuestAllocation

/-- Isolated extraction codeword and sparse tensor measurements. -/
lean_exe extractionKernels where
  root := `bench.ExtractionKernels

/-- Counter-marked full-size program serialization and Keccak hashing. -/
lean_exe commitSetupBench where
  root := `bench.CommitSetup

lean_exe guestCoverageProbe where
  srcDir := "tests"
  root := `GuestCoverageProbe

lean_exe guestDeriveProbe where
  srcDir := "tests"
  root := `GuestDeriveProbe

/-- Isolated timings for complete straight-line pinned certificate validation. -/
lean_exe guestStaticProbe where
  srcDir := "tests"
  root := `GuestStaticProbe

lean_exe guestTimingProbe where
  srcDir := "tests"
  root := `GuestTimingProbe

lean_exe guestTraceProbe where
  srcDir := "tests"
  root := `GuestTraceProbe

lean_exe guestAssocProbe where
  srcDir := "tests"
  root := `GuestAssocProbe

lean_exe guestMatchProbe where
  srcDir := "tests"
  root := `GuestMatchProbe

/-- Compile the validator's complete dependency closure without compiling unrelated library modules. -/
target guestValidatorNative pkg : Dynlib := do
  let some root := pkg.findModule? `LeanVmSecurity.Recursion.Guest.Translation.Dsl.NativeValidator
    | error "missing native validator root"
  let info ← root.linkInfoExport.fetch
  info.mapM fun info =>
    buildLeanSharedLibSync root.dynlibName root.dynlibFile info.objs info.libs info.args (plugin := true)

/-- Concrete acceptance evaluates the original validator through its compiled dependency closure. -/
lean_lib GuestPinnedChecks where
  roots := #[`LeanVmSecurity.Recursion.Guest.Translation.Dsl.Pinned]
  requiresModuleSystem := true
  plugins := #[{ key := .packageTarget .anonymous `guestValidatorNative }]

lean_exe guestTailProbe where
  srcDir := "tests"
  root := `GuestTailProbe

lean_lib GuestTailFacts where
  srcDir := "tests"
  roots := #[`GuestTailFacts]

/-- Isolated diagnostics for independent source-trace certificate checks. -/
lean_lib GuestCheckDiagnostics where
  srcDir := "tests"
  roots := #[`GuestCheckDiagnostics]

lean_exe guestTableProbe where
  srcDir := "tests"
  root := `GuestTableProbe

lean_lib GuestTableFacts where
  srcDir := "tests"
  roots := #[`GuestTableFacts]

lean_exe guestPathDebug where
  srcDir := "tests"
  root := `GuestPathDebug

lean_exe guestChildProbe where
  srcDir := "tests"
  root := `GuestChildProbe

lean_exe guestDispatchDebug where
  srcDir := "tests"
  root := `GuestDispatchDebug

/-- Temporary diagnostic of exact remaining child-path observations. -/
lean_exe guestPathTraceProbe where
  srcDir := "tests"
  root := `GuestPathTraceProbe

/-- Production opening-prefix candidate and complete-entry checker regression. -/
lean_exe guestOpeningPrefix where
  srcDir := "tests"
  root := `GuestOpeningPrefix
