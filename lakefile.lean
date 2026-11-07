import Lake

open Lake DSL

package LeanVmSecurity where
  version := v!"0.1.0"
  testDriver := "testLocal"
  moreLeanArgs := #["-DwarningAsError=true"]

require CompStark from git "https://github.com/zksecurity/CompStark.git" @
  "9dd2738e90f68d11a50556e3a73ad7a639ba70f2"
require Arklib from git "https://github.com/mitschabaude-bot/ArkLib.git" @
  "14ea6fcb3e725af9f2bdb8deda3ec7b0e97d760e"
require VCVio from git "https://github.com/mitschabaude-bot/VCVio.git" @
  "c6dd01ec9d3eaf767452adfb445a9b905d406845"
require CompPoly from git "https://github.com/mitschabaude-bot/CompPoly.git" @
  "9e0e342bc383241e81ef8c070c9d37b2a3d525da"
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

lean_exe LeanVmExtraction where
  srcDir := "tests"
  root := `LeanVmExtraction

/-- Native execution and witness-construction phase measurements. -/
lean_exe witnessBench where
  root := `bench.Witness

/-- Compiled regressions for the native packed witness path. -/
lean_exe fastWitnessTests where
  root := `bench.FastWitnessTest

/-- Native byte-verifier performance and phase-counter workload. -/
lean_exe verifierBench where
  root := `bench.Verifier

/-- Check proofs, compiled witness and verifier regressions, and the verifier instruction gate. -/
script testLocal do
  let child ← IO.Process.spawn {
    cmd := "lake"
    args := #["build", "LeanVmSecurityTests", "fastWitnessTests", "verifierBench"] }
  let status ← child.wait
  if status != 0 then return status
  let native ← IO.Process.spawn { cmd := ".lake/build/bin/fastWitnessTests" }
  let witnessStatus ← native.wait
  if witnessStatus != 0 then return witnessStatus
  let verifier ← IO.Process.spawn { cmd := ".lake/build/bin/verifierBench", args := #["test"] }
  let verifierStatus ← verifier.wait
  if verifierStatus != 0 then return verifierStatus
  let gate ← IO.Process.spawn { cmd := "scripts/perf-gate" }
  gate.wait
