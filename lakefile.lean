import Lake

open Lake DSL

package LeanVmSecurity where
  version := v!"0.1.0"
  testDriver := "testLocal"
  moreLeanArgs := #["-DwarningAsError=true"]

require CompStark from git "https://github.com/zksecurity/CompStark.git" @
  "9dd2738e90f68d11a50556e3a73ad7a639ba70f2"
require Arklib from git "https://github.com/mitschabaude-bot/ArkLib.git" @
  "ee40a93e46f05625451755a464d6432610510b2d"
require VCVio from git "https://github.com/mitschabaude-bot/VCVio.git" @
  "e2d2cd052b2860fbc3f70814bd41993d0c69fb91"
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

/-- Native execution and witness-construction phase measurements. -/
lean_exe witnessBench where
  root := `bench.Witness

/-- Compiled regressions for the native packed witness path. -/
lean_exe fastWitnessTests where
  root := `bench.FastWitnessTest

/-- Check repository modules and run the compiled witness and Keccak reduction regressions. -/
script testLocal do
  let child ← IO.Process.spawn {
    cmd := "lake"
    args := #["build", "LeanVmSecurityTests", "fastWitnessTests", "keccakGkrTests"] }
  let status ← child.wait
  if status != 0 then return status
  let native ← IO.Process.spawn { cmd := ".lake/build/bin/fastWitnessTests" }
  let status ← native.wait
  if status != 0 then return status
  let gkr ← IO.Process.spawn { cmd := ".lake/build/bin/keccakGkrTests" }
  gkr.wait

/-- Keccak GKR conformance checks and synchronized reduction measurements. -/
lean_exe keccakGkrTests where
  root := `bench.KeccakGkr
