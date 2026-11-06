import Lake

open Lake DSL

package LeanVmSecurity where
  version := v!"0.1.0"
  testDriver := "testLocal"
  moreLeanArgs := #["-DwarningAsError=true"]

require CompStark from git "https://github.com/zksecurity/CompStark.git" @
  "1c464489e2e5ff114e8695f1952bedc565d8e443"
require Arklib from git "https://github.com/mitschabaude-bot/ArkLib.git" @
  "ee40a93e46f05625451755a464d6432610510b2d"
require VCVio from git "https://github.com/mitschabaude-bot/VCVio.git" @
  "e2d2cd052b2860fbc3f70814bd41993d0c69fb91"
require CompPoly from git "https://github.com/mitschabaude-bot/CompPoly.git" @
  "44b78471072cb5cec397feafc5d3c0cb19c2c0ef"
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

/-- Check repository modules and run the compiled packed-witness regressions. -/
script testLocal do
  let child ← IO.Process.spawn {
    cmd := "lake"
    args := #["build", "LeanVmSecurityTests", "fastWitnessTests", "busTests"] }
  let status ← child.wait
  if status != 0 then return status
  let native ← IO.Process.spawn { cmd := ".lake/build/bin/fastWitnessTests" }
  let nativeStatus ← native.wait
  if nativeStatus != 0 then return nativeStatus
  let bus ← IO.Process.spawn { cmd := ".lake/build/bin/busTests" }
  bus.wait

/-- Exact compiled bus and table proof-stream regressions. -/
lean_exe busTests where
  root := `bench.BusTest

/-- Native bus, product-tree GKR and six-table sumcheck measurements. -/
lean_exe busBench where
  root := `bench.Bus

/-- Counter-marked native bus and table kernel replay. -/
lean_exe busProfile where
  root := `bench.BusProfile
