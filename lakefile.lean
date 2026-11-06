import Lake

open Lake DSL

package LeanVmSecurity where
  version := v!"0.1.0"
  testDriver := "testLocal"

require CompStark from git "https://github.com/zksecurity/CompStark.git" @
  "f8c85cc08e6b3235a4edfcda4e190b8ffaf5d281"
require Arklib from git "https://github.com/mitschabaude-bot/ArkLib.git" @
  "ee40a93e46f05625451755a464d6432610510b2d"
require VCVio from git "https://github.com/mitschabaude-bot/VCVio.git" @
  "e2d2cd052b2860fbc3f70814bd41993d0c69fb91"
require CompPoly from git "https://github.com/mitschabaude-bot/CompPoly.git" @
  "e747d79067f3cd7d550c31e56ccd28edeb672597"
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

/-- Check repository modules using prebuilt dependencies, rejecting missing dependency artifacts. -/
script testLocal do
  let child ← IO.Process.spawn {
    cmd := "lake"
    args := #["env", "python3", "scripts/build-local.py"] }
  child.wait
