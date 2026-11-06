import Lake

open Lake DSL

package LeanVmSecurity where
  version := v!"0.1.0"
  testDriver := "LeanVmSecurityTests"

require CompStark from git "https://github.com/zksecurity/CompStark.git" @
  "f8c85cc08e6b3235a4edfcda4e190b8ffaf5d281"
require Arklib from git "https://github.com/mitschabaude-bot/ArkLib.git" @
  "14ea6fcb3e725af9f2bdb8deda3ec7b0e97d760e"
require VCVio from git "https://github.com/mitschabaude-bot/VCVio.git" @
  "c6dd01ec9d3eaf767452adfb445a9b905d406845"
require CompPoly from git "https://github.com/mitschabaude-bot/CompPoly.git" @
  "6db6756f8fc4df67b40960961d37fc4a3ebc6e0e"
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
