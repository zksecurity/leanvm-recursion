/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Pcs.ExactDecoder

/-! Exact codeword recognition and the corrupted-word general decoding boundary. -/

@[expose] public section
namespace LeanVmSecurityTests.DecoderExact
open LeanVmSecurity LeanVmSecurity.Field LeanVmSecurity.Pcs

/-- Fail at the exact decoder boundary. -/
def require (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"exact decoder: {label}")

/-- Recognize an honest interleaved word and still decode a word with one corrupted column. -/
def run : IO Unit := do
  let original : Whir.Table K 5 := fun u => K.ofBits ((cubeIndex 5 u).val * 7 + 3)
  let word := interleaveDecoded (RingHom.id K) 3 1 2 (by decide) baseGsContext original
  let coefficients := recoverCodeword 3 1 2 (by decide) word
  let recovered := recoveredTable 3 2 coefficients
  require "inverse candidate recovers every coefficient"
    (List.ofFn (fun i : Fin 32 => recovered (mask 5 i)) == List.ofFn (fun i : Fin 32 => original (mask 5 i)))
  require "recognized word matches every column"
    (candidateAgreementCount (RingHom.id K) 3 1 2 (by decide) baseGsContext word recovered == 16)
  require "finite scalar parameters"
    (CompPoly.GuruswamiSudan.finiteGSParamSelector.choose 8 16 1).isSome
  let exact := (checkedBaseDecoder 3 1 2 (by decide) 15).decode (Whir.fullWord word)
  require "exact singleton" (exact.length == 1)
  let corrupted := fun x row => if x.val == 0 then word x row + 1 else word x row
  let damaged := recoveredTable 3 2 (recoverCodeword 3 1 2 (by decide) corrupted)
  require "corruption fails exact recognition"
    (candidateAgreementCount (RingHom.id K) 3 1 2 (by decide) baseGsContext corrupted damaged != 16)
  let decoded := (checkedBaseDecoder 3 1 2 (by decide) 15).decode (Whir.fullWord corrupted)
  let [restored] := decoded | throw (IO.userError "exact decoder: corrupted word singleton")
  require "general decoder restores the original"
    (List.ofFn (fun i : Fin 32 => restored (mask 5 i)) == List.ofFn (fun i : Fin 32 => original (mask 5 i)))
  IO.println "exact codeword recognition and corrupted-word general decoding passed"

end LeanVmSecurityTests.DecoderExact
