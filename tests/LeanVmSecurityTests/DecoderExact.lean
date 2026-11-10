/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Pcs.ExactDecoder
public import LeanVmSecurity.Pcs.ReindexedExtraction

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
  require "packed recognition accepts every original lane"
    (baseCodewordCheck 3 1 2 (by decide) word coefficients)
  for column in ([0, 8, 15] : List Nat) do
    for lane in List.finRange 4 do
      let altered : Whir.Word K 2 16 := fun x row =>
        if x.val == column && (cubeIndex 2 row).val == lane.val then word x row + 1 else word x row
      let candidate := recoverCodeword 3 1 2 (by decide) altered
      require "packed recognition rejects a single altered lane in either coset"
        (!(baseCodewordCheck 3 1 2 (by decide) altered candidate))
      require "packed and generic recognition agree on altered lanes"
        (baseCodewordCheck 3 1 2 (by decide) altered candidate ==
          (candidateAgreementCount (RingHom.id K) 3 1 2 (by decide) baseGsContext altered
            (recoveredTable 3 2 candidate) == 16))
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
  let perm : Fin 5 ≃ Fin 5 := Equiv.swap 0 4
  let ordered : Whir.ListDecoder (E := K) (encoding 3 1 (by decide)) 2 :=
    { decode := fun _ => [0, original, fun u => if u 4 then original u else original u + 1]
      encodeColumns := fun f => Vector.ofFn ((encoding 3 1 (by decide)).interleave (RingHom.id K) f) }
  let select := fun (claims : List (Whir.Claim E 5)) =>
    initialExtractorReindexed ordered (algebraMap K E) perm (Whir.fullWord word) claims
  let claim : Whir.Claim E 5 :=
    ⟨fun u => if cubeIndex 5 u == 3 then 1 else 0, ofK (K.ofBits 129)⟩
  require "physical claims preserve ordered candidate selection in original coordinates"
    (List.ofFn (fun i : Fin 32 => select [claim] (mask 5 i)) ==
      List.ofFn (fun i : Fin 32 => original (mask 5 i)))
  require "rejected physical claims retain the zero default"
    (List.ofFn (fun i : Fin 32 => select [{claim with value := ofK (K.ofBits 42)}] (mask 5 i)) ==
      List.replicate 32 (0 : K))
  require "empty physical claims retain the first candidate"
    (List.ofFn (fun i : Fin 32 => select [] (mask 5 i)) == List.replicate 32 (0 : K))
  IO.println "exact recognition, corrupted-word decoding and ordered physical selection passed"

end LeanVmSecurityTests.DecoderExact
