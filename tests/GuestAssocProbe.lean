module
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Derive
@[expose] public section
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Recursion.Translation.Dsl
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def facts : List Equation := ([(LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 262144),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.frame (K.ofBits 1)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
    (K.ofBits 256),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
    (K.ofBits 12151427026959466496),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 16)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
    (K.ofBits 2251799813685248),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 32)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
    (K.ofBits 864),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 64)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
    (K.ofBits 137438953472),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 128)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
    (K.ofBits 18014398509481984),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 256)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
    (K.ofBits 1728),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 512)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
    (K.ofBits 274877906944),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 1024)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
    (K.ofBits 6075713513479733248),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2048)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
    (K.ofBits 44206634),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 4096)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
    (K.ofBits 8796093022208),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8192)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
    (K.ofBits 17592186044416),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 16384)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
    (K.ofBits 94933023648120832),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 32768)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
    (K.ofBits 35184372088832),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 65536)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
    (K.ofBits 3037856756739866624),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 131072)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 524288),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 16))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 4))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 524288))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 1048576)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8388608),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 9272771591053052074) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2097152))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 33554432)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8388608),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2097152))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 16777216))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 16777216))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 67108864)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 4194304))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 268435456)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8388608),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 4194304))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 134217728))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 134217728))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 536870912)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 1073741824),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2097152))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 4194304))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 34359738368),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 17179869184),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 17436103234564470278) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (K.ofBits 4),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 32)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (K.ofBits 8),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 64)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (K.ofBits 16),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 1048576)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (K.ofBits 32),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 128)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (K.ofBits 64),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2097152)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (K.ofBits 2),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.frame (K.ofBits 1)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 9833382583415256551) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 256) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 12151427026959466496) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 16)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 2251799813685248) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 32)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 864) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 64)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 137438953472) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 128)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 18014398509481984) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 256)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 1728) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 512)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 274877906944) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 1024)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 6075713513479733248) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2048)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 44206634) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 4096)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 8796093022208) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8192)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 17592186044416) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 16384)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 94933023648120832) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 32768)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 35184372088832) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 65536)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 3037856756739866624) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 131072)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 4) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 32)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 8) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 64)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 16) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 1048576)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 32) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 128)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 64) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2097152)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 2) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.frame (K.ofBits 1)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 524288))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2097152))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 16777216))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 4194304))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 134217728))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 256) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 12151427026959466496) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 2251799813685248) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 864) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 137438953472) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 18014398509481984) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 1728) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 274877906944) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 6075713513479733248) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 44206634) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 8796093022208) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 17592186044416) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 94933023648120832) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 35184372088832) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 3037856756739866624) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 4) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 8) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 16) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 32) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 64) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 2) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 34359738368),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 34359738368)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 17179869184),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 17179869184)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.limb
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 34359738368))
    1,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 0) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.limb
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 34359738368))
    2,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 0) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.limb
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 17179869184))
    1,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 0) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.limb
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 17179869184))
    2,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 0) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.limb
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    1,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 0) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.limb
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    2,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 0) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.roots
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 2097152))
    0
    65536,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 0) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.roots
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 4194304))
    0
    65536,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 0) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.frame (K.ofBits 1))
    (K.ofBits 34359738368),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.frame (K.ofBits 1))
    (K.ofBits 34359738368)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.frame (K.ofBits 1))
    (K.ofBits 17179869184),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.frame (K.ofBits 1))
    (K.ofBits 17179869184)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.frame (K.ofBits 1))
    (K.ofBits 8589934592),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.frame (K.ofBits 1))
    (K.ofBits 8589934592)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.limb
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.frame (K.ofBits 1))
      (K.ofBits 34359738368))
    1,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 0) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.limb
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.frame (K.ofBits 1))
      (K.ofBits 34359738368))
    2,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 0) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.limb
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.frame (K.ofBits 1))
      (K.ofBits 17179869184))
    1,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 0) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.limb
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.frame (K.ofBits 1))
      (K.ofBits 17179869184))
    2,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 0) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.limb
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.frame (K.ofBits 1))
      (K.ofBits 8589934592))
    1,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 0) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.limb
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.frame (K.ofBits 1))
      (K.ofBits 8589934592))
    2,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 0) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.frame (K.ofBits 1))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 34359738368) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.frame (K.ofBits 1))
    (K.ofBits 34359738368)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.frame (K.ofBits 1))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 17179869184) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.frame (K.ofBits 1))
    (K.ofBits 17179869184)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.frame (K.ofBits 1))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 8589934592) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.frame (K.ofBits 1))
    (K.ofBits 8589934592)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.frame (K.ofBits 1))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.frame (K.ofBits 1))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 34359738368) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.frame (K.ofBits 1))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 17179869184) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.frame (K.ofBits 1))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 8589934592) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (K.ofBits 4194304),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (K.ofBits 8388608),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.add
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 64))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 4194304))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 16777216))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
      (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0)))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 16777216))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (K.ofBits 33554432)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (K.ofBits 67108864),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 13673339276329730340) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 4194304) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 8388608) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.add
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 64))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 4194304))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 67108864) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 13673339276329730340) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 16777216))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 4194304) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 8388608) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 67108864) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (K.ofBits 8388608),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (K.ofBits 8388608)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (K.ofBits 67108864),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (K.ofBits 67108864)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (K.ofBits 33554432),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (K.ofBits 33554432)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.limb
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 8388608))
    1,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 0) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.limb
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 8388608))
    2,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 0) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.limb
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 67108864))
    1,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 0) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.limb
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 67108864))
    2,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 0) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.limb
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 33554432))
    1,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 0) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.limb
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 33554432))
    2,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 0) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 8388608) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (K.ofBits 8388608)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 67108864) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (K.ofBits 67108864)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 33554432) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (K.ofBits 33554432)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 33554432) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 8388608))
    6277101735386680763835789423207666416102355444464034512895,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (K.ofBits 274877906944),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 13745292851003887406) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 4),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (K.ofBits 64)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 2),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
      (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0)))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 13271743147231683953) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 274877906944) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 13745292851003887406) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 4) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (K.ofBits 64)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 2) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
      (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0)))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 274877906944) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 4) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 2) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (K.ofBits 4194304),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (K.ofBits 4194304)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (K.ofBits 274877906944),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (K.ofBits 274877906944)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (K.ofBits 137438953472),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (K.ofBits 137438953472)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.limb
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 4194304))
    1,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 0) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.limb
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 4194304))
    2,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 0) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.limb
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 274877906944))
    1,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 0) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.limb
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 274877906944))
    2,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 0) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.limb
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    1,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 0) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.limb
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    2,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 0) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 4194304) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (K.ofBits 4194304)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 274877906944) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (K.ofBits 274877906944)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 137438953472) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
    (K.ofBits 137438953472)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 137438953472) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 512),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 65536) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 256))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 2048)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 512),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 256))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 1024))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 1024))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 4096)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 8192),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 128) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 128))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 32768)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 8192),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 128))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 16384))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 16384))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 65536)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 131072),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 9272771591053052074) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 64))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 524288)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 131072),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 64))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 262144))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 262144))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 1048576)),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 2097152),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 64))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 64))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 4194304),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 2097152))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 2097152))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 8388608),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 4194304))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 4194304))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 16777216),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 8388608))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 8388608))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 33554432),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 16777216))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 64))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 67108864),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 33554432))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 33554432))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 134217728),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 67108864))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 67108864))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 268435456),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 134217728))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 134217728))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 536870912),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 128))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 128))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 1073741824),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 536870912))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 536870912))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 2147483648),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 1073741824))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 1073741824))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 4294967296),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 2147483648))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 2147483648))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 8589934592),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 4294967296))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 128))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 17179869184),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 268435456))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 8589934592))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 34359738368),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 17179869184))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 256))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 68719476736),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 4),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 34359738368))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 68719476736))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 8),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 64))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 68719476736))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 16),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 128))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 68719476736))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
      (K.ofBits 137438953472))
    (K.ofBits 32),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 256))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 68719476736))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 512) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 65536) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 512) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 256))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 1024))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 8192) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 128) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 8192) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 128))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 16384))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 131072) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 9272771591053052074) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 131072) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 64))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 262144))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 2097152) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 64))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 64))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 4194304) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 2097152))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 2097152))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 8388608) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 4194304))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 4194304))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 16777216) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 8388608))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 8388608))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 33554432) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 16777216))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 64))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 67108864) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 33554432))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 33554432))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 134217728) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 67108864))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 67108864))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 268435456) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 134217728))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 134217728))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 536870912) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 128))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 128))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 1073741824) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 536870912))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 536870912))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 2147483648) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 1073741824))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 1073741824))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 4294967296) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 2147483648))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 2147483648))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 8589934592) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 4294967296))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 128))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 17179869184) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 268435456))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 8589934592))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 34359738368) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 17179869184))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 256))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 68719476736) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 4) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 34359738368))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 68719476736))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 8) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 64))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 68719476736))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 16) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 128))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 68719476736))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 32) (K.ofBits 0) (K.ofBits 0))))
    (K.ofBits 1),
  LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 256))
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 68719476736))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 256))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 1024))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 128))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 16384))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 64))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (K.ofBits 262144))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 512) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 8192) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 131072) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 2097152) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 4194304) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 8388608) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 16777216) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 33554432) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 67108864) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 134217728) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 268435456) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 536870912) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 1073741824) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 2147483648) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 4294967296) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 8589934592) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 17179869184) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 34359738368) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 68719476736) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 8) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 16) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0))),
 (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
    (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
        (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
        (K.ofBits 137438953472))
      (LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
        (E.ofLimbs (K.ofBits 32) (K.ofBits 0) (K.ofBits 0))))
    18446744073709551615,
  LeanVmSecurity.Recursion.Translation.Dsl.Term.constant
    (E.ofLimbs (K.ofBits 1) (K.ofBits 0) (K.ofBits 0)))] : List (Term × Term)).map fun (a,b) => ⟨a,b⟩
def target : Term × Term := (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
   (LeanVmSecurity.Recursion.Translation.Dsl.Term.mul
     (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
       (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
         (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
           (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
           (K.ofBits 137438953472))
         (K.ofBits 64))
       136)
     (LeanVmSecurity.Recursion.Translation.Dsl.Term.pow
       (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
         (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
           (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
           (K.ofBits 137438953472))
         (K.ofBits 128))
       17))
   (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
     (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
       (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
       (K.ofBits 137438953472))
     (K.ofBits 256)),
 LeanVmSecurity.Recursion.Translation.Dsl.Term.load
   (LeanVmSecurity.Recursion.Translation.Dsl.Term.load
     (LeanVmSecurity.Recursion.Translation.Dsl.Term.local (K.ofBits 8589934592))
     (K.ofBits 137438953472))
   (K.ofBits 4))
def main : IO Unit := do
  let index := Derive.searchIndex facts (Derive.defined facts)
  IO.println s!"equality={(Derive.equalityIndexed facts index target.1 target.2).isSome}"
  for term in [target.1, target.2] do
    IO.println <| (Derive.normalizeClosed index 64 16 term).map (fun n => reprStr n.1)
